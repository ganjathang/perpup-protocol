// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Sending with the journal of `journal.mjs`: a signed packet is on disk before it leaves, is followed by its signature
// until it is found or has expired, and nothing is signed while one is undecided.
import {Connection, compileLegacy, signTransaction} from '../../../../client/lib/solana.mjs';

export {withJournal} from './journal.mjs';

const PREFLIGHT_REFUSED = -32002;
const sleep = ms => new Promise(done => setTimeout(done, ms));

/**
 * What the chain says of a packet: an outcome, `again` to send the same bytes, `unproven` when this node cannot know, or
 * nothing yet. It has expired only when the finalized block height is past its last valid one, the status was answered
 * at a slot no older than that height's, and the node still holds the ledger from the slot the packet was signed in.
 */
async function ask(connection, {signature, lastValidBlockHeight, slot}) {
  const bank = await connection.call('getEpochInfo', [{commitment: 'finalized'}]);
  const reply = await connection.call('getSignatureStatuses', [[signature], {searchTransactionHistory: true}]);
  if (!Number.isSafeInteger(bank?.absoluteSlot) || !Number.isSafeInteger(bank.blockHeight) || reply?.value?.length !== 1) return {};
  const [status] = reply.value;
  if (status) {
    if (status.confirmationStatus !== 'finalized') return {};
    return status.err ? {outcome: 'failed', error: status.err} : {outcome: 'landed'};
  }
  if (bank.blockHeight <= lastValidBlockHeight) return {again: true};
  if (!(reply.context?.slot >= bank.absoluteSlot)) return {};
  const oldest = await connection.call('minimumLedgerSlot', []);
  return Number.isSafeInteger(slot) && oldest <= slot ? {outcome: 'expired'} : {unproven: true};
}

/** Follows a journaled packet by its signature; the same bytes are sent again while they can still land. */
export async function follow(connection, journal, packet, {pollMs = 1_000, polls = 180} = {}) {
  const {signature, wire} = packet;
  for (let poll = 0; poll < polls; poll++) {
    // An unanswered question decides nothing.
    const {outcome, error, again, unproven} = await ask(connection, packet).catch(() => ({}));
    if (unproven) {
      return {signature, outcome: 'pending', note: `this node no longer holds the ledger back to the signing of this transaction (slot `
        + `${packet.slot}), so it cannot tell whether it landed: check with solana confirm -v ${signature} --url URL at a node that keeps `
        + 'that history, and run this command again with --rpc of that node'};
    }
    if (outcome) {
      try { journal.status(signature, outcome); } catch (failure) {
        throw new Error(`the transaction ${signature} ${outcome}, but the journal ${journal.path} could not be written `
          + `(${failure.message}); the next run follows that signature again`);
      }
      return {signature, outcome, ...(error && {error})};
    }
    if (again) await connection.sendRawTransaction(Buffer.from(wire, 'base64'), {skipPreflight: true}).catch(() => {});
    await sleep(pollMs);
  }
  return {signature, outcome: 'pending'};
}

/** Signs, journals, sends once and follows. */
export async function sendJournaled(connection, journal, instructions, signer, {command, summary, ...waiting}) {
  // Read before the blockhash: the transaction cannot have landed in an earlier slot.
  const slot = await connection.getSlot('finalized');
  const {blockhash, lastValidBlockHeight} = await connection.getLatestBlockhash();
  const {wire, signature} = signTransaction(compileLegacy(instructions, signer.publicKey, blockhash), [signer]);
  const packet = {command, summary, signature, wire: wire.toString('base64'), lastValidBlockHeight, slot};
  try { journal.packet(packet); } catch (failure) {
    throw new Error(`the journal ${journal.path} could not be written, so nothing was sent: ${failure.message}`);
  }
  try {
    await connection.sendRawTransaction(wire);
  } catch (error) {
    if (error?.rpc?.code === PREFLIGHT_REFUSED) return {signature, outcome: 'pending', preflightCode: Connection.customCode(error.rpc.data?.err)};
  }
  return follow(connection, journal, packet, waiting);
}
