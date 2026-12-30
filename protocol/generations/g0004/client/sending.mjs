// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Sending with the journal of `journal.mjs`: a signed packet is on disk before it leaves, is followed by its signature
// until it is found or the holder abandons it, and nothing is signed while one is undecided.
import {Connection, compileLegacy, compileV0, signTransaction} from '../../../../client/lib/solana.mjs';

export {withJournal} from './journal.mjs';

const PREFLIGHT_REFUSED = -32002;
const sleep = ms => new Promise(done => setTimeout(done, ms));

/**
 * What the chain says of a packet: an outcome, `again` to send the same bytes, `missing` past its last valid block
 * height, or nothing yet. `check` is a second node, only read, that is asked for a signature the first does not find.
 * Missing is no outcome: a node that lacks the history answers the same for a packet that has landed.
 */
async function ask(connection, check, {signature, lastValidBlockHeight}) {
  const bank = await connection.call('getEpochInfo', [{commitment: 'finalized'}]);
  const lookUp = node => node.call('getSignatureStatuses', [[signature], {searchTransactionHistory: true}]);
  const reply = await lookUp(connection);
  if (!Number.isSafeInteger(bank?.absoluteSlot) || !Number.isSafeInteger(bank.blockHeight) || reply?.value?.length !== 1) return {};
  let [status] = reply.value;
  if (!status && check) {
    const second = await lookUp(check);
    if (second?.value?.length !== 1) return {};
    [status] = second.value;
  }
  if (status) {
    if (status.confirmationStatus !== 'finalized') return {};
    return status.err ? {outcome: 'failed', error: status.err} : {outcome: 'landed'};
  }
  if (bank.blockHeight <= lastValidBlockHeight) return {again: true};
  return reply.context?.slot >= bank.absoluteSlot ? {missing: true} : {};
}

function record(journal, signature, outcome) {
  try { journal.status(signature, outcome); } catch (failure) {
    throw new Error(`the transaction ${signature} ${outcome}, but the journal ${journal.path} could not be written `
      + `(${failure.message}); the next run follows that signature again`);
  }
}

const notFound = signature => `not found, and its last valid block height has passed. It is not called expired, because a node `
  + `without the history answers the same: look ${signature} up at a second node (run again with --check-rpc URL) or in an explorer `
  + `of this cluster. If it is nowhere, "abandon ${signature}" ends it`;

/** Follows a journaled packet by its signature; the same bytes are sent again while they can still land. */
export async function follow(connection, journal, packet, {check, pollMs = 1_000, polls = 180} = {}) {
  const {signature, wire} = packet;
  for (let poll = 0; poll < polls; poll++) {
    // An unanswered question decides nothing.
    const {outcome, error, again, missing} = await ask(connection, check, packet).catch(() => ({}));
    if (missing) return {signature, outcome: 'pending', note: notFound(signature)};
    if (outcome) {
      record(journal, signature, outcome);
      return {signature, outcome, ...(error && {error})};
    }
    if (again) await connection.sendRawTransaction(Buffer.from(wire, 'base64'), {skipPreflight: true}).catch(() => {});
    await sleep(pollMs);
  }
  return {signature, outcome: 'pending'};
}

/** Ends an undecided packet on the holder's word, after asking once more that it is not found and cannot land any more. */
export async function abandon(connection, check, journal, signature) {
  const packet = journal.unresolved().find(found => found.signature === signature);
  if (!packet) throw new Error(`the journal ${journal.path} holds no undecided transaction ${signature}`);
  const {outcome, error, missing} = await ask(connection, check, packet);
  if (!outcome && !missing) throw new Error(`${signature} can still land, or the node cannot tell yet: not abandoned`);
  record(journal, signature, outcome ?? 'abandoned');
  return {signature, outcome: outcome ?? 'abandoned', ...(error && {error})};
}

/** Signs, journals, sends once and follows. */
export async function sendJournaled(connection, journal, instructions, signer, {command, args, summary, tables, ...waiting}) {
  const {blockhash, lastValidBlockHeight} = await connection.getLatestBlockhash();
  const compiled = tables ? compileV0(instructions, signer.publicKey, blockhash, tables) : compileLegacy(instructions, signer.publicKey, blockhash);
  const {wire, signature} = signTransaction(compiled, [signer]);
  // The same instructions on the same blockhash are the same transaction, which the cluster runs once.
  if (journal.has(signature)) throw new Error(`this would be the transaction ${signature} again: wait a minute and repeat`);
  const packet = {command, args, summary, signature, wire: wire.toString('base64'), lastValidBlockHeight};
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
