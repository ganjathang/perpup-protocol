// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Sending with a journal on disk (the publisher's, locked here): a signed packet is written and synced before it
// leaves, is followed by its signature until it is found or has expired, and nothing is signed while one is undecided.
import {closeSync, fsyncSync, openSync, readFileSync, unlinkSync, writeFileSync} from 'node:fs';
import {dirname, resolve} from 'node:path';
import {Connection, compileLegacy, signTransaction} from '../../../../client/lib/solana.mjs';
import {openJournal, reconcileDecision} from '../../curve-first-1/publisher/src/journal.mjs';

const PREFLIGHT_REFUSED = -32002;
const sleep = ms => new Promise(done => setTimeout(done, ms));

const alive = pid => {
  try { process.kill(pid, 0); return true; } catch (error) { return error.code === 'EPERM'; }
};

function lock(path) {
  for (let attempt = 0; attempt < 2; attempt++) {
    try { return writeFileSync(path, String(process.pid), {flag: 'wx', mode: 0o600}); } catch (error) {
      if (error.code !== 'EEXIST') throw error;
    }
    const holder = Number(readFileSync(path, 'utf8'));
    if (!holder || alive(holder)) break;
    unlinkSync(path);
  }
  throw new Error(`another sender holds the journal (${path}); remove the file only if no sender runs`);
}

/** Runs `work` with the journal at `path`, held by this process alone. */
export async function withJournal(path, work) {
  const held = `${path}.lock`;
  lock(held);
  let journal;
  try {
    journal = openJournal(path);
    const directory = openSync(dirname(resolve(path)), 'r');
    try { fsyncSync(directory); } finally { closeSync(directory); }
    return await work(journal);
  } finally {
    journal?.close();
    unlinkSync(held);
  }
}

/** Follows a journaled packet by its signature; the same bytes are sent again while they can still land. */
export async function follow(connection, journal, packet, {pollMs = 1_000, polls = 180} = {}) {
  const {id, signature, wire} = packet;
  const lookup = async () => (await connection.getSignatureStatuses([signature], {searchTransactionHistory: true}))[0] ?? null;
  for (let poll = 0; poll < polls; poll++) {
    try {
      const height = await connection.getBlockHeight('finalized');
      let status = await lookup();
      let decision = reconcileDecision(packet, status, height);
      // Absence is taken only from two lookups after the height passed.
      if (decision === 'expired') {
        status = await lookup();
        decision = reconcileDecision(packet, status, height);
      }
      if (decision !== 'pending' && decision !== 'rebroadcast') {
        journal.recordStatus(id, decision, status?.err ?? undefined);
        return {signature, outcome: decision, ...(status?.err && {error: status.err})};
      }
      if (decision === 'rebroadcast') await connection.sendRawTransaction(Buffer.from(wire, 'base64'), {skipPreflight: true});
    } catch {
      // An unanswered question decides nothing.
    }
    await sleep(pollMs);
  }
  return {signature, outcome: 'pending'};
}

/** Signs, journals, sends once and follows. */
export async function sendJournaled(connection, journal, instructions, signer, {mint, command, ...waiting}) {
  const {blockhash, lastValidBlockHeight} = await connection.getLatestBlockhash();
  const {wire, signature} = signTransaction(compileLegacy(instructions, signer.publicKey, blockhash), [signer]);
  const packet = {id: signature, mint, command, signature, wire: wire.toString('base64'), lastValidBlockHeight};
  journal.recordPacket(packet);
  try {
    await connection.sendRawTransaction(wire);
  } catch (error) {
    if (error?.rpc?.code === PREFLIGHT_REFUSED) return {signature, outcome: 'pending', preflightCode: Connection.customCode(error.rpc.data?.err)};
  }
  return follow(connection, journal, packet, waiting);
}
