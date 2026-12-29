// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The file that keeps a signed packet until the chain has decided it, and the lock of the one process that uses it.
// Its first line names the cluster, the signer and the deployment: a run for others reads and sends nothing.
import {randomBytes} from 'node:crypto';
import {closeSync, fstatSync, fsyncSync, ftruncateSync, openSync, readFileSync, statSync, unlinkSync, writeFileSync, writeSync} from 'node:fs';
import {dirname, resolve} from 'node:path';

/** `abandoned`: given up by the holder, never by the client on its own. */
const TERMINAL = new Set(['landed', 'failed', 'abandoned']);
const IDENTITY = ['genesis', 'signer', 'register'];

/** Takes the lock or says who has it. It is never taken over; what comes back removes it, if it is still this one. */
function lock(path) {
  const own = `${process.pid} ${randomBytes(8).toString('hex')}\n`;
  try {
    writeFileSync(path, own, {flag: 'wx', mode: 0o600});
  } catch (error) {
    if (error.code !== 'EEXIST') {
      try { unlinkSync(path); } catch { /* it was not created */ }
      throw error;
    }
    const pid = Number.parseInt(readFileSync(path, 'utf8'), 10) || 'unknown';
    const age = Math.round((Date.now() - statSync(path).mtimeMs) / 1000);
    throw new Error(`another sender holds the journal: lock ${resolve(path)}, process ${pid}, ${age} s old. `
      + 'If no such sender runs any more (after a crash), remove that file by hand and start again.');
  }
  return () => {
    try { if (readFileSync(path, 'utf8') === own) unlinkSync(path); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  };
}

/** One line, written whole and synced, or not at all as far as the file can still be cut back. */
function append(fd, entry, write) {
  const bytes = Buffer.from(`${JSON.stringify(entry)}\n`);
  const before = fstatSync(fd).size;
  try {
    for (let done = 0; done < bytes.length;) {
      const written = write(fd, bytes, done, bytes.length - done);
      if (!(written > 0)) throw new Error('nothing could be written (is the disk full?)');
      done += written;
    }
    fsyncSync(fd);
  } catch (error) {
    try { ftruncateSync(fd, before); } catch { /* an unfinished last line is cut at the next start */ }
    throw error;
  }
}

/** The finished lines, checked, and the length that they take. A line that was not finished was never followed by a send. */
function readJournal(path, header) {
  let text = '';
  try { text = readFileSync(path, 'utf8'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  const end = text.lastIndexOf('\n') + 1;
  const foreign = () => new Error(`${path} is not a journal of this client: nothing is written to it`);
  if (end === 0 && !JSON.stringify(header).startsWith(text)) throw foreign();
  let entries;
  try { entries = text.slice(0, end).split('\n').filter(Boolean).map(line => JSON.parse(line)); } catch { throw foreign(); }
  if (entries.length && entries[0].kind !== 'journal') throw foreign();
  for (const name of IDENTITY) {
    if (entries.length && entries[0][name] !== header[name]) {
      throw new Error(`the journal ${path} is for the ${name} ${entries[0][name]}, this run is for ${header[name]}: nothing is followed or sent`);
    }
  }
  const packets = new Map();
  for (const entry of entries.slice(1)) {
    if (entry.kind === 'packet' && typeof entry.signature === 'string' && typeof entry.wire === 'string'
      && Number.isSafeInteger(entry.lastValidBlockHeight)) packets.set(entry.signature, {...entry, status: 'journaled'});
    else if (entry.kind === 'status' && packets.has(entry.signature)) packets.get(entry.signature).status = entry.status;
    else throw foreign();
  }
  return {packets, length: Buffer.byteLength(text.slice(0, end)), empty: entries.length === 0};
}

/**
 * Runs `work` with the journal at `path`, held by this process alone. `identity` is {genesis, signer, register};
 * `write` is `writeSync`, replaced only to try out a disk that takes less.
 */
export async function withJournal(path, identity, work, {write = writeSync} = {}) {
  const header = {kind: 'journal', ...Object.fromEntries(IDENTITY.map(name => [name, identity[name]]))};
  const release = lock(`${path}.lock`);
  let fd;
  try {
    const {packets, length, empty} = readJournal(path, header);
    fd = openSync(path, 'a', 0o600);
    ftruncateSync(fd, length);
    if (empty) append(fd, header, write);
    const directory = openSync(dirname(resolve(path)), 'r');
    try { fsyncSync(directory); } finally { closeSync(directory); }
    return await work({
      path,
      unresolved: () => [...packets.values()].filter(packet => !TERMINAL.has(packet.status)),
      has: signature => packets.has(signature),
      /** Every packet of the command that has landed, the oldest first. */
      allLanded: command => [...packets.values()].filter(packet => packet.status === 'landed' && packet.command === command),
      /** The latest packet of the same command with the same arguments that has landed, if there is one. */
      landed: (command, args) => [...packets.values()].findLast(packet => packet.status === 'landed' && packet.command === command
        && JSON.stringify(packet.args) === JSON.stringify(args)),
      packet(packet) {
        append(fd, {kind: 'packet', ...packet}, write);
        packets.set(packet.signature, {...packet, status: 'journaled'});
      },
      status(signature, status) {
        append(fd, {kind: 'status', signature, status, at: new Date().toISOString()}, write);
        packets.get(signature).status = status;
      },
    });
  } finally {
    if (fd !== undefined) closeSync(fd);
    release();
  }
}
