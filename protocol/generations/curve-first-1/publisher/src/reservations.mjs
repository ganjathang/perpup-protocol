// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Durable signing reservations. Before the publisher signs an observation it appends one framed record keyed by
// (FEED program, venue, mint, Mainnet observation time) holding the exact 256 bytes it is about to sign and their
// SHA-256. The file is the signer's own memory, independent of packet status and of what a Devnet read says:
//   - a key that exists is never signed with different bytes;
//   - per (program, venue, mint) the signed Mainnet time must strictly increase and the signed Devnet slot must not
//     decrease against everything ever reserved, across restarts, and the watermark is enforced even for a
//     historical identical reservation.
// FEED enforces the same order on-chain; this stops the publisher from producing two different signatures for one
// time (a relayer could pick between them) or an out-of-order one after a stale Devnet read.
//
// File: a first-line header `PERPUP-RESERVATIONS v1`, then frames `<payload length>:<sha256 of payload>:<payload
// JSON>\n`. There is one format version: a non-empty file without the header
// stops startup. A record is committed once it is completely written (newline included) and the file (and, on
// creation, its directory) is fsynced. There is NO recovery: every byte after the header must parse as complete,
// newline-terminated, checksum-valid frames. Anything else (an unterminated tail, a short frame, a checksum failure,
// trailing bytes) stops startup with the byte offset and nothing is modified: a crash during an append leaves a tail
// the operator must inspect, and the record before it is the last committed one. Silently dropping a tail could drop a
// signed observation and allow different bytes for the same key.
//
// POISON: after ANY persistence error (short write, write error, fsync or directory fsync error) the store is
// poisoned in memory for the rest of the process: it refuses every further reserve, and the service stops (a retry
// could append onto a torn prefix and lose signed history).
import {createHash} from 'node:crypto';
import {closeSync, constants, existsSync, fsyncSync, openSync, readFileSync, writeSync} from 'node:fs';
import {dirname} from 'node:path';

export class ReservationError extends Error {
  constructor(message) { super(message); this.name = 'ReservationError'; }
}

/** Fatal: a persistence failure poisoned the store. The scheduler and the process stop. */
export class ReservationPoisonedError extends ReservationError {
  constructor(message, options) { super(message); this.name = 'ReservationPoisonedError'; this.fatal = true; this.cause = options?.cause; }
}

export const FORMAT_HEADER = 'PERPUP-RESERVATIONS v1';

const keyOf = o => `${o.program}:${o.venue}:${o.mint}:${o.obsTime}`;
const lineOf = o => `${o.program}:${o.venue}:${o.mint}`;
export const sha256Hex = bytes => createHash('sha256').update(bytes).digest('hex');
const frame = payload => `${Buffer.byteLength(payload)}:${sha256Hex(Buffer.from(payload))}:${payload}\n`;

function parseFrame(line) {
  const m = /^(\d+):([0-9a-f]{64}):(.*)$/s.exec(line);
  if (!m) return null;
  const payload = m[3];
  if (Buffer.byteLength(payload) !== Number(m[1]) || sha256Hex(Buffer.from(payload)) !== m[2]) return null;
  return payload;
}

function checkRecord(r, where) {
  if (r.kind !== 'reservation' || typeof r.program !== 'string' || typeof r.mint !== 'string' || !Number.isSafeInteger(r.venue) ||
      typeof r.obsTime !== 'string' || typeof r.signedSlot !== 'string' || typeof r.bytes !== 'string' || typeof r.hash !== 'string') {
    throw new Error(`reservation ${where} is malformed`);
  }
  if (sha256Hex(Buffer.from(r.bytes, 'hex')) !== r.hash) throw new Error(`reservation ${where} hash does not match its bytes`);
}

/**
 * Folds the file content (header included) into the key map and watermark. Every byte after the header must be a
 * complete, newline-terminated, checksum-valid frame; otherwise it throws naming the byte offset. Nothing is dropped.
 */
export function foldReservations(text) {
  const byKey = new Map();
  const watermark = new Map();
  if (text === '') return {byKey, watermark, headerMissing: true};
  const data = Buffer.from(text);
  const head = Buffer.from(`${FORMAT_HEADER}\n`);
  if (!data.subarray(0, head.length).equals(head)) throw new Error(`reservation file lacks the expected format header "${FORMAT_HEADER}"; there is no legacy format, inspect the file by hand`);
  let offset = head.length;
  let index = 0;
  while (offset < data.length) {
    index++;
    const end = data.indexOf(0x0a, offset);
    if (end === -1) throw new Error(`reservation file has an unterminated record at byte offset ${offset}; a crash during an append leaves a tail the operator must inspect (the record before it is the last committed one); nothing was modified`);
    const line = data.subarray(offset, end).toString('utf8');
    const payload = parseFrame(line);
    if (payload === null) throw new Error(`reservation record ${index} at byte offset ${offset} fails its length or checksum; fail closed, operator action needed; nothing was modified`);
    let r;
    try { r = JSON.parse(payload); } catch { throw new Error(`reservation record ${index} at byte offset ${offset} is not JSON`); }
    checkRecord(r, `record ${index} at byte offset ${offset}`);
    const key = keyOf(r);
    const previous = byKey.get(key);
    if (previous && previous.hash !== r.hash) throw new Error(`reservation record ${index} at byte offset ${offset} holds different bytes for ${key}`);
    byKey.set(key, r);
    const mark = watermark.get(lineOf(r)) ?? {obsTime: -1n, signedSlot: -1n};
    const obsTime = BigInt(r.obsTime);
    const signedSlot = BigInt(r.signedSlot);
    watermark.set(lineOf(r), {obsTime: obsTime > mark.obsTime ? obsTime : mark.obsTime, signedSlot: signedSlot > mark.signedSlot ? signedSlot : mark.signedSlot});
    offset = end + 1;
  }
  return {byKey, watermark, headerMissing: false};
}

function fsyncDirectory(path) {
  const fd = openSync(dirname(path), constants.O_RDONLY);
  try { fsyncSync(fd); } finally { closeSync(fd); }
}

/** The in-memory rules shared by the file store and the dry-run twin. `persist(record)` makes a record durable. */
function createStore({program, byKey, watermark, persist}) {
  let poisoned = null;
  const entry = (o, bytes) => ({program, venue: o.venue, mint: o.mintAddress, obsTime: o.obsTime, signedSlot: o.signedSlot, bytes: bytes.toString('hex')});
  /** Problems a new observation (`o` with its 256 signed `bytes`) would have against the reservations; empty is signable. */
  function problems(o, bytes) {
    const e = entry(o, bytes);
    const existing = byKey.get(keyOf(e));
    const mark = watermark.get(lineOf(e));
    const out = [];
    // The watermark applies to every reservation, a historical identical one included.
    if (mark && (existing ? o.obsTime < mark.obsTime : o.obsTime <= mark.obsTime)) out.push('not-newer-than-reserved-time');
    if (mark && o.signedSlot < mark.signedSlot) out.push('devnet-slot-behind-reserved-slot');
    if (existing && existing.hash !== sha256Hex(bytes)) out.push('reservation-holds-different-bytes');
    return out;
  }
  return {
    get poisoned() { return poisoned; },
    watermark: (venue, mint) => watermark.get(`${program}:${venue}:${mint}`) ?? null,
    problems,
    /** Makes the reservation durable, then returns. Throws ReservationError when the observation is not signable. */
    reserve(o, bytes) {
      if (poisoned) throw new ReservationPoisonedError('reservation store is poisoned by an earlier persistence failure', {cause: poisoned});
      const found = problems(o, bytes);
      if (found.length) throw new ReservationError(found.join(', '));
      const e = entry(o, bytes);
      const key = keyOf(e);
      if (byKey.has(key)) return;
      const record = {kind: 'reservation', ...e, obsTime: e.obsTime.toString(), signedSlot: e.signedSlot.toString(), hash: sha256Hex(bytes),
        reservedAt: new Date().toISOString()};
      try {
        persist(record);
      } catch (error) {
        poisoned = error;
        throw new ReservationPoisonedError(`reservation could not be made durable (${error.message}); the store is poisoned and the service must stop`, {cause: error});
      }
      byKey.set(key, record);
      const mark = watermark.get(lineOf(e));
      watermark.set(lineOf(e), {obsTime: !mark || o.obsTime > mark.obsTime ? o.obsTime : mark.obsTime,
        signedSlot: !mark || o.signedSlot > mark.signedSlot ? o.signedSlot : mark.signedSlot});
    },
  };
}

/**
 * Opens (creating when needed) the reservation file. `io` replaces the write primitives for fault injection in tests.
 * An existing file is never modified except by appending new frames after a fully valid history.
 */
export function openReservations(path, {program, io = {}}) {
  const write = io.writeSync ?? writeSync;
  const fsync = io.fsyncSync ?? fsyncSync;
  const writeFully = (fd, buffer) => {
    let offset = 0;
    while (offset < buffer.length) {
      const written = write(fd, buffer, offset, buffer.length - offset);
      if (!(written > 0)) throw new Error(`write wrote 0 bytes after ${offset} of ${buffer.length}: no progress is possible (disk full or descriptor closed)`);
      offset += written;
    }
  };
  const existed = existsSync(path);
  const {byKey, watermark, headerMissing} = existed ? foldReservations(readFileSync(path, 'utf8'))
    : {byKey: new Map(), watermark: new Map(), headerMissing: true};
  const fd = openSync(path, constants.O_RDWR | constants.O_CREAT | constants.O_APPEND, 0o600);
  if (headerMissing) {
    writeFully(fd, Buffer.from(`${FORMAT_HEADER}\n`));
    fsync(fd);
    if (!existed) fsyncDirectory(path);
  }
  const store = createStore({program, byKey, watermark, persist(record) {
    writeFully(fd, Buffer.from(frame(JSON.stringify(record))));
    fsync(fd);
  }});
  return {...store, get poisoned() { return store.poisoned; }, close: () => closeSync(fd)};
}

/** In-memory twin for dry runs and tests that need no file. */
export function memoryReservations({program}) {
  const store = createStore({program, byKey: new Map(), watermark: new Map(), persist() {}});
  return {...store, get poisoned() { return store.poisoned; }, close() {}};
}
