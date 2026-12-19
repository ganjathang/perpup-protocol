// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {appendFileSync, existsSync, fsyncSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync, writeSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, test} from 'node:test';
import {ReservationError, ReservationPoisonedError, foldReservations, memoryReservations, openReservations, sha256Hex} from '../src/reservations.mjs';

const dir = mkdtempSync(join(tmpdir(), 'perpup-publisher-reservations-'));
after(() => rmSync(dir, {recursive: true, force: true}));
const PROGRAM = 'ProgramA';
const MINT = 'MintA';
const obs = (obsTime, signedSlot = 100n, venue = 1) => ({venue, mintAddress: MINT, obsTime: BigInt(obsTime), signedSlot});
const bytes = fill => Buffer.alloc(256, fill);
const records = path => readFileSync(path, 'utf8').trim().split('\n').slice(1).map(line => JSON.parse(line.split(':').slice(2).join(':')));

test('a framed reservation is on disk before reserve returns and survives a restart', () => {
  const path = join(dir, 'a.jsonl');
  const r = openReservations(path, {program: PROGRAM});
  r.reserve(obs(1000), bytes(1));
  const [line] = records(path);
  assert.deepEqual([line.kind, line.program, line.venue, line.mint, line.obsTime, line.signedSlot], ['reservation', PROGRAM, 1, MINT, '1000', '100']);
  assert.equal(line.bytes, bytes(1).toString('hex'));
  assert.equal(line.hash, sha256Hex(bytes(1)));
  assert.match(readFileSync(path, 'utf8'), /^PERPUP-RESERVATIONS v1\n\d+:[0-9a-f]{64}:\{/, 'format header, then length and checksum frames');
  r.close();
  const again = openReservations(path, {program: PROGRAM});
  assert.deepEqual(again.watermark(1, MINT), {obsTime: 1000n, signedSlot: 100n});
  again.close();
});

test('never different bytes for an existing key; identical bytes are not appended twice', () => {
  const path = join(dir, 'b.jsonl');
  const r = openReservations(path, {program: PROGRAM});
  r.reserve(obs(1000), bytes(1));
  r.reserve(obs(1000), bytes(1));
  assert.equal(records(path).length, 1);
  assert.throws(() => r.reserve(obs(1000), bytes(2)), error => error instanceof ReservationError && /different-bytes/.test(error.message));
  r.close();
});

test('strictly increasing time and non-decreasing Devnet slot per (venue, mint), across restarts', () => {
  const path = join(dir, 'c.jsonl');
  let r = openReservations(path, {program: PROGRAM});
  r.reserve(obs(1000, 100n), bytes(1));
  r.reserve(obs(1000, 100n, 2), bytes(3));
  r.close();
  r = openReservations(path, {program: PROGRAM});
  assert.throws(() => r.reserve(obs(999, 200n), bytes(4)), /not-newer-than-reserved-time/);
  assert.throws(() => r.reserve(obs(1000, 200n), bytes(5)), /different-bytes/);
  assert.throws(() => r.reserve(obs(1001, 99n), bytes(6)), /devnet-slot-behind-reserved-slot/);
  r.reserve(obs(1001, 100n), bytes(7));
  r.reserve(obs(1005, 100n, 2), bytes(8));
  assert.deepEqual(r.problems(obs(1001, 100n), bytes(7)), [], 'the newest identical reservation stays acceptable');
  r.close();
});

test('the watermark applies before a historical identical reservation is accepted again', () => {
  for (const store of [memoryReservations({program: PROGRAM}), openReservations(join(dir, 'hist.jsonl'), {program: PROGRAM})]) {
    store.reserve(obs(1000, 100n), bytes(1));
    store.reserve(obs(1001, 100n), bytes(2));
    assert.deepEqual(store.problems(obs(1000, 100n), bytes(1)), ['not-newer-than-reserved-time'], 'identical but older than the watermark');
    assert.throws(() => store.reserve(obs(1000, 100n), bytes(1)), /not-newer-than-reserved-time/);
    store.close();
  }
});

test('there is no recovery: an unterminated tail stops startup with its byte offset and nothing is modified', () => {
  const path = join(dir, 'torn.jsonl');
  const r = openReservations(path, {program: PROGRAM});
  r.reserve(obs(1000), bytes(1));
  r.reserve(obs(1000, 100n, 2), bytes(2));
  r.close();
  const whole = readFileSync(path, 'utf8');
  // The reviewer's probe: both observations are signed (both frames complete), only the final newline is missing.
  const noNewline = whole.slice(0, -1);
  writeFileSync(path, noNewline);
  const secondFrameStart = Buffer.byteLength(whole.split('\n').slice(0, 2).join('\n') + '\n');
  assert.throws(() => openReservations(path, {program: PROGRAM}), error => /unterminated record at byte offset/.test(error.message) && error.message.includes(String(secondFrameStart)));
  assert.equal(readFileSync(path, 'utf8'), noNewline, 'the file is untouched');
  assert.ok(!existsSync(`${path}.quarantine`));
  // A short frame.
  writeFileSync(path, whole + whole.split('\n')[2].slice(0, 90));
  assert.throws(() => openReservations(path, {program: PROGRAM}), /unterminated record at byte offset/);
  // A full-length frame whose checksum is wrong, with and without its newline.
  const framed = whole.split('\n')[2];
  const damaged = framed.replace(/:[0-9a-f]{64}:/, `:${'0'.repeat(64)}:`);
  for (const text of [`${whole}${damaged}\n`, `${whole}${damaged}`]) {
    writeFileSync(path, text);
    assert.throws(() => openReservations(path, {program: PROGRAM}), /unterminated record|fails its length or checksum/);
    assert.equal(readFileSync(path, 'utf8'), text);
  }
  // Trailing bytes after a good history.
  writeFileSync(path, `${whole}trailing`);
  assert.throws(() => openReservations(path, {program: PROGRAM}), /unterminated record at byte offset/);
  // Nothing was signed on any of these starts: the store never opened.
  assert.deepEqual(foldReservations(whole).watermark.get(`${PROGRAM}:1:${MINT}`), {obsTime: 1000n, signedSlot: 100n});
});

test('a complete frame that fails its checksum and bytes after a damaged frame both fail closed', () => {
  const path = join(dir, 'closed2.jsonl');
  const r = openReservations(path, {program: PROGRAM});
  r.reserve(obs(1000), bytes(1));
  r.close();
  const good = readFileSync(path, 'utf8');
  writeFileSync(path, `${good}${'9'.repeat(3)}:${'0'.repeat(64)}:garbage\n`);
  assert.throws(() => openReservations(path, {program: PROGRAM}), /fails its length or checksum/);
  const lines = good.split('\n');
  writeFileSync(path, `${lines[0]}\n${lines[1].slice(0, 40)}\n${lines[1]}\n`);
  assert.throws(() => openReservations(path, {program: PROGRAM}), /fails its length or checksum/);
});

test('the file carries a format header; a file without it stops startup and an empty file is initialised', () => {
  const path = join(dir, 'legacy.jsonl');
  writeFileSync(path, `${JSON.stringify({kind: 'reservation', program: PROGRAM})}\n`);
  assert.throws(() => openReservations(path, {program: PROGRAM}), /lacks the expected format header "PERPUP-RESERVATIONS v1"/);
  writeFileSync(path, 'PERPUP-RESERVATIONS v');
  assert.throws(() => openReservations(path, {program: PROGRAM}), /lacks the expected format header/);
  writeFileSync(path, '');
  const r = openReservations(path, {program: PROGRAM});
  r.close();
  assert.equal(readFileSync(path, 'utf8'), 'PERPUP-RESERVATIONS v1\n');
});

// A filesystem fault: the second append writes only a prefix of the frame and then fails. After that no further
// reservation can succeed in this process (so no signing call can happen), and a restart refuses the torn tail
// (no recovery code) for the operator to inspect.
function faultyIo(failOnWrite) {
  let writes = 0;
  return {writeSync(fd, buffer, offset, length) {
    writes++;
    if (writes === failOnWrite) {
      const done = writeSync(fd, buffer, offset, Math.min(25, length));
      assert.ok(done > 0);
      throw Object.assign(new Error('EIO: simulated disk error'), {code: 'EIO'});
    }
    return writeSync(fd, buffer, offset, length);
  }};
}

test('a persistence error poisons the store for the process lifetime: no retry, no further reservation', () => {
  const path = join(dir, 'poison.jsonl');
  const r = openReservations(path, {program: PROGRAM, io: faultyIo(3)});
  assert.equal(r.poisoned, null);
  r.reserve(obs(1000, 100n, 1), bytes(1));
  assert.throws(() => r.reserve(obs(1000, 100n, 2), bytes(2)), error => error instanceof ReservationPoisonedError && error.fatal === true);
  assert.ok(r.poisoned);
  for (let attempt = 0; attempt < 3; attempt++) {
    assert.throws(() => r.reserve(obs(1000, 100n, 2), bytes(2)), ReservationPoisonedError, 'the retry of the failed record');
    assert.throws(() => r.reserve(obs(1000, 100n, 1), bytes(1)), ReservationPoisonedError, 'even the already committed record');
    assert.throws(() => r.reserve(obs(2000), bytes(9)), ReservationPoisonedError);
  }
  r.close();
  assert.throws(() => openReservations(path, {program: PROGRAM}), /unterminated record at byte offset/, 'a restart refuses the torn prefix; the operator inspects it');
});

test('an fsync failure poisons the store as well', () => {
  const path = join(dir, 'poison-fsync.jsonl');
  let calls = 0;
  const r = openReservations(path, {program: PROGRAM, io: {fsyncSync: fd => { if (++calls === 2) throw new Error('EIO on fsync'); fsyncSync(fd); }}});
  assert.throws(() => r.reserve(obs(1000), bytes(1)), ReservationPoisonedError);
  assert.throws(() => r.reserve(obs(1001), bytes(2)), ReservationPoisonedError);
  r.close();
});

test('a partial write is completed: records bigger than one write call are written whole', () => {
  const path = join(dir, 'whole.jsonl');
  const r = openReservations(path, {program: PROGRAM});
  for (let i = 1; i <= 50; i++) r.reserve(obs(1000 + i), bytes(i));
  r.close();
  assert.equal(records(path).length, 50);
});

// A write that reports zero bytes makes no progress; looping on it would spin forever. It is an error instead.
function zeroWriteIo(atWrite) {
  let writes = 0;
  return {writeSync(fd, buffer, offset, length) {
    writes++;
    if (writes === atWrite) return 0;
    return writeSync(fd, buffer, offset, length);
  }};
}

test('a zero-byte write of a record is an error that poisons the store, not a loop', () => {
  const path = join(dir, 'zero-record.jsonl');
  const r = openReservations(path, {program: PROGRAM, io: zeroWriteIo(2)});
  assert.throws(() => r.reserve(obs(1000), bytes(1)), error => error instanceof ReservationPoisonedError && /wrote 0 bytes/.test(error.cause.message));
  assert.ok(r.poisoned);
  assert.throws(() => r.reserve(obs(1001), bytes(2)), ReservationPoisonedError);
  r.close();
});

test('a zero-byte write of the format header fails the open', () => {
  const path = join(dir, 'zero-header.jsonl');
  assert.throws(() => openReservations(path, {program: PROGRAM, io: zeroWriteIo(1)}), /wrote 0 bytes/);
});
