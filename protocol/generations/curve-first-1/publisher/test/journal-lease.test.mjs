// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {mkdtempSync, readFileSync, rmSync, statSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, test} from 'node:test';
import {foldJournal, openJournal, reconcileDecision} from '../src/journal.mjs';
import {LeaseLostError, createMemoryLease} from '../src/lease.mjs';

const dir = mkdtempSync(join(tmpdir(), 'perpup-publisher-'));
after(() => rmSync(dir, {recursive: true, force: true}));
const packet = id => ({id, mint: 'M', signature: id, wire: 'AA==', lastValidBlockHeight: 100});

test('reconcileDecision never infers absence before the blockhash expired', () => {
  const p = packet('s');
  assert.equal(reconcileDecision(p, null, 100), 'rebroadcast', 'unknown signature, blockhash still valid');
  assert.equal(reconcileDecision(p, null, 101), 'expired', 'unknown signature after expiry');
  assert.equal(reconcileDecision(p, {confirmationStatus: 'confirmed', err: null}, 500), 'pending');
  assert.equal(reconcileDecision(p, {confirmationStatus: 'processed', err: {x: 1}}, 500), 'pending');
  assert.equal(reconcileDecision(p, {confirmationStatus: 'finalized', err: null}, 50), 'landed');
  assert.equal(reconcileDecision(p, {confirmationStatus: 'finalized', err: {InstructionError: [1, {Custom: 1010}]}}, 50), 'failed');
});

test('the journal persists packets before status lines and survives a restart', () => {
  const path = join(dir, 'journal.jsonl');
  const j = openJournal(path);
  j.recordPacket(packet('a'));
  j.recordPacket(packet('b'));
  j.recordStatus('a', 'send-error', 'rpc-503');
  j.recordStatus('b', 'landed');
  assert.throws(() => j.recordPacket(packet('a')));
  assert.throws(() => j.recordStatus('b', 'sent'), undefined, 'terminal packets stay terminal');
  j.close();
  assert.equal(statSync(path).mode & 0o777, 0o600);
  const again = openJournal(path);
  assert.deepEqual(again.unresolved().map(p => [p.id, p.status, p.detail]), [['a', 'send-error', 'rpc-503']]);
  assert.deepEqual(again.unresolved('other'), []);
  again.close();
  assert.equal(readFileSync(path, 'utf8').trim().split('\n').length, 4);
});

test('a damaged journal stops the service instead of being skipped', () => {
  assert.throws(() => foldJournal('{"kind":"status","id":"x","status":"sent"}\n'), /unknown packet/);
  assert.throws(() => foldJournal('not json\n'), /not JSON/);
  assert.throws(() => foldJournal(JSON.stringify({kind: 'packet', id: 'x'}) + '\n'), /lacks/);
  const p = JSON.stringify({kind: 'packet', ...packet('x')});
  assert.throws(() => foldJournal(`${p}\n${p}\n`), /repeats/);
});

test('memory lease: one writer, and a lost lease is detected before signing', () => {
  const a = createMemoryLease('feed-x');
  const b = createMemoryLease('feed-x');
  a.acquire();
  assert.throws(() => b.acquire(), LeaseLostError);
  a.assertHeld();
  assert.throws(() => b.assertHeld(), LeaseLostError);
  a.release();
  assert.throws(() => a.assertHeld(), LeaseLostError);
  b.acquire();
  b.release();
});

