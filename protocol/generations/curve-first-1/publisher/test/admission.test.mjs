// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Depth evidence is in memory only and is dated by the depth snapshot's own Mainnet block time.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {DEPTH_EVIDENCE_VALIDITY_SECONDS, admissionRecord, admissionState, admittedMap, memoryAdmissionStore} from '../src/admission.mjs';

const venue = (id, sourceVenue, depth) => ({feedVenue: {id}, venue: sourceVenue, pool: `Pool${id}`, depthMicros: BigInt(depth) * 1_000_000n});

test('validity runs exactly 24 hours from the snapshot time, not from receipt', () => {
  const record = admissionRecord({admitted: [venue(1, 'orca', 9_000), venue(3, 'meteora', 7_000)], pairs: [[1, 3]], depthMicros: 16_000_000_000n, snapshotTimeSeconds: 1_000});
  assert.equal(record.admittedAt, '1000');
  assert.equal(record.expiresAt, String(1_000 + DEPTH_EVIDENCE_VALIDITY_SECONDS));
  assert.equal(admissionState(record, 1_000 + DEPTH_EVIDENCE_VALIDITY_SECONDS - 1), 'valid');
  assert.equal(admissionState(record, 1_000 + DEPTH_EVIDENCE_VALIDITY_SECONDS), 'expired');
  assert.equal(admissionState(null, 5), 'none');
  const view = admittedMap(record);
  assert.deepEqual(view.pairs, [[1, 3]]);
  assert.deepEqual([...view.venues.keys()], [1, 3]);
});

test('the store keeps records in memory only', () => {
  const store = memoryAdmissionStore();
  assert.equal(store.get('m'), null);
  store.put('m', {admittedAt: '1'});
  assert.deepEqual(store.get('m'), {admittedAt: '1'});
  assert.equal(memoryAdmissionStore().get('m'), null, 'a new process starts with no evidence');
});
