// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { policyCommitment, values } from './commitment.mjs';

test('the commitment depends on every name and value and on their order', () => {
  const entries = values();
  const digest = (list) => policyCommitment(list).toString('hex');
  const seen = new Set([digest(entries)]);
  entries.forEach(([name, value], i) => {
    seen.add(digest(entries.with(i, [name, value + 1n])));
    seen.add(digest(entries.with(i, [`${name}X`, value])));
  });
  seen.add(digest([...entries].reverse()));
  assert.equal(seen.size, 2 * entries.length + 2);
  assert.equal(entries[0][0], 'FORMULAS');
});

test('a constant in another form is refused instead of left out', () => {
  assert.throws(() => values('abbrev A : UInt64 := 0x10\n### Formulas'));
  assert.throws(() => values('### Formulas'));
  assert.deepEqual(values('abbrev A : UInt64 := 7\n### Formulas\nabbrev B : UInt64 := 9'), [['A', 7n]]);
});
