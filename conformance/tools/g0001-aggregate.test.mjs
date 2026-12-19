// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {validateFixture} from '../../tools/conformance/format.mjs';
import {aggregateVectors, generate} from './g0001-aggregate.mjs';

// In-memory layout checks only. The runner binds the real draft address and ELF separately.
const address = '5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV';
const vectors = aggregateVectors(address, '0'.repeat(64));
test('Aggregate has five accounts and each failure preserves the feed and both records', () => {
  for (const vector of vectors) {
    assert.deepEqual(validateFixture(vector), []);
    const [ix] = vector.transaction.instructions;
    assert.equal(ix.accounts.length, 5);
    assert.deepEqual(ix.accounts.map(a => a.isWritable), [true, true, false, false, false]);
    if (vector.expect.error || vector.name.endsWith('.repeat')) {
      assert.deepEqual(new Set(vector.expect.unchanged), new Set(ix.accounts.slice(1, 4).map(a => a.pubkey)));
    }
  }
  assert.deepEqual(vectors.filter(v => v.expect.error).map(v => v.expect.error.code), [1011, 1017, 1017, 1010, 1013]);
});
test('odd spread rounds the midpoint down and the uncertainty up at the inclusive slot limit', () => {
  const [v] = vectors;
  const bytes = a => Buffer.from(a.data, 'base64');
  const [a, b] = v.accounts.slice(2).map(bytes);
  const out = bytes(v.expect.accounts[1]);
  assert.equal(out.length, 240);
  assert.equal(out.readBigInt64LE(73) * 2n + 1n, a.readBigUInt64LE(112) + b.readBigUInt64LE(112));
  assert.equal(out.readBigUInt64LE(81), b.readBigUInt64LE(120) + 2n);
  assert.equal(out.readBigUInt64LE(125) - out.readBigUInt64LE(208), 150n);
  assert.equal(out.readBigUInt64LE(216), a.readBigUInt64LE(128));
  assert.equal(out.readBigUInt64LE(224), b.readBigUInt64LE(128));
  assert.equal(out.readInt8(232), -1);
});
test('the even spread adds one atom at the specification confidence offset', () => {
  const layouts = JSON.parse(readFileSync(new URL('../../protocol/generations/g0001/spec/accounts.json', import.meta.url)));
  const feed = layouts.accounts.find(a => a.id === 'marketFeed');
  const even = vectors.find(v => v.name.endsWith('.even-spread'));
  const output = Buffer.from(even.expect.accounts[1].data, 'base64');
  for (const field of ['conf', 'emaConf']) {
    assert.equal(output.readBigUInt64LE(feed.fields.find(f => f.name === field).offset), 9n);
  }
});
test('an arbitrary input file cannot become the suite reference executable', () => {
  assert.throws(() => generate(address, new URL(import.meta.url)), /BPF ELF/);
});
