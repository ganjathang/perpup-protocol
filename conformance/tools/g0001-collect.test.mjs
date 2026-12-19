// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {validateFixture} from '../../tools/conformance/format.mjs';
import {collectVectors} from './g0001-collect.mjs';

const cases = collectVectors('5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV',
  '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU', '0'.repeat(64));
const bytes = a => Buffer.from(a.data, 'base64');
test('CollectLocked consumes a lot once and conserves token atoms at both rounding endpoints', () => {
  const transfers = [];
  for (const v of cases) {
    assert.deepEqual(validateFixture(v), []);
    const after = a => v.expect.accounts.find(b => b.address === a.address) ?? a;
    const [, , lot, , source, recipient] = v.accounts;
    if (v.expect.error) {
      assert.deepEqual(v.expect.unchanged, v.accounts.slice(1).map(a => a.address));
      continue;
    }
    assert.equal(bytes(after(lot))[9], 1);
    const balance = a => bytes(a).readBigUInt64LE(64);
    assert.equal(balance(source) - balance(after(source)), balance(after(recipient)));
    transfers.push(balance(after(recipient)));
  }
  assert.deepEqual(transfers, [0n, 2n, 1n, 3n]);
  assert.deepEqual(cases.filter(v => v.expect.error).map(v => v.expect.error.code), [930, 901, 929, 904]);
});
