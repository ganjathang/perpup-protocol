// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {validateFixture} from '../../tools/conformance/format.mjs';
import {positionVectors} from './g0001-position.mjs';

const program = '5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV';
const core = '11111111111111111111111111111112';
const vectors = positionVectors(program, core, '0'.repeat(64));
test('AssertPosition vectors preserve both read-only accounts and charge only the fee', () => {
  for (const v of vectors) {
    assert.deepEqual(validateFixture(v), []);
    const [ix] = v.transaction.instructions;
    assert.equal(ix.programId, program);
    const data = Buffer.from(ix.data, 'base64');
    assert.equal(data.length, 10);
    assert.equal(data[0], 17);
    assert.deepEqual(ix.accounts, v.accounts.slice(1).map(a => ({
      pubkey: a.address, isSigner: false, isWritable: false,
    })));
    assert.deepEqual(v.accounts.slice(1).map(a => a.owner), [core, core]);
    assert.deepEqual(v.expect.unchanged, ix.accounts.map(a => a.pubkey));
    assert.deepEqual(v.expect.accounts, [{...v.accounts[0], lamports: '9995000', exists: true}]);
  }
});
test('AssertPosition covers flat and both directions, malformed requests and error precedence', () => {
  assert.deepEqual(vectors.filter(v => !v.expect.error).map(v =>
    Buffer.from(v.transaction.instructions[0].data, 'base64')[1]), [1, 2, 0, 0]);
  assert.deepEqual(vectors.filter(v => v.expect.error).map(v => v.expect.error.code),
    [902, 902, 902, 901, 901, 925, 926, 926, 926, 926]);
});
