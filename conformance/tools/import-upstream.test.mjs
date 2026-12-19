// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {decodeBase58} from '../../client/lib/solana.mjs';
import {importRefresh} from './import-upstream.mjs';

const COMMIT = '0123456789abcdef'.repeat(2) + '01234567';
const CASES = ['Gain', 'Loss', 'Front', 'Free'];
const instruction = 'ixR = record { prog = 102; accs = [ 10, 11, 12 ]; signers = []; writable = [ 10, 12 ]; ixd = [ 10 ]; slot = 500; slot_ok = omega }';
const vector = [instruction, ...CASES.map((name, i) => {
  const account = k => `cond (eqb k ${k}) (record { lamports = 9007199254740993; owner = 102; executable = false; bytes = [ ${k}, 255 ] })`;
  const db = `db${name} k = ${account(12)} (${account(10)} (${account(11)} empty))`;
  const proofs = ['dex', 'mkt', 'pfl'].map((label, index) => {
    const proof = `fx-refresh-${name.toLowerCase()}-${label}`;
    return `pub ${proof} : after (perc.CoreRefresh.refreshLeg ixR db${name}) ${10 + index} ≡ [ ${i}, ${index} ]\nunfolding K\n${proof} = refl`;
  });
  return [db, ...proofs].join('\n\n');
})].join('\n');

test('converts the four cases deterministically and preserves literal bytes and privileges', () => {
  const imported = importRefresh(vector, COMMIT);
  assert.equal(JSON.stringify(imported), JSON.stringify(importRefresh(vector, COMMIT)));
  assert.deepEqual(imported.suite.referenceSha256, {});
  assert.equal(imported.fixtures.length, 4);
  imported.fixtures.forEach((f, i) => {
    assert.equal(f.name, `core.refresh-leg.${CASES[i].toLowerCase()}`);
    assert.deepEqual(f.source, {commit: COMMIT, generator: 'tools/gen_refresh.py', vector: 'src/RefreshFx.antt'});
    assert.equal(f.runtime.clock.slot, '500');
    const [ix] = f.transaction.instructions;
    assert.equal(ix.data, 'Cg==');
    assert.deepEqual([...decodeBase58(ix.programId, 32)], [102, ...Array(31).fill(0)]);
    assert.deepEqual(ix.accounts.map(a => a.isSigner), [false, false, false]);
    assert.deepEqual(ix.accounts.map(a => a.isWritable), [true, false, true]);
    for (const [j, meta] of ix.accounts.entries()) {
      const pre = f.accounts[j];
      const post = f.expect.accounts[j];
      assert.deepEqual([...decodeBase58(meta.pubkey, 32)], [10 + j, ...Array(31).fill(0)]);
      assert.equal(pre.address, meta.pubkey);
      assert.equal(pre.owner, ix.programId);
      assert.equal(pre.lamports, '9007199254740993');
      assert.deepEqual([...Buffer.from(pre.data, 'base64')], [10 + j, 255]);
      assert.deepEqual(post, {...pre, exists: true, data: Buffer.from([i, j]).toString('base64')});
    }
    const payer = f.accounts[3];
    assert.deepEqual(f.transaction.signers, [payer.address]);
    assert.equal(f.transaction.feePayer, payer.address);
    assert.deepEqual(f.expect.accounts[3], {...payer, exists: true, lamports: '995000'});
  });
});

test('rejects malformed or missing upstream literals instead of padding or guessing', () => {
  assert.throws(() => importRefresh(vector.replace('[ 12, 255 ]', '[ 12, 256 ]'), COMMIT), /byte out of range/);
  assert.throws(() => importRefresh(vector.replace('fx-refresh-gain-dex = refl', ''), COMMIT), /expected one fx-refresh-gain-dex/);
  assert.throws(() => importRefresh(vector.replace('ixR dbGain) 10', 'ixR dbGain) 11'), COMMIT), /unexpected post-state keys/);
  assert.throws(() => importRefresh(vector.replace('10 ≡ [ 0, 0 ]', '10 ≡ []'), COMMIT), /no successful fixed-size post-state/);
  assert.throws(() => importRefresh(vector.replace('empty))', 'empty)))'), COMMIT), /unexpected accounts/);
});
