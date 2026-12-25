// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {marketInstanceAddress, mintSlotAddress} from '../../g0003/client/addresses.mjs';
import {decodeMarketRecord, hasNoShares, markEmptied, newCurve, sharesOfPool} from './reopen.mjs';

const NOBODY = '11111111111111111111111111111111';
const HELD = 'So11111111111111111111111111111111111111112';
const config = {head: HELD, headVersion: 2n};
const slot = (extra = {}) => ({lastEpoch: 0, fundingCurve: NOBODY, lastReleaseSeq: 2n, ...extra});
const open = {resolved: 0, emptied: 0};
const none = {supply: 0n, locked: 0n, pendingRedeem: 0n, owed: 0n};
const some = {...none, supply: 1n};
const state = extra => ({config, slot: slot(), record: open, shares: some, terminal: false, holder: null, ...extra});

test('the coin of an emptied or finished market gets its next epoch', () => {
  assert.deepEqual(newCurve(state({slot: null})), {possible: true, next: 'open', epoch: 0});
  for (const record of [{resolved: 1, emptied: 0}, {resolved: 0, emptied: 1}]) {
    assert.deepEqual(newCurve(state({record})), {possible: true, next: 'open', epoch: 1});
  }
  assert.equal(newCurve(state({config: {head: HELD, headVersion: 3n}})).next, 'open');
});

test('a pool without a share asks for the mark, and one share in any field blocks', () => {
  assert.deepEqual(newCurve(state({shares: none})), {possible: true, next: 'markEmptied', epoch: 1});
  for (const field of Object.keys(none)) {
    const shares = {...none, [field]: 1n};
    assert.equal(hasNoShares(shares), false);
    assert.deepEqual(newCurve(state({shares})), {possible: false, next: null, reason: 'shares', shares});
  }
  assert.equal(newCurve(state({terminal: true})).next, 'markResolved');
});

test('a curve in the slot blocks unless a later release overtook it', () => {
  const held = version => state({slot: slot({fundingCurve: HELD}), holder: {headVersion: version}, record: null, shares: null});
  for (const version of [0n, 2n]) assert.equal(newCurve(held(version)).reason, 'curveOpen');
  assert.deepEqual(newCurve(held(1n)), {possible: true, next: 'open', epoch: 1});
  assert.equal(newCurve(state({config: {head: NOBODY, headVersion: 0n}})).reason, 'noRelease');
  assert.equal(newCurve(state({slot: slot({lastEpoch: 65535})})).reason, 'lastEpoch');
});

test('the shares of a pool are the mint supply and three words of the record', () => {
  const pool = Buffer.alloc(640), mint = Buffer.alloc(82);
  mint.writeBigUInt64LE(1n, 36);
  [[504, 2n], [568, 3n], [584, 4n]].forEach(([at, v]) => pool.writeBigUInt64LE(v, at));
  assert.deepEqual(sharesOfPool(pool, mint), {supply: 1n, locked: 2n, pendingRedeem: 3n, owed: 4n});
});

test('the market record keeps its released layout around the emptied byte', () => {
  const data = Buffer.alloc(320);
  data.write('PUMKTI03');
  data.writeBigUInt64LE(1n, 360 - 88);
  assert.equal(decodeMarketRecord(data).emptied, 0);
  data[12] = 1;
  const record = decodeMarketRecord(data);
  assert.deepEqual([record.emptied, record.resolved, record.releaseSeq], [1, 0, 1n]);
  assert.equal(data[12], 1, 'the input is not changed');
  data[12] = 2;
  assert.throws(() => decodeMarketRecord(data), /emptied/);
  data[12] = 1; data[13] = 1;
  assert.throws(() => decodeMarketRecord(data));
});

test('MarkEmptied names seven accounts and no signer', () => {
  const ix = markEmptied(HELD, {mint: HELD, epoch: 3, verifier: NOBODY, release: HELD, market: HELD, pool: HELD, shareMint: HELD});
  assert.deepEqual(ix.keys.map(k => [k.isSigner, k.isWritable]), [[false, true], [false, true], [false, false], [false, false],
    [false, false], [false, false], [false, false]]);
  assert.equal(ix.keys[0].pubkey, mintSlotAddress(HELD, HELD));
  assert.equal(ix.keys[1].pubkey, marketInstanceAddress(HELD, HELD, 3));
  assert.deepEqual([...ix.data], [13]);
});
