// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {marketInstanceAddress, mintSlotAddress} from '../../g0003/client/addresses.mjs';
import {decodeMarketRecord, decodeMintSlot, hasNoShares, markEmptied, markResolved, newCurve, open as opening, sharesOfPool} from './reopen.mjs';
import {SITE} from './exit-fixtures.mjs';
import {describe} from './summary.mjs';

const NOBODY = '11111111111111111111111111111111';
const HELD = 'So11111111111111111111111111111111111111112';
const config = {head: HELD, headVersion: 2n, curveTarget: 500_000_000n, curveFeeBps: 95n};
const terms = {target: 500_000_000n, feeBps: 95n};
const slot = (extra = {}) => ({lastEpoch: 0, fundingCurve: NOBODY, lastReleaseSeq: 2n, ...extra});
const open = {resolved: 0, emptied: 0};
const none = {supply: 0n, locked: 0n, pendingRedeem: 0n, owed: 0n};
const some = {...none, supply: 1n};
const state = extra => ({config, slot: slot(), record: open, shares: some, terminal: false, holder: null, ...extra});

test('the coin of an emptied or finished market gets its next epoch', () => {
  assert.deepEqual(newCurve(state({slot: null})), {possible: true, next: 'open', epoch: 0, terms});
  for (const record of [{resolved: 1, emptied: 0}, {resolved: 0, emptied: 1}]) {
    assert.deepEqual(newCurve(state({record})), {possible: true, next: 'open', epoch: 1, terms});
  }
  assert.equal(newCurve(state({config: {...config, headVersion: 3n}})).next, 'open');
});

test('a pool without a share asks for the mark, and one share in any field blocks', () => {
  assert.deepEqual(newCurve(state({shares: none})), {possible: true, next: 'markEmptied', epoch: 1, terms});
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
  assert.deepEqual(newCurve(held(1n)), {possible: true, next: 'open', epoch: 1, terms});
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

test('the slot of a coin names no market in its reserved bytes', () => {
  const data = Buffer.alloc(160);
  data.write('PUMSLOT3');
  data.writeUInt16LE(3, 10);
  const slot = decodeMintSlot(data);
  assert.deepEqual([slot.lastEpoch, slot.fundingCurve, slot.lastInstance, 'recommended' in slot], [3, NOBODY, NOBODY, false]);
  for (const at of [112, 143]) {
    const other = Buffer.from(data);
    other[at] = 1;
    assert.throws(() => decodeMintSlot(other), /reserved bytes/);
  }
});

test('MarkEmptied names seven accounts and no signer', () => {
  const ix = markEmptied(HELD, {mint: HELD, epoch: 3, verifier: NOBODY, release: HELD, market: HELD, pool: HELD, shareMint: HELD});
  assert.deepEqual(ix.keys.map(k => [k.isSigner, k.isWritable]), [[false, true], [false, true], [false, false], [false, false],
    [false, false], [false, false], [false, false]]);
  assert.equal(ix.keys[0].pubkey, mintSlotAddress(HELD, HELD));
  assert.equal(ix.keys[1].pubkey, marketInstanceAddress(HELD, HELD, 3));
  assert.deepEqual([...ix.data], [13]);
});

const PLATFORM = {curve: SITE.curve, register: SITE.register, quoteMint: SITE.quoteMint, tokenProgram: SITE.tokenProgram};
const opened = {mint: SITE.mint, epoch: 0, payer: HELD, rentBase: 890_880n, rentPerByte: 6_960n, slotFund: 2_004_480n, lastInstance: null};

/** The packet read by the layout of the Curve, without the client's own helpers. */
function readOpening(data) {
  const view = new DataView(Uint8Array.from(data).buffer);
  return {size: view.byteLength, opcode: view.getUint8(0), mint: Buffer.from(data.subarray(1, 33)).toString('hex'), epoch: view.getUint16(33, true),
    rentBase: view.getBigUint64(35, true), rentPerByte: view.getBigUint64(43, true), slotFund: view.getBigUint64(51, true),
    target: view.getBigUint64(59, true), feeBps: view.getBigUint64(67, true)};
}

test('the packet of an opening carries the target and the fee that the opener saw', async () => {
  const seen = newCurve(state({slot: null})).terms;
  const ix = opening(PLATFORM, {...opened, ...seen});
  assert.deepEqual(readOpening(ix.data), {size: 75, opcode: 0, mint: decodeBase58(SITE.mint, 32).toString('hex'), epoch: 0, rentBase: 890_880n,
    rentPerByte: 6_960n, slotFund: 2_004_480n, target: 500_000_000n, feeBps: 95n});
  assert.equal(ix.keys.length, 13);
  // What is shown before signing is read out of that packet.
  const {summary, accounts} = await describe(SITE, {}, [ix]);
  assert.deepEqual(summary, [{does: 'opens a curve', curve: ix.keys[1].pubkey, coin: SITE.mint, epoch: 0, targetUsdcBaseUnits: 500_000_000n, feeBps: 95n}]);
  assert.deepEqual(accounts.map(({size, lamports}) => [size, lamports]),
    [...[576, 82, 165, 165].map(size => [size, 890_880n + 6_960n * BigInt(size)]), [160, 2_004_480n]]);
});

test('a later config changes neither the terms that were read nor a packet built from them', () => {
  const held = {...config};
  const {terms: seen} = newCurve(state({slot: null, config: held}));
  Object.assign(held, {curveTarget: 1n, curveFeeBps: 80n});
  assert.deepEqual(seen, terms);
  const {target, feeBps} = readOpening(opening(PLATFORM, {...opened, ...seen}).data);
  assert.deepEqual({target, feeBps}, terms);
});

test('an opening without its target or fee is not built, and one with the released length is not told', async () => {
  for (const missing of ['target', 'feeBps']) assert.throws(() => opening(PLATFORM, {...opened, ...terms, [missing]: undefined}), RangeError);
  const ix = opening(PLATFORM, {...opened, ...terms});
  for (const data of [ix.data.subarray(0, 59), Buffer.concat([ix.data, Buffer.alloc(1)])]) {
    await assert.rejects(describe(SITE, {}, [{...ix, data}]), /does not name its target and fee/);
  }
});

const ENDED = {mint: SITE.mint, epoch: 0, verifier: NOBODY, release: HELD, market: HELD, pool: HELD, shareMint: HELD};
const MARKS = [[markEmptied, 'marks the pool of a coin as emptied, so that the coin can get a new curve'],
  [markResolved, 'marks the market of a coin as ended, so that the coin can get a new curve']];

test('the mark in front of an opening is told, and with it the signed terms', async () => {
  for (const [mark, does] of MARKS) {
    const ix = opening(PLATFORM, {...opened, ...terms, epoch: 1, lastInstance: marketInstanceAddress(SITE.register, SITE.mint, 0)});
    const {summary, accounts} = await describe(SITE, {}, [mark(SITE.register, ENDED), ix]);
    assert.deepEqual(summary, [
      {does, record: marketInstanceAddress(SITE.register, SITE.mint, 0), market: HELD, pool: HELD},
      {does: 'opens a curve', curve: ix.keys[1].pubkey, coin: SITE.mint, epoch: 1, targetUsdcBaseUnits: 500_000_000n, feeBps: 95n},
    ]);
    assert.deepEqual(accounts.map(({size}) => size), [576, 82, 165, 165]);
  }
});

test('every other instruction of the Register, and a mark in another form, is not told', async () => {
  const refused = ix => assert.rejects(describe(SITE, {}, [ix]), /cannot be told|not signed/);
  const known = MARKS.map(([mark]) => mark(SITE.register, ENDED));
  const opcodes = known.map(({data}) => data[0]);
  for (let op = 0; op < 256; op++) if (!opcodes.includes(op)) await refused({...known[0], data: Buffer.from([op])});
  for (const ix of known) {
    await refused({...ix, data: Buffer.concat([ix.data, Buffer.alloc(1)])});
    await refused({...ix, keys: ix.keys.slice(1)});
    await refused({...ix, programId: HELD});
  }
});
