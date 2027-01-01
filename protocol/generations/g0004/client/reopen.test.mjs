// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {isKey} from './bytes.mjs';
import test from 'node:test';
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {curveAddresses, marketRecordAddress, slotAddress} from './addresses.mjs';
import {offerKey} from './offer.mjs';
import {decodeMarketRecord, decodeMintSlot, hasNoShares, markEmptied, markResolved, newCurve, open as openCurve, sharesOfPool} from './reopen.mjs';
import {SITE, sourceRecord} from './exit-fixtures.mjs';
import {describe} from './summary.mjs';

const NOBODY = '11111111111111111111111111111111';
const HELD = 'So11111111111111111111111111111111111111112';
const config = {head: HELD, headVersion: 2n};
const {terms} = SITE;
const OFFER = offerKey({coin: SITE.mint, ...terms});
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
  assert.equal(newCurve(state({config: {...config, headVersion: 3n}})).next, 'open');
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
  const ix = markEmptied(HELD, {offer: OFFER, epoch: 3, verifier: NOBODY, release: HELD, market: HELD, pool: HELD, shareMint: HELD});
  assert.deepEqual(ix.keys.map(k => [k.isSigner, k.isWritable]), [[false, true], [false, true], [false, false], [false, false],
    [false, false], [false, false], [false, false]]);
  assert.equal(ix.keys[0].pubkey, slotAddress(HELD, OFFER));
  assert.equal(ix.keys[1].pubkey, marketRecordAddress(HELD, OFFER, 3));
  assert.deepEqual([...ix.data], [13]);
});

const PLATFORM = {curve: SITE.curve, register: SITE.register, quoteMint: SITE.quoteMint, tokenProgram: SITE.tokenProgram,
  priceProgram: HELD};
/** The opening with a finished source at the price account that it names, where it names one. */
const opening = (platform, asked) => openCurve(platform, {...asked,
  source: isKey(asked.priceAccount) ? sourceRecord(asked.priceAccount, asked.coin, platform.priceProgram) : null});
const opened = {coin: SITE.mint, epoch: 0, payer: HELD, rentBase: 890_880n, rentPerByte: 6_960n, slotFund: 2_004_480n, lastInstance: null};

/** The packet read by the layout of the Curve, without the client's own helpers. */
function readOpening(data) {
  const view = new DataView(Uint8Array.from(data).buffer);
  return {size: view.byteLength, opcode: view.getUint8(0), mint: Buffer.from(data.subarray(1, 33)).toString('hex'), epoch: view.getUint16(33, true),
    rentBase: view.getBigUint64(35, true), rentPerByte: view.getBigUint64(43, true), slotFund: view.getBigUint64(51, true),
    target: view.getBigUint64(59, true), curveFee: view.getUint16(67, true),
    tradingFee: view.getUint16(69, true), leverage: view.getUint8(71), priceAccount: Buffer.from(data.subarray(72, 104)).toString('hex'), kind: view.getUint8(104)};
}

const told = (ix, epoch) => ({does: 'opens a curve', curve: ix.keys[1].pubkey, coin: SITE.mint, epoch, targetUsdcBaseUnits: 500_000_000n, curveFeeBps: 95n,
  tradingFeeBps: 25n, leverage: terms.leverage, priceAccount: terms.priceAccount, poolFills: 'along the price path', payer: ix.keys[0].pubkey, shareMint: ix.keys[2].pubkey,
  reserveEscrow: ix.keys[3].pubkey, feeEscrow: ix.keys[4].pubkey});

test('the packet of an opening carries the six terms, and its accounts are those of the terms', async () => {
  const ix = opening(PLATFORM, {...opened, ...terms});
  assert.deepEqual(readOpening(ix.data), {size: 105, opcode: 0, mint: decodeBase58(SITE.mint, 32).toString('hex'), epoch: 0, rentBase: 890_880n,
    rentPerByte: 6_960n, slotFund: 2_004_480n, target: 500_000_000n, curveFee: 95, tradingFee: 25, leverage: 3, priceAccount: decodeBase58(terms.priceAccount, 32).toString('hex'), kind: 0});
  assert.equal(ix.keys.length, 14);
  assert.deepEqual(ix.keys[13], {pubkey: terms.priceAccount, isSigner: false, isWritable: false});
  assert.deepEqual([1, 9, 11].map(i => ix.keys[i].pubkey), [curveAddresses(SITE.curve, OFFER, 0).curve, slotAddress(SITE.register, OFFER), SITE.mint]);
  // What is shown before signing is read out of that packet.
  const {summary, accounts} = await describe(SITE, {}, [ix], {terms});
  assert.deepEqual(summary, [told(ix, 0)]);
  assert.deepEqual(accounts.map(({size, lamports}) => [size, lamports]),
    [...[688, 82, 165, 165].map(size => [size, 890_880n + 6_960n * BigInt(size)]), [160, 2_004_480n]]);
});

test('an opening whose accounts belong to other terms, another coin or another epoch is not told', async () => {
  const ix = opening(PLATFORM, {...opened, ...terms});
  const others = [{target: terms.target + 1_000_000n}, {curveFee: 96n}, {tradingFee: 24n}, {leverage: 2n}, {priceAccount: HELD}, {kind: 1n}].map(other => opening(PLATFORM, {...opened, ...terms, ...other}));
  others.push(opening(PLATFORM, {...opened, ...terms, coin: HELD}), opening(PLATFORM, {...opened, ...terms, epoch: 1}));
  for (const other of others) {
    assert.notEqual(other.keys[1].pubkey, ix.keys[1].pubkey);
    await assert.rejects(describe(SITE, {}, [{...ix, data: other.data}]), /accounts are not those of its terms/);
    await assert.rejects(describe(SITE, {}, [{...other, data: ix.data}]), /accounts are not those of its terms/);
  }
  for (const i of [1, 9, 11, 13]) {
    await assert.rejects(describe(SITE, {}, [{...ix, keys: ix.keys.with(i, {...ix.keys[i], pubkey: HELD})}]), /accounts are not those of its terms/);
  }
});

test('an opening with other terms than the chosen ones is not told', async () => {
  const ix = opening(PLATFORM, {...opened, ...terms, tradingFee: 24n});
  assert.equal((await describe(SITE, {}, [ix])).summary[0].tradingFeeBps, 24n);
  await assert.rejects(describe(SITE, {}, [ix], {terms}), /other terms than those chosen/);
});

test('an opening without one of its terms or with one out of range is not built, and one of another length is not told', async () => {
  for (const missing of Object.keys(terms)) assert.throws(() => opening(PLATFORM, {...opened, ...terms, [missing]: undefined}), RangeError);
  for (const wrong of [{target: 1n}, {curveFee: 79n}, {tradingFee: 1_001n}, {leverage: 4n}, {priceAccount: 'no address'}, {kind: 2n}]) assert.throws(() => opening(PLATFORM, {...opened, ...terms, ...wrong}), RangeError);
  const ix = opening(PLATFORM, {...opened, ...terms});
  for (const data of [ix.data.subarray(0, 59), Buffer.concat([ix.data, Buffer.alloc(1)])]) {
    await assert.rejects(describe(SITE, {}, [{...ix, data}]), /does not name all its terms/);
  }
});

const ENDED = {offer: OFFER, epoch: 0, verifier: NOBODY, release: HELD, market: HELD, pool: HELD, shareMint: HELD};
const MARKS = [[markEmptied, 'marks the pool as emptied, so that its offer can get a new curve'],
  [markResolved, 'marks the market as ended, so that its offer can get a new curve']];

test('the mark in front of an opening is told, and with it the signed terms', async () => {
  for (const [mark, does] of MARKS) {
    const ix = opening(PLATFORM, {...opened, ...terms, epoch: 1, lastInstance: marketRecordAddress(SITE.register, OFFER, 0)});
    const {summary, accounts} = await describe(SITE, {}, [mark(SITE.register, ENDED), ix]);
    assert.deepEqual(summary, [
      {does, record: marketRecordAddress(SITE.register, OFFER, 0), market: HELD, pool: HELD},
      told(ix, 1),
    ]);
    assert.deepEqual(accounts.map(({size}) => size), [688, 82, 165, 165]);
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
