// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {harnessIds} from '../sources/generate.mjs';
import {pack} from './bytes.mjs';
import {SYSTEM_PROGRAM, reservedMarketAddress} from './addresses.mjs';
import {SIZE, MAGIC, LAYOUTS as CORE} from './core-accounts.mjs';
import {ERROR, SIDE, quote} from './matcher.mjs';
import {startAfterPurchase} from './instructions/graduation.mjs';
import {NUMBERS, PAGE, REUSE_SLOTS, chooseReservation, marketCeiling, matcherQuantities, openingRoom, readPool, reservationNumber, reservationRent,
  reservedCeiling} from './graduation.mjs';

const WRAPPER = 'Sysvar1nstructions1111111111111111111111111';

const CORE_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const POOL = 'ComputeBudget111111111111111111111111111111';

// A pool whose capacity is 750,001 at this mark, with room for twice that.
const POOL_NOW = {money: 500_000_000n, depth: 450_000_750n, halfSpread: 20n, skew: 3n, slope: 800n, maxOi: 1_500_002n, baseCapacity: 750_001n};
const MARKET = {mark: 40_000_000n, bandBps: 1_667n};
/** The record of a check of a source without looks. */
const NO_LOOK = {gapBps: 0n, follower: 0n, lookPrice: 0n, lookSlot: 0n, high: 0n, low: 0n};
/** `openingRoom` in a market with `open` contracts on its larger side, whose price is `age` slots old and may be 50. */
const roomFor = (pool, {mark, bandBps, open, ceiling, state = 'active', age = 0n, ...ask}) => openingRoom(pool, {record: NO_LOOK, ...ask, slot: 1_000n + age,
  market: {state, markPrice: mark, imBps: bandBps + 1_667n, mmBps: 1_667n, maxOi: ceiling, oiLong: open, oiShort: 0n,
    lastOracleSlot: 1_000n, maxStaleness: 50n}});

function market({maxOi, slot, status = 0, mark = 0n}) {
  const data = Buffer.alloc(SIZE.market);
  data.writeUInt32LE(MAGIC.market, 0);
  data[CORE.market.status[1]] = status;
  data.writeBigUInt64LE(maxOi, CORE.market.maxOi[1]);
  data.writeBigUInt64LE(mark, CORE.market.markPrice[1]);
  data.writeBigUInt64LE(slot, CORE.market.lastOracleSlot[1]);
  return {owner: CORE_PROGRAM, data};
}
const PRICE = 'ComputeBudget111111111111111111111111111111';
const nth = n => reservationNumber(PRICE, n);
const chooses = (accounts, over = {}) => {
  const at = new Map(Object.entries(accounts).map(([n, a]) => [reservedMarketAddress(WRAPPER, POOL, nth(Number(n))), a]));
  return chooseReservation({wrapper: WRAPPER, core: CORE_PROGRAM, pool: POOL, price: PRICE, ceiling: 1000n, slot: 10_000n,
    load: async addresses => addresses.map(a => at.get(a) ?? null), ...over});
};

test('a number names the price account by its first seven bytes', () => {
  assert.equal(nth(7) >> 8n, nth(0) >> 8n);
  assert.equal(nth(7) & 0xffn, 7n);
  assert.equal(nth(0) >> 8n, pack(['key', PRICE]).readBigUInt64LE(0) >> 8n);
});

test('an empty pool gets number zero', async () => {
  assert.deepEqual(await chooses({}), {number: nth(0), reserved: false});
});

test('a reservation is used while its ceiling is between one half and the whole of the current one', async () => {
  for (const [ceiling, maxOi, reserved] of [[1000n, 499n, false], [1000n, 500n, true], [1000n, 1000n, true], [1000n, 1001n, false],
    [1001n, 500n, false], [1001n, 501n, true], [1n, 1n, true]]) {
    assert.deepEqual(await chooses({0: market({maxOi, slot: 9_999n})}, {ceiling}), {number: nth(reserved ? 0 : 1), reserved}, `${ceiling} ${maxOi}`);
  }
});

test('a reservation that is old, priced, winding down or of this slot is passed over', async () => {
  const good = market({maxOi: 800n, slot: 9_999n});
  for (const other of [market({maxOi: 800n, slot: 10_000n - REUSE_SLOTS - 1n}), market({maxOi: 800n, slot: 9_999n, mark: 1n}),
    market({maxOi: 800n, slot: 9_999n, status: 1}), market({maxOi: 800n, slot: 10_000n})]) {
    assert.deepEqual(await chooses({0: other, 1: good}), {number: nth(1), reserved: true});
  }
  assert.deepEqual(await chooses({0: market({maxOi: 800n, slot: 10_000n - REUSE_SLOTS})}), {number: nth(0), reserved: true});
});

test('lamports at an address do not take its number, and a full page leads to the next', async () => {
  assert.deepEqual(await chooses({0: {owner: SYSTEM_PROGRAM, data: Buffer.alloc(0)}}), {number: nth(0), reserved: false});
  const full = Object.fromEntries(Array.from({length: PAGE}, (_, i) => [i, market({maxOi: 1n, slot: 9_999n})]));
  assert.deepEqual(await chooses(full), {number: nth(PAGE), reserved: false});
  const all = Object.fromEntries(Array.from({length: NUMBERS}, (_, i) => [i, market({maxOi: 1n, slot: 9_999n})]));
  await assert.rejects(chooses(all), /no free reservation number/);
});

test('the quantities of a graduation', () => {
  const price = 50_000_000n;
  const depth = 40_000_000_000n;
  assert.equal(marketCeiling(price, depth), depth * 15n / 100n * 4n / 45n * 1_000_000n / price);
  const quantities = matcherQuantities(price, depth, 500_000_000n);
  assert.deepEqual(quantities, {depth: 6_000_000_000n, baseCapacity: 666_666n});
  assert.equal(reservationRent({rentBase: 890_880n, rentPerByte: 6_960n}), 890_880n + 6_960n * 456n);
});

test('a reservation asks for three quarters of the ceiling, rounded up, which loses no contract of the capacity', () => {
  const [price, depth] = [50_000_000n, 3_000_005_000n];
  assert.equal(marketCeiling(price, depth), 800_001n);
  assert.equal(reservedCeiling(price, depth), 600_001n);
  assert.deepEqual(matcherQuantities(price, depth, 500_000_000n), {depth: 450_000_750n, baseCapacity: 600_001n});
  assert.equal(reservedCeiling(price, 5_000n), 1n);
  assert.equal(reservedCeiling(price, 3_000n), 0n);
});

test('the opening room adds to the pool up to the smaller of the matcher limit and what the ceiling leaves', () => {
  const flat = {...MARKET, takerBuys: true, makerSide: SIDE.flat, held: 0n, open: 0n, ceiling: 600_001n};
  const sizes = (pool, state) => { const {next, total} = roomFor(pool, state); return {next, total}; };
  const both = n => ({next: n, total: n});
  assert.deepEqual(sizes(POOL_NOW, flat), both(600_001n));
  assert.deepEqual(sizes(POOL_NOW, {...flat, ceiling: 2_000_000n}), both(1_500_002n));
  assert.deepEqual(sizes(POOL_NOW, {...flat, makerSide: SIDE.short, held: 1_500_002n, ceiling: 2_000_000n}), both(0n));
  assert.deepEqual(sizes(POOL_NOW, {...flat, open: 600_001n}), both(0n));
  assert.deepEqual(sizes({...POOL_NOW, maxOi: 10n}, {...flat, takerBuys: false, makerSide: SIDE.long, held: 4n, ceiling: 100n}), both(6n));
});

test('the opening room says the price, and ends where the taker\'s price limit does', () => {
  const flat = {...MARKET, takerBuys: true, makerSide: SIDE.flat, held: 0n, open: 0n, ceiling: 2_000_000n};
  const {fills: [whole]} = roomFor(POOL_NOW, flat);
  assert.deepEqual(whole, quote(POOL_NOW, {takerBuys: 1n, oldPrice: 0n, makerSide: SIDE.flat, makerContracts: 0n, qty: 1_500_002n, ...MARKET}));
  // 25 bps from the mark: more than half of the room, and one contract more would cost more
  const limit = MARKET.mark + MARKET.mark * 25n / 10_000n;
  const {fills: [fill], next} = roomFor(POOL_NOW, {...flat, limit});
  assert.ok(next > 750_001n && next < 1_500_002n && fill.price <= limit);
  assert.ok(quote(POOL_NOW, {takerBuys: 1n, oldPrice: 0n, makerSide: SIDE.flat, makerContracts: 0n, qty: next + 1n, ...MARKET}).price > limit);
  assert.deepEqual(roomFor(POOL_NOW, {...flat, limit: MARKET.mark}), {fills: [], next: 0n, total: 0n});
  // against the pool's own position: what it holds at the half-spread, then an opening
  const {fills} = roomFor(POOL_NOW, {...flat, makerSide: SIDE.long, held: 200_000n, open: 200_000n});
  assert.deepEqual(fills.map(({qty}) => qty), [200_000n, 1_500_002n]);
  assert.equal(fills[0].price, MARKET.mark + MARKET.mark * 20n / 10_000n);
});

test('against the pool\'s own position one fill takes what it holds, and a second may add', () => {
  for (const [takerBuys, makerSide] of [[false, SIDE.short], [true, SIDE.long]]) {
    const at = held => {
      const {next, total} = roomFor(POOL_NOW, {...MARKET, takerBuys, makerSide, held, open: held, ceiling: 600_001n});
      return {next, total};
    };
    assert.deepEqual(at(600_001n), {next: 600_001n, total: 600_001n});
    assert.deepEqual(at(200_000n), {next: 200_000n, total: 600_001n});
  }
});

test('there is room only in an active market with a young price, as Core tells the matcher', () => {
  const none = {fills: [], next: 0n, total: 0n};
  const flat = {...MARKET, takerBuys: false, makerSide: SIDE.flat, held: 0n, open: 0n, ceiling: 300_000n};
  const against = {...flat, makerSide: SIDE.short, held: 200_000n, open: 200_000n};
  for (const state of [flat, against]) {
    assert.equal(roomFor(POOL_NOW, {...state, age: 50n}).total, 300_000n);
    assert.deepEqual(roomFor(POOL_NOW, {...state, age: 51n}), none);
    assert.deepEqual(roomFor(POOL_NOW, {...state, state: 'windDown'}), none);
    assert.deepEqual(roomFor(POOL_NOW, {...state, mark: 0n}), none);
  }
  const old = {takerBuys: 0n, oldPrice: 1n, makerSide: SIDE.flat, makerContracts: 0n, qty: 1n, ...MARKET};
  assert.equal(quote(POOL_NOW, old).error, ERROR.oracleStale);
});

test('an account that is no pool record is none', () => {
  const data = Buffer.alloc(640);
  data.write('PUPOOL03', 0, 'latin1');
  assert.equal(readPool({owner: WRAPPER, data}, WRAPPER).number, 0n);
  assert.equal(readPool({owner: CORE_PROGRAM, data}, WRAPPER), null);
  assert.equal(readPool({owner: WRAPPER, data: data.subarray(1)}, WRAPPER), null);
  assert.equal(readPool(null, WRAPPER), null);
});

test('the harness holds the identities that the generator writes', () => {
  assert.equal(readFileSync(new URL('../harness/fixtures/graduation_ids.rs', import.meta.url), 'utf8'), harnessIds());
});

test('a purchase goes in one transaction with the start when one wallet pays both', () => {
  const by = (name, wallet) => ({name, keys: [{pubkey: wallet}]});
  const names = list => list.map(transaction => transaction.map(instruction => instruction.name));
  const start = {publish: by('publish', 'P'), graduate: by('graduate', 'B'), finalize: by('finalize', 'B')};
  assert.deepEqual(names(startAfterPurchase(by('purchase', 'B'), start)), [['publish', 'purchase', 'graduate', 'finalize']]);
  assert.deepEqual(names(startAfterPurchase(by('purchase', 'A'), start)), [['purchase'], ['publish', 'graduate', 'finalize']]);
  assert.deepEqual(names(startAfterPurchase(by('purchase', 'B'), {...start, publish: null})), [['purchase', 'graduate', 'finalize']]);
});
