// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {BOUNDARY} from '../model/redeem.mjs';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {SYSTEM_PROGRAM as ZERO_KEY} from './addresses.mjs';
import {REDEEM_FLAGS, afterClaim, asFound, freeQuote, poolReserve, givenUp, lastShares, lookMoves, markAfterStep, markSteps, positionValue, redemptionLimits, redemptionOutcome, resolvedRedemption, settledFees} from './pool-values.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';

test('a sum above 64 bits is not told as part of the buffer', () => {
  const values = {total: 1n, equity: (1n << 64n) - 2n, profit: 2n, buffer: 0n};
  assert.deepEqual(givenUp(values, 1n), {unpaidProfit: 1n, buffer: 0n});
});

test('a holding too small for the suggested rest is said to be so', () => {
  const values = {total: 100n, profit: 0n, buffer: 1_000n};
  assert.deepEqual(lastShares(values, 100n, 100n), {buffer: 1_000n, keep: 100n, capped: true});
  assert.equal(lastShares({...values, buffer: 3n}, 100n, 100n).capped, false);
  assert.equal(lastShares(values, 99n, 100n), null);
});

test('the claim of the pool leaves no realized pool behind', () => {
  const pool = {market: 'M', marketId: 1n};
  const market = {state: 'resolved', dex: 'D', marketId: 1n, totalPosPnl: 5n, realizedPool: 9n, resolvedNum: 1n, resolvedDen: 1n, buffer: 0n, insurance: 0n,
    rewardAccrued: 0n, insuranceAuth: ZERO_KEY, bufferAuth: ZERO_KEY, rewardRecipient: ZERO_KEY};
  const after = afterClaim({pool, dex: 'D', market, portfolio: {legs: [{market: 'M', posPnl: 5n}]}});
  assert.equal(after.claimed, 5n);
  assert.deepEqual([after.market.realizedPool, after.market.totalPosPnl, after.market.rewardAccrued], [0n, 0n, 4n]);
});

test('half a step in the slot after the last one doubles the cranks the mark needs', () => {
  const market = {markPrice: 50_000_000n, maxMoveBps: 75n, oiLong: 1n, oiShort: 1n, rawBasisLong: 1n, rawBasisShort: 1n, activeLegs: 2n};
  assert.deepEqual(markSteps(market, 51_000_000n), {least: 3, most: 6});
  assert.deepEqual(markSteps(market, 50_000_000n), {least: 0, most: 0});
});

test('a market with another DEX or id at the address is gone for the pool', () => {
  const inputs = {pool: {marketId: 1n}, dex: 'D'};
  const market = {state: 'active', dex: 'D', marketId: 1n};
  assert.equal(asFound(inputs, market), market);
  for (const other of [{dex: 'E'}, {marketId: 2n}]) assert.equal(asFound(inputs, {...market, ...other}).state, 'gone');
  assert.throws(() => asFound({pool: inputs.pool}, market), /need `dex`/);
});

test('a resolved redemption without a clock is a programming error', () => {
  assert.throws(() => resolvedRedemption({}, undefined, 1n), /needs `clock`/);
});

test('a replacement market pays the pool no fees', () => {
  const pool = {market: 'M', marketId: 1n, feeCarry: 3n};
  const market = {state: 'resolved', dex: 'D', marketId: 1n, rewardAccrued: 100n, buffer: 50n};
  assert.equal(settledFees(pool, market, 'D').toCapital, 130n);
  for (const other of [{dex: 'E'}, {marketId: 2n}]) {
    assert.deepEqual(settledFees(pool, {...market, ...other}, 'D'), {toCapital: 0n, treasury: 0n, buffer: 0n, carry: 3n});
  }
  assert.throws(() => settledFees(pool, market), /need `dex`/);
});

test('only an active market has mark steps left', () => {
  const market = {markPrice: 50_000_000n, maxMoveBps: 75n, oiLong: 0n, oiShort: 0n, rawBasisLong: 0n, rawBasisShort: 0n, activeLegs: 0n};
  assert.deepEqual(markSteps({...market, state: 'active'}, 51_000_000n), {least: 1, most: 1});
  for (const state of ['windDown', 'resolved', 'tombstoned', 'gone', 'malformed']) assert.equal(markSteps({...market, state}, 51_000_000n), null);
});

// Ten contracts short from 50 with 100 USDC locked for them, and the mark at 70: 200 USDC are lost.
const K = price => price * 10_000n;
const short = (state, capital, more = {}) => ({
  pool: {market: 'M', marketId: 1n, feeCarry: 0n}, dex: 'D', shareSupply: 100n,
  market: {state, dex: 'D', marketId: 1n, markPrice: 70_000_000n, kLong: K(70_000_000n), kShort: -K(70_000_000n) + K(100_000_000n),
    lastOracleSlot: 1_000n, maxStaleness: 9_000n, oiLong: 10_000_000n, oiShort: 10_000_000n, rawBasisLong: 10_000_000n,
    rawBasisShort: 10_000_000n, activeLegs: 2n, rewardAccrued: 0n, buffer: 0n, ...more},
  portfolio: {dex: 'D', capital, legs: [{market: 'M', marketId: 1n, side: 2, rawBasis: 10_000_000n, entryK: K(50_000_000n), posPnl: 0n, lockedMm: 100_000_000n}]},
});
const clock = {slot: 1_001n, now: 0n};
const nextSteps = (inputs, at = clock) => [resolvedRedemption(inputs, at, 1n).waits];

test('a pool that Core cannot refresh takes Core\'s liquidate next', () => {
  for (const state of ['active', 'windDown']) {
    for (const waits of nextSteps(short(state, 99_999_999n))) {
      assert.equal(waits.send, 'liquidate', state);
      assert.match(waits.needs.what, /opcode 12/);
      assert.equal(waits.needs.from, 'anyone');
    }
  }
});

test('a pool whose money covers the loss takes no liquidate', () => {
  for (const waits of nextSteps(short('windDown', 100_000_000n))) assert.equal(waits.send, 'clearPosition');
  for (const waits of nextSteps(short('active', 100_000_000n))) assert.notEqual(waits.send, 'liquidate');
});

test('Core closes nothing in an active market without a young price', () => {
  for (const waits of nextSteps(short('active', 0n), {slot: 10_001n, now: 0n})) assert.equal(waits.send, 'startWindDown');
  for (const waits of nextSteps(short('windDown', 0n), {slot: 10_001n, now: 0n})) assert.equal(waits.send, 'liquidate');
});

test('a pool that its unsettled reward makes solvent takes the fee settlement next', () => {
  for (const state of ['active', 'windDown']) {
    for (const waits of nextSteps(short(state, 99_999_999n, {rewardAccrued: 100n}))) assert.equal(waits.send, 'settleFees', state);
    // Eighty atoms are credited: one atom more is missing than they cover.
    for (const waits of nextSteps(short(state, 99_999_919n, {rewardAccrued: 100n}))) assert.equal(waits.send, 'liquidate', state);
    for (const waits of nextSteps(short(state, 99_999_920n, {rewardAccrued: 100n}))) assert.equal(waits.send, 'settleFees', state);
  }
  for (const waits of nextSteps(short('active', 99_999_999n, {rewardAccrued: 100n}), {slot: 10_001n, now: 0n})) {
    assert.equal(waits.send, 'startWindDown');
  }
});

test('no liquidation is named where Core would not find the position or a price', () => {
  const broke = short('active', 0n);
  const [leg] = broke.portfolio.legs;
  const others = [
    {...broke, portfolio: {...broke.portfolio, dex: 'E'}},
    {...broke, portfolio: {...broke.portfolio, legs: [{...leg, marketId: 2n}]}},
    short('active', 0n, {markPrice: 0n}),
  ];
  for (const inputs of others) for (const waits of nextSteps(inputs)) assert.notEqual(waits.send, 'liquidate');
  for (const waits of nextSteps(short('windDown', 0n, {markPrice: 0n}))) assert.equal(waits.send, 'liquidate');
});

// The arithmetic of a redemption against the reference model and its vectors, at the reserve of the policy.
test('a redemption is what the reference model says', () => {
  const [{reserveBps, cases}] = JSON.parse(readFileSync(new URL('../model/redeem-vectors.json', import.meta.url), 'utf8'));
  assert.equal(BigInt(reserveBps), BigInt(Object.fromEntries(policyConstants()).LP_RESERVE_POSITION_BPS));
  for (const found of cases) {
    const [capital, supply, contracts, mark, shares, minOut] = ['capital', 'supply', 'contracts', 'mark', 'shares', 'minOut'].map(name => BigInt(found[name]));
    const own = {side: found.long ? 1 : 2, rawBasis: contracts};
    const [side, ceiling] = [BigInt(found.side), BigInt(found.ceiling)];
    const market = {state: 'active', rawBasisLong: contracts, oiLong: contracts, rawBasisShort: contracts, oiShort: contracts, maxOi: ceiling, markPrice: mark};
    const value = positionValue(market, contracts ? own : undefined);
    const reserve = poolReserve({...market, oiLong: side, oiShort: side}, value);
    const available = freeQuote({capital, equity: capital, margin: 0n, reserve});
    assert.equal(available, BigInt(found.expected.free), found.name);
    const moves = lookMoves(market, contracts ? own : undefined, {kind: 0, lookPrice: BigInt(found.look)});
    const outcome = redemptionOutcome({total: supply, equity: capital, profit: 0n, buffer: 0n, available, moves}, {shares, minOut, flags: found.flags, maxForfeit: 0n, byOwner: found.byOwner});
    for (const name of ['burned', 'kept', 'gross', 'fee', 'pay']) assert.equal(outcome[name], BigInt(found.expected[name]), `${found.name}: ${name}`);
    assert.equal(outcome.returned, found.expected.returned !== null, found.name);
    assert.equal(outcome.returnReason !== undefined || (outcome.far && !found.byOwner), found.expected.returned !== null || found.expected.waits, found.name);
    assert.equal(outcome.waits, found.expected.waits, found.name);
  }
});

// The figures are worked out by hand: V is the payment for all asked shares plus the unpaid gain that they give up.
test('the slippage limits of a redemption come from all asked shares, whatever is free', () => {
  const pool = {total: 1_000_000n, equity: 1_000_050n, profit: 20_000n, buffer: 0n};
  for (const available of [0n, 50n, 500_000n, 2_000_000n]) {
    for (const flags of [0, 1, 2, 3]) {
      // V = 1,000,050 + 20,000: the last shares pay no fee.
      assert.deepEqual(redemptionLimits({...pool, available}, {shares: 1_000_000n, flags}, 300n),
        {minOut: 989_449n, maxForfeit: 30_601n, neededBps: null}, `${available} free, flags ${flags}`);
      // Half: V = (500,025 - 1,001) + 10,000 = 509,024.
      assert.deepEqual(redemptionLimits({...pool, available}, {shares: 500_000n, flags}, 300n),
        {minOut: 493_754n, maxForfeit: 15_270n, neededBps: null}, `half, ${available} free, flags ${flags}`);
    }
  }
  // 40,000 of 1,040,100 are 3.85 percent.
  const gaining = {...pool, equity: 1_000_100n, profit: 40_000n, available: 100n};
  assert.equal(redemptionLimits(gaining, {shares: 1_000_000n, flags: 2}, 300n).neededBps, 385n);
  assert.equal(redemptionLimits(gaining, {shares: 1_000_000n, flags: 2}, 385n).neededBps, null);
  assert.equal(redemptionLimits(gaining, {shares: 1_000_000n, flags: 2}, 10_000n).minOut, 0n);
});

test('a position that auto-deleveraging scaled counts with the contracts it is worth', () => {
  const market = {state: 'active', rawBasisShort: 4n, oiShort: 3n, markPrice: 1_000_000n};
  assert.equal(positionValue(market, {side: 2, rawBasis: 4n}), 3n);
  assert.equal(positionValue(market, {side: 2, rawBasis: 1n}), 1n);
  assert.equal(positionValue({...market, state: 'gone'}, {side: 2, rawBasis: 4n}), 0n);
  assert.equal(REDEEM_FLAGS.takeFree, 2);
});

test('one crank moves the mark to the price by at most the market\'s step, and by half of it in the slot right after a move', () => {
  const market = {state: 'active', markPrice: 100_000_000n, maxMoveBps: 75n, lastOracleSlot: 10n, activeLegs: 1n, oiLong: 1n, oiShort: 1n, rawBasisLong: 1n, rawBasisShort: 1n};
  assert.equal(markAfterStep(market, 110_000_000n, 12n), 100_750_000n);
  assert.equal(markAfterStep(market, 90_000_000n, 12n), 99_250_000n);
  assert.equal(markAfterStep(market, 100_100_000n, 12n), 100_100_000n);
  assert.equal(markAfterStep(market, 110_000_000n, 11n), 100_370_000n);
  assert.equal(markAfterStep(market, 110_000_000n, 10n), 100_000_000n);
  assert.equal(markAfterStep({...market, activeLegs: 0n, oiLong: 0n, oiShort: 0n, rawBasisLong: 0n, rawBasisShort: 0n}, 110_000_000n, 12n), 110_000_000n);
  assert.equal(markAfterStep({...market, state: 'windDown'}, 110_000_000n, 12n), 100_000_000n);
});

test('a reserve that does not fit a 64-bit word is shown as the largest one', () => {
  for (const {contracts, side, ceiling, mark, active = true, expected} of BOUNDARY) {
    const market = {state: active ? 'active' : 'windDown', rawBasisLong: contracts, oiLong: side, oiShort: 0n, maxOi: ceiling, markPrice: mark};
    const value = (contracts * mark + 999_999n) / 1_000_000n;
    assert.equal(poolReserve(market, value), expected, `${side} ${ceiling} ${mark}`);
  }
});
