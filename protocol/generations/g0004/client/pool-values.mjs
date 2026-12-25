// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What an instruction on a pool will give, from the accounts a page reads before its owner signs. The
// arithmetic is the Wrapper's, on BigInt.
//
// The Wrapper values a pool after Core's refresh of the pool portfolio. The portfolio given here has to
// be a refreshed one at the mark, as a simulation of that refresh returns it; a fee settlement in front
// of every instruction is computed here.
import {policyConstants} from '../sources/policy/commitment.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
const U64 = (1n << 64n) - 1n;
const smaller = (a, b) => (a < b ? a : b);

export const REDEEM_FLAGS = {acceptZero: 1, noLock: 4};
/** Below this age of the market's last update a locked cohort can be settled. */
export const SETTLE_MAX_AGE_SLOTS = POLICY.LP_SETTLE_MAX_AGE_SLOTS;

/** What the fee settlement moves: the pool's part of the reward with its carry, the treasury's part, and
    the market's buffer once the market is resolved. */
export function settledFees(pool, market) {
  if (market.state === 'gone') return {toCapital: 0n, treasury: 0n, buffer: 0n, carry: pool.feeCarry};
  const share = market.rewardAccrued * POLICY.LP_FEE_SHARE_BPS + pool.feeCarry;
  const toPool = share / POLICY.BPS;
  const buffer = market.state === 'resolved' ? market.buffer : 0n;
  return {toCapital: toPool + buffer, treasury: market.rewardAccrued - toPool, buffer, carry: share % POLICY.BPS};
}

/**
 * Shares, money and pending gain of a pool. `market` is `readMarket`'s answer, `portfolio`
 * `readPortfolio`'s. Null when the market is malformed, or resolved while the pool still has a position:
 * Core's claim comes first and its result is not computed here.
 */
export function poolValues({pool, shareSupply, market, portfolio}) {
  if (market.state === 'malformed') return null;
  const own = portfolio.legs.find(leg => leg.market === pool.market);
  if (market.state === 'resolved' && own) return null;
  const capital = portfolio.capital + settledFees(pool, market).toCapital;
  const equity = capital + portfolio.totalLockedMm;
  const margin = portfolio.totalIm;
  return {
    ordinary: shareSupply, locked: pool.lockedShares, total: shareSupply + pool.lockedShares, capital, equity, margin,
    profit: own && market.state !== 'gone' ? own.posPnl : 0n,
    buffer: market.state === 'active' ? market.buffer : 0n,
    positioned: Boolean(own && own.side !== 0),
    available: margin > equity / POLICY.LP_RESERVE_MULT ? 0n : smaller(capital, equity - POLICY.LP_RESERVE_MULT * margin),
  };
}

/** The price of a deposit: all that a share is worth, the unpaid gain and the buffer included. */
export const depositBase = ({equity, profit, buffer}) => equity + profit + buffer;

/** Shares minted and what they cost; zero shares when the whole amount goes back. */
export function depositOutcome(values, {amount, minOut}) {
  const nothing = {minted: 0n, cost: 0n, returned: amount};
  const base = depositBase(values);
  const {total, profit} = values;
  if (base > U64 || total === 0n || base === 0n) return nothing;
  if (profit > base / (POLICY.BPS / POLICY.LP_DEPOSIT_PENDING_BPS)) return nothing;
  const minted = amount * total / base;
  if (minted === 0n || minted < minOut || minted > U64 - total) return nothing;
  const cost = (minted * base + total - 1n) / total;
  return {minted, cost, returned: amount - cost};
}

/**
 * Shares paid out and locked, the payment, and the part of the unpaid gain given up. `returned` says that
 * all shares come back unchanged; the other numbers then say what was refused.
 */
export function redemptionOutcome(values, {shares, minOut, flags, maxForfeit}) {
  const {ordinary, total, equity, profit, available} = values;
  const cover = equity === 0n || ordinary * equity <= available * total;
  const paid = cover ? shares : smaller(shares, shares * available * total / (ordinary * equity));
  const pay = paid * equity / total;
  const forfeit = paid * smaller(equity + profit, U64) / total - pay;
  const lock = shares - paid;
  const returned = pay < minOut || (pay === 0n && (flags & REDEEM_FLAGS.acceptZero) === 0) || forfeit > maxForfeit
    || (lock !== 0n && (flags & REDEEM_FLAGS.noLock) !== 0);
  return {paid, pay, forfeit, lock, returned};
}

/** The payment of a redemption in a resolved or closed market: the holder's part of all that is there. */
export const resolvedPayment = ({equity, total}, shares) => shares * equity / total;

/** The payment of the locked cohort, or the code that refuses it for a reason of the pool's values. */
export function cohortPayment({locked, total, equity, profit, available}) {
  if (locked === 0n) return {code: 1441, payment: null};
  const payment = locked * equity / total;
  if (locked * profit / total > 0n) return {code: 1442, payment};
  return {code: payment > available ? 1443 : null, payment};
}

/** A holder's part of a settled cohort. */
export const lotPayment = ({start, lock}, {shares, payment}) => payment * (start + lock) / shares - payment * start / shares;

/** Why `SettleLocked` refuses in this state of the market at `slot`, or null. */
export function settlementRefusal(market, slot) {
  if (market.state === 'windDown') return 1413;
  if (market.state !== 'active') return null;
  const age = slot > market.lastOracleSlot ? slot - market.lastOracleSlot : 0n;
  if (age > market.maxStaleness) return 1413;
  return age > SETTLE_MAX_AGE_SLOTS ? 1471 : null;
}
