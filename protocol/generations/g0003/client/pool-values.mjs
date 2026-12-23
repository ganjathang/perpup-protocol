// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The values of a pool (section 11) and whether its locked shares can be settled (section 11.5).
// They are those after the fee settlement every LP instruction begins with (section 11.6).
import {LP_SETTLE_MAX_AGE_SLOTS} from './limits.mjs';
import {isOpen} from './core-accounts.mjs';

const BPS = 10_000n;
/** Policy of release R1, `Policy.lean`. */
const FEE_SHARE_BPS = 8_000n;
const RESERVE_MULTIPLE = 5n;
const smaller = (a, b) => (a < b ? a : b);

/** What a settlement of the market's reward adds to the capital of the pool. */
export function settledFees(pool, market) {
  if (market.state === 'gone') return {toCapital: 0n, treasury: 0n};
  const isSwept = market.state === 'resolved' && market.openProfit === 0n && market.buffer === 0n;
  const left = pool.bufferSeed - smaller(pool.bufferSeed, market.badDebtPaid);
  // More than the whole reward cannot have come back: then all of it is fee income.
  const returned = isSwept && pool.bufferRecorded === 0 && left <= market.reward ? left : 0n;
  const income = market.reward - returned;
  const share = (income * FEE_SHARE_BPS + pool.feeCarry) / BPS;
  return {toCapital: share + returned, treasury: income - share};
}

/**
 * Ordinary and locked shares, free capital, equity, pending profit and the quote available for
 * payments. Null when the market has ended and the pool still has profit to claim there: the claim
 * is Core's and comes first, so its result is not computed here.
 */
export function poolValues({pool, shareSupply, market, portfolio}) {
  if (market.state === 'malformed') return null;
  const own = portfolio.legs.filter(leg => leg.market === pool.market);
  if (market.state === 'resolved' && own.some(leg => leg.profit > 0n)) return null;
  const capital = portfolio.capital + settledFees(pool, market).toCapital;
  const equity = capital + portfolio.lockedMargin;
  const reserve = RESERVE_MULTIPLE * portfolio.initialMargin;
  return {
    ordinary: shareSupply, locked: pool.lockedShares, total: shareSupply + pool.lockedShares, capital, equity, initialMargin: portfolio.initialMargin,
    pendingProfit: portfolio.legs.reduce((sum, leg) => sum + leg.profit, 0n), isPositioned: portfolio.legs.some(isOpen),
    available: portfolio.initialMargin > equity / RESERVE_MULTIPLE ? 0n : smaller(capital, equity - reserve),
  };
}

/** The payment of the locked shares, or the code that refuses it for a reason of the pool's values. */
export function cohortPayment({locked, total, equity, pendingProfit, available}) {
  if (locked === 0n) return {code: 1441, payment: null};
  const payment = locked * equity / total;
  if (locked * pendingProfit / total > 0n) return {code: 1442, payment};
  return {code: payment > available ? 1443 : null, payment};
}

/** Why `SettleLocked` refuses in this state of the market at `slot`, or null. A refresh ends it where `needsRefresh` is set. */
export function settlementClosed(market, slot) {
  if (market.state === 'windDown') return {code: 1413, needsRefresh: false};
  if (market.state !== 'active') return null;
  const age = slot > market.lastOracleSlot ? slot - market.lastOracleSlot : 0n;
  if (age > market.maxStaleness) return {code: 1413, needsRefresh: true};
  return age > LP_SETTLE_MAX_AGE_SLOTS ? {code: 1471, needsRefresh: true} : null;
}
