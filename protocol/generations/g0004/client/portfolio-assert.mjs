// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// AssertPortfolio (`assertPortfolio` in instructions/lp.mjs): what a trader signs about the own portfolio in one market. A
// transaction fails as a whole if a selected condition does not hold at its place.
//
// Core fills an order of the pool's matcher up to its quantity, so a trade is bound by two assertions: `AROUND_TRADE.before`
// right before it and `AROUND_TRADE.after` right behind it, the second with the holding that a full fill leaves. Raw units and
// contracts are compared on both sides, so another fill passes only where Core's rounding hides it: a few millionths of a
// contract at most, and none when the position is closed. One assertion alone does not bind the filled quantity.
import {SIDE} from './core-accounts.mjs';

/** The bits of `mask`. */
export const CONDITION = {
  side: 0x01, // side and raw quantity are these
  nothingToClose: 0x02, // the position is worth no contract
  profitAtMost: 0x04, // the market owes the position no more than this
  freeAtLeast: 0x08, // free capital is at least this
  profit: 0x10, // the market owes exactly this
  free: 0x20, // free capital is exactly this
  backing: 0x40, // free and locked capital together are exactly this
  effective: 0x80, // the position is worth exactly these contracts
};

const {side, freeAtLeast, profit, free, backing, effective} = CONDITION;
export const AROUND_TRADE = {before: side | effective, after: side | effective | freeAtLeast};
/** Around the clearing of a position and a claim on a resolved market, before and behind it. */
export const AROUND_EXIT = side | profit | free | backing | effective;

/** The contracts that `raw` units of a side are worth, rounded down as Core does. */
export function contractsOf(market, of, raw) {
  const [units, contracts] = of === SIDE.long ? [market.rawBasisLong, market.oiLong] : [market.rawBasisShort, market.oiShort];
  return units <= contracts ? raw : raw * contracts / units;
}

/**
 * The values that the program compares, by the names that `assertPortfolio` takes, from a read portfolio and the read market at
 * the address `key`. Null when the program refuses the two: no such portfolio or market, or a position of another market of
 * this address.
 */
export function holding(portfolio, market, key) {
  if (!portfolio || !market?.marketId || market.state === 'tombstoned' || portfolio.dex !== market.dex) return null;
  const legs = portfolio.legs.filter(leg => leg.market === key || leg.marketId === market.marketId);
  if (legs.length > 1 || legs.some(leg => leg.market !== key || leg.marketId !== market.marketId)) return null;
  const leg = legs[0] ?? {side: SIDE.none, rawBasis: 0n, posPnl: 0n};
  return {marketId: market.marketId, side: leg.side, quantity: leg.rawBasis, pendingProfit: leg.posPnl,
    freeCapital: portfolio.capital, backing: portfolio.capital + portfolio.totalLockedMm,
    effective: contractsOf(market, leg.side, leg.rawBasis)};
}

/** What the program's codes say. The first selected condition that fails decides, in the order of the bits. */
export const ERRORS = {
  1403: 'The instruction data is malformed',
  1411: 'The number of accounts is wrong, or one is repeated',
  1460: 'The position has another side or size than the one you signed',
  1461: 'The position is still worth something and can be closed',
  1462: 'The market owes you more unpaid gain than you accepted',
  1463: 'You would keep less free capital than the minimum you signed',
  1465: 'This is not the market you signed for',
  1466: 'The unpaid gain is not the one you signed',
  1467: 'The free capital is not the one you signed',
  1468: 'Free and locked capital together are not what you signed',
  1469: 'The position is worth another number of contracts than you signed',
  1472: 'This is not a portfolio of this exchange, or its position in the market does not fit',
};
