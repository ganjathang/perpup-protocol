// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// AssertPortfolio (`assertPortfolio` in instructions/lp.mjs): what a trader signs about the own portfolio in one market. A
// transaction fails as a whole if a selected condition does not hold at its place.
//
// Core fills an order of the pool's matcher up to its quantity, so a trade is bound by two assertions: `AROUND_TRADE.before`
// right before it and `AROUND_TRADE.after` right behind it, the second with the holding that a full fill leaves. Raw units and
// contracts are compared on both sides, so another fill passes only where Core's rounding hides it: at most two millionths
// of a contract, and none when the position is closed. One assertion alone does not bind the filled quantity.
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
 * the address `key`; `dex` is the DEX of the release. Null when the program refuses the two: no such portfolio or market,
 * another DEX, or a position of another market of this address.
 */
export function holding(portfolio, market, key, dex) {
  if (!dex) throw new TypeError('a holding needs `dex`, the DEX of the release');
  if (!portfolio || !market?.marketId || market.state === 'tombstoned') return null;
  if (portfolio.dex !== dex || market.dex !== dex) return null;
  const legs = portfolio.legs.filter(leg => leg.market === key || leg.marketId === market.marketId);
  if (legs.length > 1 || legs.some(leg => leg.market !== key || leg.marketId !== market.marketId)) return null;
  const leg = legs[0] ?? {side: SIDE.none, rawBasis: 0n, posPnl: 0n};
  return {marketId: market.marketId, side: leg.side, quantity: leg.rawBasis, pendingProfit: leg.posPnl,
    freeCapital: portfolio.capital, backing: portfolio.capital + portfolio.totalLockedMm,
    effective: contractsOf(market, leg.side, leg.rawBasis)};
}

/** Core's bound on the raw units of a side (`MAX_RAW`). */
const MAX_UNITS = 10_000_000_000_000_000n;
const least = (a, b) => (a < b ? a : b);

/**
 * One side of the market in a fill, as `move` of Core's `Impl/TradeSides.lean`: one trader takes `removes` contracts off the
 * `had` units worth `held`, the other adds `adds`. Added units are rounded down and removed ones up.
 */
function moved({units, contracts}, had, held, removes, adds) {
  const even = units === contracts;
  if (contracts === 0n && !even && (adds !== 0n || removes !== held)) return null;
  const added = adds === 0n || even ? adds : adds * units / contracts;
  const taken = removes === held ? had : (removes * units + contracts - 1n) / contracts;
  const after = {units: units - taken + added, contracts: contracts - removes + adds};
  return after.units > MAX_UNITS ? null : {after, taken, added};
}

/**
 * One fill: what both sides hold behind it and the market as it leaves it, by the rules of `afterFill`. Null when Core
 * cannot count it.
 */
function filled(market, taker, maker, {buys, quantity}) {
  if (quantity <= 0n || taker.marketId !== market.marketId || maker.marketId !== market.marketId) return null;
  const [buyer, seller] = buys ? [taker, maker] : [maker, taker];
  const had = (who, of) => (who.side === of ? who.quantity : 0n);
  const [buyerShort, sellerLong] = [had(buyer, SIDE.short), had(seller, SIDE.long)];
  const [heldShort, heldLong] = [contractsOf(market, SIDE.short, buyerShort), contractsOf(market, SIDE.long, sellerLong)];
  const [covers, sells] = [least(quantity, heldShort), least(quantity, heldLong)];
  const long = moved({units: market.rawBasisLong, contracts: market.oiLong}, sellerLong, heldLong, sells, quantity - covers);
  const short = moved({units: market.rawBasisShort, contracts: market.oiShort}, buyerShort, heldShort, covers, quantity - sells);
  if (!long || !short) return null;
  const bought = {long: had(buyer, SIDE.long) + long.added, short: buyerShort - short.taken};
  const sold = {long: sellerLong - long.taken, short: had(seller, SIDE.short) + short.added};
  const then = {marketId: market.marketId, rawBasisLong: long.after.units, oiLong: long.after.contracts,
    rawBasisShort: short.after.units, oiShort: short.after.contracts};
  const behind = units => {
    const side = units.long ? SIDE.long : units.short ? SIDE.short : SIDE.none;
    const raw = units.long || units.short;
    return {marketId: market.marketId, side, quantity: raw, effective: contractsOf(then, side, raw), pendingProfit: 0n, backing: 0n};
  };
  return {taker: behind(buys ? bought : sold), maker: behind(buys ? sold : bought), market: then};
}

/**
 * What the taker holds once all `quantity` contracts of a trade with the `maker` are filled: `marketId`, `side`, `quantity` and
 * `effective` for the assertion behind the trade. `taker` and `maker` are what `holding` gives of the two portfolios before it,
 * with the same `market`; a refresh changes none of these values. The caller adds `freeCapital`, the least that may be left. The
 * two values that `AROUND_TRADE.after` does not select are zero. With `onlyReduces`, `quantity` has to be within the position.
 * Null when Core cannot count the fill. That Core and the maker accept it otherwise, or fill all of it, is not said: a pool fills
 * no more than its own position when a trade reduces that.
 */
export const afterFill = (market, taker, maker, order) => filled(market, taker, maker, order)?.taker ?? null;

/** The same behind several fills in a row, each counted from the state that the one before leaves. */
export function afterFills(market, taker, maker, {buys}, quantities) {
  let state = {market, taker, maker};
  for (const quantity of quantities) {
    state = filled(state.market, state.taker, state.maker, {buys, quantity});
    if (!state) return null;
  }
  return state.taker;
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
