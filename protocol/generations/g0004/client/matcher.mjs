// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool's matcher (`../sources/matcher`): its instructions, its account and what it quotes. All numbers are BigInt.
// `quote` is written from the rule in the matcher's README, in exact fractions, not from the program's 64-bit steps;
// the harness runs the same cases through both.
import {pack, unpack} from './bytes.mjs';
import {payer} from './instructions/metas.mjs';

export const OP = {init: 0, quote: 2};
export const CONTEXT_SIZE = 232;
export const POS_SCALE = 1_000_000n;
export const BPS = 10_000n;
export const MAX_PRICE = 1_000_000_000_000n;
export const MAX_OI = 10_000_000_000_000n;
export const INVENTORY_DEN = 15n;
/** Working values of the settings, to be calibrated. */
export const WORKING = {halfSpread: 20n, skew: 3n, slope: 800n, maxOiCapacities: 2n};
export const SIDE = {flat: 0n, long: 1n, short: 2n};
/** The errors of the rule, by the numbers of upstream's `PErr`. */
export const ERROR = {invalidParams: 103, oracleStale: 106, oiLimitExceeded: 114, execPriceClamp: 130};

const U64_MAX = (1n << 64n) - 1n;
const min = (a, b) => (a < b ? a : b);
const max = (a, b) => (a > b ? a : b);
const ceil = (a, b) => (a + b - 1n) / b;
/** Whether `v` can be written as a number of the program. */
const unsigned = (v, most = U64_MAX) => typeof v === 'bigint' && v >= 0n && v <= most;

export function capacity(money, depth, mark) {
  if (!(unsigned(money) && unsigned(depth) && unsigned(mark) && mark > 0n)) {
    throw new RangeError('money and depth risk are unsigned, the mark is positive');
  }
  return min(min(money, depth) * POS_SCALE / (INVENTORY_DEN * mark), MAX_OI);
}

/** The settings of a new pool: the working values, `baseCapacity` and `maxOi` from the capacity it starts with. */
export function workingSettings({money, depth, mark}) {
  const {halfSpread, skew, slope, maxOiCapacities} = WORKING;
  const baseCapacity = capacity(money, depth, mark);
  if (baseCapacity === 0n) throw new RangeError('a pool without capacity cannot be set up');
  return {halfSpread, skew, slope, maxOi: min(maxOiCapacities * baseCapacity, MAX_OI), baseCapacity};
}

export const settingsFit = ({halfSpread, skew, slope, maxOi, baseCapacity}) =>
  unsigned(halfSpread, BPS) && unsigned(slope, BPS) && unsigned(skew, slope) && slope >= 1n
  && unsigned(maxOi, MAX_OI) && unsigned(baseCapacity, MAX_OI) && baseCapacity >= 1n;

/**
 * What stays between `ceiling` and one straight piece of the line over its first `y` contracts, as a fraction
 * `[num, den]`. At 0 the line is `gap` under the ceiling and it rises by `slope` per `width` contracts.
 */
function under(gap, slope, width, y) {
  if (width === 0n || gap <= 0n) return [0n, 1n];
  if (width * gap <= slope * y) return [width * gap * gap, 2n * slope];
  return [2n * width * gap * y - slope * y * y, 2n * width];
}

const plus = ([a, b], [c, d]) => [a * d + c * b, b * d];
const minus = (x, [c, d]) => plus(x, [-c, d]);

/** The distance from the mark, in ticks, of a fill from `held` to `held + size` contracts that adds to the pool. */
function lineDistance(mark, cap, {halfSpread, skew, slope, baseCapacity}, ceiling, held, size) {
  const width = max(cap, baseCapacity);
  const below = x => under(ceiling - halfSpread, skew, cap, min(x, cap));
  const above = x => under(ceiling - halfSpread - skew, slope, width, max(x - cap, 0n));
  const [num, den] = plus(minus(below(held + size), below(held)), minus(above(held + size), above(held)));
  return ceil(mark * (ceiling * size * den - num), size * den * BPS);
}

/**
 * `money` is booked capital plus locked margin, `ask` one row of Core's request, `closes` whether Core enforces that
 * the fill only reduces the taker's position. Returns `{price, qty}` or `{error}`.
 *
 * A quote is not a promise: see `poolCanFund`.
 */
export function quote({money, depth, ...settings}, ask, closes) {
  const {takerBuys, oldPrice, makerSide, qty, mark, bandBps, makerContracts: held} = ask;
  if (!(unsigned(money) && unsigned(depth) && settingsFit(settings)
    && unsigned(takerBuys, 1n) && unsigned(oldPrice, 1n) && unsigned(makerSide, SIDE.short) && unsigned(held)
    && unsigned(qty) && qty > 0n && unsigned(mark, MAX_PRICE) && mark > 0n && unsigned(bandBps, BPS))) {
    return {error: ERROR.invalidParams};
  }
  const buys = takerBuys !== 0n;
  const reduces = isReducing(ask);
  if (!reduces && oldPrice !== 0n) return {error: ERROR.oracleStale};
  const cap = capacity(money, depth, mark);
  const limit = closes ? min(2n * cap, settings.maxOi) : min(cap, settings.maxOi);
  const room = reduces ? held : held <= limit ? limit - held : 0n;
  if (room === 0n) return {error: ERROR.oiLimitExceeded};
  const size = min(qty, room);
  // A fill that opens: the pool takes on more, and Core does not hold the taker to reducing.
  const opens = !reduces && !closes;
  // Core's band, and, unless the fill opens, no price outside 1 .. MAX_PRICE; then as whole basis points of the mark.
  const priceRoom = buys ? MAX_PRICE - mark : mark - 1n;
  const band = mark * bandBps / BPS;
  const ticks = opens ? band : min(band, priceRoom);
  const ceiling = ticks * BPS / mark;
  let distance = 0n;
  if (oldPrice === 0n) {
    distance = reduces ? ceil(mark * min(settings.halfSpread, ceiling), BPS)
      : lineDistance(mark, cap, settings, ceiling, held, size);
  }
  // An opening carries the line's full distance, at least the half-spread, or it is not quoted.
  if (opens && (settings.halfSpread > ceiling || distance > priceRoom)) return {error: ERROR.execPriceClamp};
  return {price: buys ? mark + distance : mark - distance, qty: size};
}

/** A fill reduces the pool's position if the taker is on the side that the pool holds. */
const isReducing = ({takerBuys, makerSide, makerContracts}) => makerContracts !== 0n
  && ((makerSide === SIDE.long && takerBuys !== 0n) || (makerSide === SIDE.short && takerBuys === 0n));

const valueOf = (contracts, mark) => ceil(contracts * mark, POS_SCALE);

/**
 * Whether the pool can fund what a quoted fill gives it, as far as its accounts tell, so that a page can say before
 * signing that Core will refuse. `pool` is the pool's portfolio after a refresh, `ask` and `answer` the row and its
 * quote, `market` the market's margin and fee rates and smallest margin, `credit` what unpaid gains of the pool count
 * towards initial margin (0 if not known: the answer can then be no where Core accepts).
 *
 * A fill that reduces the pool needs nothing. A fill that adds is paid for from the pool's money, the spread it
 * receives and less its fee: that has to cover the maintenance margin of the new position, and with `credit` the
 * initial margin.
 *
 * An estimate for a pool refreshed in this market. Left out: the rounding of a side that was cut, additional margin,
 * the pool's other positions, and also the taker's own money, the market's position limits and the age of the price
 * when the trade lands.
 */
export function poolCanFund({capital, totalLockedMm}, ask, answer, {imBps, mmBps, feeBps, minMargin}, credit = 0n) {
  if (isReducing(ask)) return true;
  const {mark, makerContracts} = ask;
  const distance = answer.price > mark ? answer.price - mark : mark - answer.price;
  const fee = ceil(valueOf(answer.qty, mark) * feeBps, BPS);
  const funds = capital + totalLockedMm + ceil(answer.qty * distance, POS_SCALE) - fee;
  const value = valueOf(makerContracts + answer.qty, mark);
  const margin = bps => max(ceil(value * bps, BPS), minMargin);
  return funds >= margin(mmBps) && funds + credit >= margin(imBps);
}

export const money = ({capital, totalLockedMm}) => min(capital + totalLockedMm, U64_MAX);

// ---- bytes ----

export const initData = ({portfolio, marketId, depth, halfSpread, skew, slope, maxOi, baseCapacity}) =>
  pack(['u8', OP.init], ['zero:7', Buffer.alloc(7)], ['key', portfolio], ['u64', marketId], ['u64', depth], ['u64', halfSpread],
    ['u64', skew], ['u64', slope], ['u64', maxOi],
    ['u64', baseCapacity]);

/** `context` signs its own setup; `program` is the matcher. */
export const initMatcher = ({program, context, ...settings}) =>
  ({programId: program, keys: [payer(context)], data: initData(settings)});

const CONTEXT = {marker: ['u32', 0], status: ['u32', 4], seq: ['u64', 8], price: ['u64', 16], qty: ['u64', 24],
  portfolio: ['key', 144], marketId: ['u64', 176], depth: ['u64', 184], halfSpread: ['u64', 192], skew: ['u64', 200],
  slope: ['u64', 208], maxOi: ['u64', 216], baseCapacity: ['u64', 224]};

export const readContext = data =>
  Object.fromEntries(Object.entries(CONTEXT).map(([name, [type, at]]) => [name, unpack(type, data, at)]));

/** What Core sends for one row, `MatcherRequest.bytes`. */
export const requestBytes = ({number, takerBuys, oldPrice, makerSide, marketId, qty, mark, bandBps, makerContracts}) =>
  pack(['u8', OP.quote], ['u8', 1], ['zero:6', Buffer.alloc(6)], ['u64', number], ['u8', Number(takerBuys)], ['u8', Number(oldPrice)],
    ['u8', Number(makerSide)], ['zero:5', Buffer.alloc(5)], ['u64', marketId], ['u64', qty], ['u64', mark], ['u64', bandBps],
    ['u64', makerContracts]);
