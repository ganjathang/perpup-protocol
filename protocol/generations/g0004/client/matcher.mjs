// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool's matcher (`../sources/matcher`): its instructions, its account and what it quotes. All numbers are BigInt.
// `quote` is written from the rule in the matcher's README, in exact fractions, not from the program's 64-bit steps;
// the harness runs the same cases through both.
import {policyConstants} from '../sources/policy/commitment.mjs';
import {pack, unpack} from './bytes.mjs';
import {isEmpty} from './core-accounts.mjs';
import {payer, readonly, writable} from './instructions/metas.mjs';
import {markAfterStep} from './pool-values.mjs';
import {fields} from './records.mjs';

export const OP = {init: 0, quote: 2, checkMark: 3};
export const CONTEXT_SIZE = 232;
export const POS_SCALE = 1_000_000n;
export const BPS = 10_000n;
export const MAX_PRICE = 1_000_000_000_000n;
export const MAX_OI = 10_000_000_000_000n;
export const INVENTORY_DEN = 15n;
/** Working values of the settings, to be calibrated. */
export const WORKING = {halfSpread: 30n, skew: 3n, slope: 800n};
export const SIDE = {flat: 0n, long: 1n, short: 2n};
/** The errors of the rule, by the numbers of upstream's `PErr`. */
export const ERROR = {invalidParams: 103, oracleStale: 106, oiLimitExceeded: 114, execPriceClamp: 130,
  lookNeeded: 1702};
/** How long a recorded look holds a fill that reduces back, in slots. */
export const LOOK_WAIT_SLOTS = 150n;

const U64_MAX = (1n << 64n) - 1n;
const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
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

/** The settings of a new pool: the working values, `maxOi` the market's ceiling and `baseCapacity` from its money. */
export function workingSettings({money, depth, mark, maxOi}) {
  const {halfSpread, skew, slope} = WORKING;
  const baseCapacity = capacity(money, depth, mark);
  if (baseCapacity === 0n) throw new RangeError('a pool without capacity cannot be set up');
  return {halfSpread, skew, slope, maxOi, baseCapacity};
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

/** How far fills that add may take the pool, and up to where the price line rises gently: the capacity, at most that. */
export const reach = (cap, maxOi) => ({limit: maxOi, knee: min(cap, maxOi)});

const plus = ([a, b], [c, d]) => [a * d + c * b, b * d];
const minus = (x, [c, d]) => plus(x, [-c, d]);

/** The distance from the mark, in ticks, of a fill from `held` to `held + size` contracts that adds to the pool. */
export function lineDistance(mark, knee, {halfSpread, skew, slope, baseCapacity}, ceiling, held, size) {
  const width = max(knee, baseCapacity);
  const below = x => under(ceiling - halfSpread, skew, knee, min(x, knee));
  const above = x => under(ceiling - halfSpread - skew, slope, width, max(x - knee, 0n));
  const [num, den] = plus(minus(below(held + size), below(held)), minus(above(held + size), above(held)));
  return ceil(mark * (ceiling * size * den - num), size * den * BPS);
}

/** How far the look lies from the mark on the taker's side. */
const against = (mark, look, buys) => (buys ? max(look - mark, 0n) : look !== 0n ? max(mark - look, 0n) : 0n);

/** A recorded price counts only if it is one; else it is 0, which `against` does not count. */
const recorded = price => (price <= MAX_PRICE ? price : 0n);

/** The looks are kept in buckets of this many slots, as a shift of the slot: 32. */
const WINDOW_SHIFT = 5n;
const NO_WINDOW = {high: 0n, low: 0n, priorHigh: 0n, priorLow: 0n};
const higher = (a, b) => max(a, b);
const lower = (a, b) => (a === 0n ? b : b === 0n ? a : min(a, b));
const bucket = slot => slot >> WINDOW_SHIFT;

/**
 * The highest and lowest look of a context's window that count in `slot`, as `{high, low}`, 0n for none: `window` is what
 * `readContext` gives and `was` the slot of the last recorded look. Both buckets count in the bucket of that look, its own
 * in the next, nothing later or without a look.
 */
export function countedWindow({high, low, priorHigh, priorLow}, was, slot) {
  if (was !== 0n && bucket(was) === bucket(slot)) return {high: higher(high, priorHigh), low: lower(low, priorLow)};
  if (was !== 0n && bucket(was) + 1n === bucket(slot)) return {high, low};
  return {high: 0n, low: 0n};
}

/**
 * What counts of the window after a `checkMark` that records the look `lookPrice` of `lookSlot` into `context`, as `quote`
 * takes it in the slot of that check.
 */
export function windowAfter(context, {lookPrice, lookSlot}) {
  if (lookSlot === 0n) return {high: 0n, low: 0n};
  const was = context.lookSlot;
  const price = recorded(lookPrice);
  const same = was !== 0n && bucket(was) === bucket(lookSlot);
  const next = was !== 0n && bucket(was) + 1n === bucket(lookSlot);
  const kept = same
    ? {...context, high: higher(context.high, price), low: lower(context.low, price)}
    : {...NO_WINDOW, high: price, low: price, ...(next ? {priorHigh: context.high, priorLow: context.low} : {})};
  return countedWindow(kept, lookSlot, lookSlot);
}

/**
 * `money` is booked capital plus locked margin, `ask` one row of Core's request. Nothing about the taker or their
 * transaction is asked. Returns `{price, qty}` or `{error}`.
 *
 * A fill that adds is quoted only after a `checkMark` of the same slot at the same mark, which the caller of this
 * function assumes. It is priced from the worst for the taker of three recorded prices: the mark, `ask.follower` and the
 * look of this slot; its half-spread is wider by the distance from the mark to that price and by `ask.gapBps`, what the
 * check records for a Pyth price. A buy also counts `ask.high`, a sale `ask.low`, the looks of the window that count in
 * the slot (`windowAfter`): this widens the half-spread of the price line up to the ceiling and causes no refusal. A fill
 * that reduces reads none of these.
 *
 * `ask.lookPrice` and `ask.lookSlot` are the last look that a `checkMark` recorded of the pool price (both 0n for none,
 * and for a Pyth source) and `ask.slot` the slot of the fill. A fill that reduces at a current mark goes by a look of
 * this slot, the worse of it and the mark for the taker. Without one it is refused while the recorded look is at most
 * `LOOK_WAIT_SLOTS` old, and priced on the mark after that.
 *
 * A quote is not a promise: see `poolCanFund`.
 */
export function quote({money, depth, ...settings}, ask) {
  const {takerBuys, oldPrice, makerSide, qty, mark, bandBps, makerContracts: held, gapBps = 0n, lookPrice = 0n, lookSlot = 0n,
    slot = 0n, follower = 0n, high = 0n, low = 0n} = ask;
  if (!(unsigned(money) && unsigned(depth) && settingsFit(settings)
    && unsigned(takerBuys, 1n) && unsigned(oldPrice, 1n) && unsigned(makerSide, SIDE.short) && unsigned(held)
    && unsigned(qty) && qty > 0n && unsigned(mark, MAX_PRICE) && mark > 0n && unsigned(bandBps, BPS) && unsigned(gapBps)
    && unsigned(lookPrice) && unsigned(lookSlot) && unsigned(slot) && unsigned(follower)
    && unsigned(high) && unsigned(low))) {
    return {error: ERROR.invalidParams};
  }
  const buys = takerBuys !== 0n;
  const reduces = isReducing(ask);
  if (!reduces && oldPrice !== 0n) return {error: ERROR.oracleStale};
  const lookNow = lookSlot === slot;
  // as the program counts: a look of a later slot than the fill's counts as an old one
  const recent = lookSlot !== 0n && BigInt.asUintN(64, slot - lookSlot) <= LOOK_WAIT_SLOTS;
  if (reduces && oldPrice === 0n && !lookNow && recent) return {error: ERROR.lookNeeded};
  const {limit, knee} = reach(capacity(money, depth, mark), settings.maxOi);
  const room = reduces ? held : held <= limit ? limit - held : 0n;
  if (room === 0n) return {error: ERROR.oiLimitExceeded};
  const size = min(qty, room);
  // Core's band, and, for a fill that reduces the pool, no price outside 1 .. MAX_PRICE; then as whole basis points of the mark.
  const priceRoom = buys ? MAX_PRICE - mark : mark - 1n;
  const band = mark * bandBps / BPS;
  const ticks = reduces ? min(band, priceRoom) : band;
  const ceiling = ticks * BPS / mark;
  const far = max(against(mark, recorded(follower), buys), lookNow ? against(mark, recorded(lookPrice), buys) : 0n);
  const wide = settings.halfSpread + gapBps + ceil(far * BPS, mark);
  const seen = against(mark, recorded(buys ? high : low), buys);
  const wider = settings.halfSpread + gapBps + ceil(max(far, seen) * BPS, mark);
  // the window counts only where no distance up to the band can leave the prices, so that it refuses nothing
  const line = ticks <= priceRoom ? min(wider, ceiling) : wide;
  let distance = 0n;
  if (oldPrice === 0n) {
    distance = reduces
      ? min(ceil(mark * min(settings.halfSpread, ceiling), BPS) + (lookNow ? min(against(mark, lookPrice, buys), ticks) : 0n), ticks)
      : lineDistance(mark, knee, {...settings, halfSpread: line}, ceiling, held, size);
  }
  // A fill that adds carries the line's full distance, at least the half-spread and the gap, or it is not quoted.
  if (!reduces && (wide > ceiling || distance > priceRoom)) return {error: ERROR.execPriceClamp};
  return {price: buys ? mark + distance : mark - distance, qty: size};
}

/**
 * The largest fill of up to `ask.qty` contracts that Core takes at this quote, as `{price, qty}`, or null where not even one
 * contract goes. Core takes a quote whole or refuses the order whole, so an order is sized before it is sent: `limit` is the
 * order's price limit, which Core takes only above 0, `ceilingRoom` what the market's ceiling still lets a fill add. A fill adds contracts to the market
 * only beyond what one of the two sides hands over: the pool, or the taker, who holds `takerHeld` contracts on the other
 * side of the trade. The price never improves with the size, so the largest size is found by halving. Margin is not looked
 * at: see `poolCanFund`.
 */
export function largestFill(pool, ask, {limit, ceilingRoom, takerHeld = 0n} = {}) {
  if (limit !== undefined && !(unsigned(limit) && limit > 0n)) return null;
  const at = qty => {
    const answer = quote(pool, {...ask, qty});
    if (answer.error || limit === undefined) return answer.error ? null : answer;
    return (ask.takerBuys !== 0n ? answer.price <= limit : answer.price >= limit) ? answer : null;
  };
  const most = ceilingRoom === undefined || isReducing(ask) ? ask.qty : min(ask.qty, takerHeld + max(ceilingRoom, 0n));
  if (most <= 0n) return null;
  const whole = at(most);
  if (whole) return whole;
  let [fits, fails] = [0n, most];
  while (fails - fits > 1n) {
    const middle = (fits + fails) / 2n;
    if (at(middle)) fits = middle; else fails = middle;
  }
  return fits > 0n ? at(fits) : null;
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

export const initData = ({portfolio, marketId, depth, halfSpread, skew, slope, maxOi, baseCapacity, adapter}) =>
  pack(['u8', OP.init], ['zero:7', Buffer.alloc(7)], ['key', portfolio], ['u64', marketId], ['u64', depth], ['u64', halfSpread],
    ['u64', skew], ['u64', slope], ['u64', maxOi],
    ['u64', baseCapacity], ['key', adapter]);

/**
 * Records that the market's mark stands on its price record in this slot, which a fill that adds needs; it never
 * fails for the state of the price, and then records nothing. Anyone may send it, in the transaction of the trade
 * and after the Adapter's record of that slot.
 */
export const checkMark = ({program, context, portfolio, market, adapter, price}) => ({
  programId: program,
  keys: [writable(context), ...[portfolio, market, adapter, price].map(readonly)],
  data: pack(['u8', OP.checkMark]),
});

/** What `CheckMark` reads of a price account. */
const PRICE_LOOK = {kind: ['u8', 8], run: ['u32', 12], follower: ['u64', 16], price: ['u64', 73], conf: ['u64', 81],
  publishTime: ['i64', 93], lookPrice: ['u64', 216], look: ['u64', 224], settled: ['u64', 296]};
export const readPriceLook = data => fields(PRICE_LOOK, data);
/** The record's kind of a Pyth source, and the samples after a silence that stand in for a settled record. */
const PYTH_KIND = 2;
const WARM_SAMPLES = 8;
/** The most that a publication may be ahead of the clock. */
const MOST_AHEAD_SECONDS = 30n;

/** Whether the programs still take a publication of `time` at `now`, `most` seconds being the age they allow. */
const fresh = (time, now, most) => now - time <= most && time - now <= MOST_AHEAD_SECONDS;

/**
 * What a `CheckMark` in the slot and at the time of `clock` records for a fill that adds, as `quote` takes it: `gapBps`,
 * what the half-spread lacks to the least for a Pyth price and 0 for a pool price, the `follower`, the `lookPrice` and
 * `lookSlot` of the last look, and `high` and `low`, what counts of the window with that look (all but the first 0n for a
 * Pyth price). `price` is what `readPriceLook` gives, `adapter` what `readAdapter` gives, `market` what `readMarket` gives
 * and `context` what `readContext` gives of the pool's matcher. Null where the check accepts no mark, so that such a fill is
 * refused: the mark is not of this slot or not the Adapter's recorded price, the recorded price is too old, or a pool
 * source has no look in this slot or is not warm. Ahead of a packet's own price steps, give it `afterPriceSteps`.
 */
export function additionRecord({price, adapter, market, context}, {slot, now}, halfSpread = WORKING.halfSpread) {
  if (!context) throw new Error('the matcher context is needed: it holds the window of looks');
  const pyth = Number(price.kind) === PYTH_KIND;
  const mark = market.markPrice;
  const most = pyth ? POLICY.PYTH_MARK_MAX_AGE_SECONDS : POLICY.MARK_MAX_AGE_SECONDS;
  const warm = price.settled === 1n || (!pyth && Number(price.run) >= WARM_SAMPLES);
  if (market.lastOracleSlot !== slot || adapter.basePrice !== mark || mark === 0n || !fresh(adapter.baseTime, now, most)
    || !warm || (!pyth && price.look >> 16n !== slot)) return null;
  if (pyth) {
    const gapBps = halfSpread < POLICY.PYTH_ADDING_HALF_SPREAD_BPS ? POLICY.PYTH_ADDING_HALF_SPREAD_BPS - halfSpread : 0n;
    return {gapBps, follower: 0n, lookPrice: 0n, lookSlot: 0n, high: 0n, low: 0n};
  }
  const look = {lookPrice: price.lookPrice, lookSlot: price.look >> 16n};
  return {gapBps: 0n, follower: price.follower, ...look, ...windowAfter(context, look)};
}

/**
 * The state that `additionRecord` reads, behind a packet's own `recordPrice` and `refreshIfStale` in the slot of `clock`: the
 * Adapter takes the publication of `price` if it is new and usable, and the market takes one crank towards the recorded
 * price unless it has its mark of this slot already; without a mark only an empty market takes one, of at least 10,000. So the gap is null where one packet's steps do not reach the price.
 * A pool source's look of this slot is not known ahead: it is taken to read the price of the last one.
 */
export function afterPriceSteps({price, adapter, market, context}, {slot, now}) {
  const usable = price.price !== 0n && price.price <= MAX_PRICE && price.conf <= price.price * adapter.maxConfBps / BPS
    && fresh(price.publishTime, now, adapter.maxFeedAge);
  const older = price.publishTime < adapter.baseSeen;
  const held = older ? adapter : usable
    ? {...adapter, baseSeen: price.publishTime, baseLive: 1n, basePrice: price.price, baseConf: price.conf, baseTime: price.publishTime}
    : {...adapter, baseSeen: price.publishTime, baseLive: 0n};
  const cranks = market.lastOracleSlot !== slot && held.baseLive === 1n && fresh(held.baseTime, now, held.maxFeedAge)
    && held.baseConf <= held.basePrice * held.maxConfBps / BPS
    && (market.markPrice !== 0n || (isEmpty(market) && held.basePrice >= BPS));
  return {
    price: Number(price.kind) === PYTH_KIND ? price : {...price, look: slot << 16n | (price.look & 0xffffn)},
    adapter: held,
    context,
    market: cranks ? {...market, markPrice: markAfterStep(market, held.basePrice, slot), lastOracleSlot: slot} : market,
  };
}

/** `context` signs its own setup; `program` is the matcher. */
export const initMatcher = ({program, context, ...settings}) =>
  ({programId: program, keys: [payer(context)], data: initData(settings)});

const CONTEXT = {marker: ['u32', 0], status: ['u32', 4], seq: ['u64', 8], price: ['u64', 16], qty: ['u64', 24],
  checkSlot: ['u64', 32], checkMark: ['u64', 40], checkGap: ['u64', 48], adapter: ['key', 56],
  lookPrice: ['u64', 88], lookSlot: ['u64', 96], follower: ['u64', 104],
  high: ['u64', 112], low: ['u64', 120], priorHigh: ['u64', 128], priorLow: ['u64', 136], portfolio: ['key', 144], marketId: ['u64', 176], depth: ['u64', 184], halfSpread: ['u64', 192], skew: ['u64', 200],
  slope: ['u64', 208], maxOi: ['u64', 216], baseCapacity: ['u64', 224]};

export const readContext = data =>
  Object.fromEntries(Object.entries(CONTEXT).map(([name, [type, at]]) => [name, unpack(type, data, at)]));

/** What Core sends for one row, `MatcherRequest.bytes`. */
export const requestBytes = ({number, takerBuys, oldPrice, makerSide, marketId, qty, mark, bandBps, makerContracts}) =>
  pack(['u8', OP.quote], ['u8', 1], ['zero:6', Buffer.alloc(6)], ['u64', number], ['u8', Number(takerBuys)], ['u8', Number(oldPrice)],
    ['u8', Number(makerSide)], ['zero:5', Buffer.alloc(5)], ['u64', marketId], ['u64', qty], ['u64', mark], ['u64', bandBps],
    ['u64', makerContracts]);
