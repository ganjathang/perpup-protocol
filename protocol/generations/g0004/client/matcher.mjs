// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool's matcher (`../sources/matcher`): its instructions, its account and what it quotes. All numbers are BigInt.
// `quote` is written from the rule in the matcher's README, in exact fractions, not from the program's 64-bit steps;
// the harness runs the same cases through both.
import {pack, unpack} from './bytes.mjs';
import {payer} from './instructions/metas.mjs';

export const OP = {init: 0, quote: 2};
export const CONTEXT_SIZE = 224;
export const POS_SCALE = 1_000_000n;
export const BPS = 10_000n;
export const MAX_PRICE = 1_000_000_000_000n;
export const MAX_OI = 10_000_000_000_000n;
export const INVENTORY_DEN = 15n;
/** Working values of the settings, to be calibrated. */
export const WORKING = {halfSpread: 20n, skew: 3n, slope: 200n, maxOiCapacities: 2n};
export const SIDE = {flat: 0n, long: 1n, short: 2n};
/** The errors of the rule, by the numbers of upstream's `PErr`. */
export const ERROR = {invalidParams: 103, oracleStale: 106, oiLimitExceeded: 114};

const U64_MAX = (1n << 64n) - 1n;
const min = (a, b) => (a < b ? a : b);
const ceil = (a, b) => (a + b - 1n) / b;

export function capacity(money, depth, mark) {
  return min(min(money, depth) * POS_SCALE / (INVENTORY_DEN * mark), MAX_OI);
}

/** The settings of a new pool: the working values, `maxOi` from the capacity it starts with. */
export function workingSettings({money, depth, mark}) {
  const {halfSpread, skew, slope, maxOiCapacities} = WORKING;
  return {halfSpread, skew, slope, maxOi: min(maxOiCapacities * capacity(money, depth, mark), MAX_OI)};
}

export const settingsFit = ({halfSpread, skew, slope, maxOi}) =>
  halfSpread <= BPS && skew <= slope && slope >= 1n && slope <= BPS && maxOi <= MAX_OI;

/** Where the price line reaches `ceiling` basis points. */
function reach(cap, {halfSpread, skew, slope}, ceiling) {
  if (ceiling <= halfSpread) return 0n;
  if (ceiling <= halfSpread + skew) return cap * (ceiling - halfSpread) / skew;
  return cap + cap * (ceiling - halfSpread - skew) / slope;
}

/** `2 * max(cap, 1)` times the sum of the distance over the first `position` contracts, in basis points. */
function area(position, cap, settings, ceiling) {
  const {halfSpread, skew, slope} = settings;
  const unit = cap > 0n ? cap : 1n;
  const line = min(position, reach(cap, settings, ceiling));
  const low = min(line, cap);
  const high = line - low;
  return 2n * unit * halfSpread * low + skew * low * low
    + 2n * unit * (halfSpread + skew) * high + slope * high * high
    + 2n * unit * ceiling * (position - line);
}

/**
 * `money` is booked capital plus locked margin, `ask` one row of Core's request, `closes` whether Core enforces that
 * the fill only reduces the taker's position. Returns `{price, qty}` or `{error}`.
 */
export function quote({money, depth, ...settings}, ask, closes) {
  const {takerBuys, oldPrice, makerSide, qty, mark, bandBps, makerContracts: held} = ask;
  if (!(mark > 0n && mark <= MAX_PRICE && bandBps <= BPS && qty > 0n)) return {error: ERROR.invalidParams};
  const buys = takerBuys !== 0n;
  const reduces = held !== 0n && ((makerSide === SIDE.long && buys) || (makerSide === SIDE.short && !buys));
  if (!reduces && oldPrice !== 0n) return {error: ERROR.oracleStale};
  const cap = capacity(money, depth, mark);
  const limit = closes ? settings.maxOi : min(cap, settings.maxOi);
  const room = reduces ? held : held <= limit ? limit - held : 0n;
  if (room === 0n) return {error: ERROR.oiLimitExceeded};
  const size = min(qty, room);
  // Core's band, and no price outside 1 .. MAX_PRICE; then as whole basis points of the mark.
  const ticks = min(mark * bandBps / BPS, buys ? MAX_PRICE - mark : mark - 1n);
  const ceiling = ticks * BPS / mark;
  let distance = 0n;
  if (oldPrice === 0n) {
    if (reduces) distance = ceil(mark * min(settings.halfSpread, ceiling), BPS);
    else {
      const sum = area(held + size, cap, settings, ceiling) - area(held, cap, settings, ceiling);
      distance = ceil(mark * sum, size * 2n * (cap > 0n ? cap : 1n) * BPS);
    }
  }
  return {price: buys ? mark + distance : mark - distance, qty: size};
}

export const money = ({capital, totalLockedMm}) => min(capital + totalLockedMm, U64_MAX);

// ---- bytes ----

export const initData = ({portfolio, marketId, depth, halfSpread, skew, slope, maxOi}) =>
  pack(['u8', OP.init], ['zero:7', Buffer.alloc(7)], ['key', portfolio], ['u64', marketId], ['u64', depth], ['u64', halfSpread],
    ['u64', skew], ['u64', slope], ['u64', maxOi]);

/** `context` signs its own setup; `program` is the matcher. */
export const initMatcher = ({program, context, ...settings}) =>
  ({programId: program, keys: [payer(context)], data: initData(settings)});

const CONTEXT = {marker: ['u32', 0], status: ['u32', 4], seq: ['u64', 8], price: ['u64', 16], qty: ['u64', 24],
  portfolio: ['key', 144], marketId: ['u64', 176], depth: ['u64', 184], halfSpread: ['u64', 192], skew: ['u64', 200],
  slope: ['u64', 208], maxOi: ['u64', 216]};

export const readContext = data =>
  Object.fromEntries(Object.entries(CONTEXT).map(([name, [type, at]]) => [name, unpack(type, data, at)]));

/** What Core sends for one row, `MatcherRequest.bytes`. */
export const requestBytes = ({number, takerBuys, oldPrice, makerSide, marketId, qty, mark, bandBps, makerContracts}) =>
  pack(['u8', OP.quote], ['u8', 1], ['zero:6', Buffer.alloc(6)], ['u64', number], ['u8', Number(takerBuys)], ['u8', Number(oldPrice)],
    ['u8', Number(makerSide)], ['zero:5', Buffer.alloc(5)], ['u64', marketId], ['u64', qty], ['u64', mark], ['u64', bandBps],
    ['u64', makerContracts]);
