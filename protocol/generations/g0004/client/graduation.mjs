// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Graduation in two steps: the pool's addresses and record, the quantities the Wrapper derives, and the
// choice of a reservation. All numbers are BigInt.
import {policyConstants} from '../sources/policy/commitment.mjs';
import {SIZE, readMarket, takesOpenings} from './core-accounts.mjs';
import {SYSTEM_PROGRAM, reservedMarketAddress} from './addresses.mjs';
import {SIDE, largestFill} from './matcher.mjs';
import {pack} from './bytes.mjs';
import {fields} from './records.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
/** The words of an addition record. */
const RECORDED = ['gapBps', 'follower', 'lookPrice', 'lookSlot', 'high', 'low'];
const min = (a, b) => (a < b ? a : b);

export const POOL_SIZE = 640;
export const POOL_MAGIC = 'PUPOOL03';
/** A reservation older than this is not used: Core lets anyone wind an unpriced market down after twice as long. */
export const REUSE_SLOTS = POLICY.MARKET_MAX_STALENESS_SLOTS / 2n;
/** How many numbers are read at once when a reservation is searched. */
export const PAGE = 16;



const POOL = {bump: ['u8', 8], rewardBump: ['u8', 9], unit: ['i8', 10], epoch: ['u16', 12], mint: ['key', 16], curve: ['key', 48], shareMint: ['key', 80],
  market: ['key', 112], portfolio: ['key', 144], matcherContext: ['key', 176], adapterState: ['key', 208], price: ['key', 240],
  feeEscrow: ['key', 304], releaseEscrow: ['key', 336], depositEscrow: ['key', 368], shareEscrow: ['key', 400], release: ['key', 432],
  marketId: ['u64', 464], graduationPrice: ['u64', 472], graduationDepth: ['u64', 480], number: ['u64', 488], depthRisk: ['u64', 528],
  graduatedSlot: ['u64', 600], baseCapacity: ['u64', 632]};
export const LAYOUTS = {pool: POOL};

/** A pool record, or null when the account is none. */
export function readPool(account, wrapper) {
  if (account?.owner !== wrapper || account.data.length !== POOL_SIZE || account.data.subarray(0, 8).toString('latin1') !== POOL_MAGIC) return null;
  return fields(POOL, account.data);
}

/** The ceiling a market is created with, from a price account's price and depth. */
export function marketCeiling(price, depth) {
  const risk = depth * POLICY.DEPTH_RISK_NUM / POLICY.DEPTH_RISK_DEN;
  const notional = min(POLICY.OI_NOTIONAL_MAX, risk * POLICY.OI_NUM / POLICY.OI_DEN);
  return min(POLICY.OI_QUANTITY_MAX, notional * POLICY.POS_SCALE / price);
}

/** What a graduation derives from the evidence and the pool's cash for its matcher, whose `maxOi` is the market's. */
export function matcherQuantities(price, depth, cash) {
  const risk = depth * POLICY.DEPTH_RISK_NUM / POLICY.DEPTH_RISK_DEN;
  const baseCapacity = min(POLICY.OI_QUANTITY_MAX, min(cash, risk) * POLICY.POS_SCALE / (POLICY.INVENTORY_DEN * price));
  return {depth: risk, baseCapacity};
}

/**
 * What a reservation at that price and depth asks Core for: three quarters of the ceiling, rounded up. With the depth
 * unchanged it serves prices from about two thirds to four thirds of this one. A change of depth has no such bound.
 */
export const reservedCeiling = (price, depth) =>
  (marketCeiling(price, depth) * POLICY.RESERVATION_NUM + POLICY.RESERVATION_DEN - 1n) / POLICY.RESERVATION_DEN;

/**
 * What a new position on one side can open against the pool in `slot`, and at which price. `pool` is what `quote` takes:
 * `money` is the pool's capital and locked margin, the rest its matcher's settings. `takerBuys` is the trade's direction,
 * `market` what `readMarket` gives, `makerSide` and `held` the pool's position in it as the matcher names it. `limit` is
 * the worst price that the taker accepts, if there is one. `record` is the whole of what `additionRecord` gives for the
 * check of the slot: the look in it also decides the price of a fill against the pool's own position. A missing or partial
 * record is an error; where `additionRecord` gives none, the check accepts no mark and there is no room to show.
 *
 * Returns `{fills, next, total}`. `fills` are up to two orders of `{price, qty}`, each the largest that Core takes: a fill
 * never takes the pool through zero, so while the pool holds the other side the first is what it holds, which the market's
 * ceiling does not bind, and the second adds. `next` is the size of the first and `total` of both; an order above such a
 * size may be refused whole. Margin checks still apply, and the pool's money, and with it the second fill, moves with the
 * first. At an old price, and in a market that is not active, no room is given; in wind-down the pool's own position can
 * still be taken over, at the mark, which is no opening.
 */
export function openingRoom(pool, {takerBuys, market, slot, makerSide, held, limit, record}) {
  if (!record || RECORDED.some(word => typeof record[word] !== 'bigint')) {
    throw new Error('the whole addition record is needed (additionRecord)');
  }
  const {gapBps, follower, lookPrice, lookSlot, high, low} = record;
  if (!takesOpenings(market, slot)) return {fills: [], next: 0n, total: 0n};
  const {markPrice: mark, imBps, mmBps, maxOi, oiLong, oiShort} = market;
  const reduces = held !== 0n && makerSide === (takerBuys ? SIDE.long : SIDE.short);
  const row = {takerBuys: takerBuys ? 1n : 0n, oldPrice: 0n, mark, bandBps: imBps - mmBps, qty: POLICY.OI_QUANTITY_MAX, gapBps,
    follower, high, low,
    slot, lookPrice, lookSlot};
  const within = {ceilingRoom: maxOi - (oiLong > oiShort ? oiLong : oiShort), limit};
  const first = largestFill(pool, {...row, makerSide, makerContracts: held}, within);
  const second = reduces && first?.qty === held
    ? largestFill(pool, {...row, makerSide: SIDE.flat, makerContracts: 0n}, within) : null;
  const fills = [first, second].filter(Boolean);
  return {fills, next: first?.qty ?? 0n, total: fills.reduce((sum, {qty}) => sum + qty, 0n)};
}

/**
 * Whether a graduation that computes `ceiling` in the slot `slot` takes this reserved market: by the programs' rule, a
 * reserved ceiling from half the current one, rounded up, to the whole; and with time to spare before it is wound down.
 */
export function fits(market, {ceiling, slot}) {
  if (market.state !== 'active' || market.markPrice !== 0n) return false;
  const floor = (ceiling * POLICY.RESERVATION_MIN_NUM + POLICY.RESERVATION_MIN_DEN - 1n) / POLICY.RESERVATION_MIN_DEN;
  return market.maxOi >= floor && market.maxOi <= ceiling && market.lastOracleSlot < slot && slot - market.lastOracleSlot <= REUSE_SLOTS;
}

const free = account => account === null || (account.owner === SYSTEM_PROGRAM && account.data.length === 0);

/** How many reservations one price account names. */
export const NUMBERS = 256;
/**
 * The number of the `n`th reservation made with the price account `price`: its upper seven bytes are the account's
 * first, which is how the graduation is held to the account of the reservation.
 */
export function reservationNumber(price, n) {
  const first = pack(['key', price]).readBigUInt64LE(0);
  return (first & ~0xffn) | BigInt(n);
}

/**
 * The reservation to graduate with: the first number of `price` whose market fits, else its first free number, which
 * has to be reserved. `ceiling` is the current one, and a market fits by the rule of the programs, which `fits`
 * repeats; it also has to be young enough. Numbers are counted from zero, so that everybody who uses this price
 * account finds the reservations of everybody else. They are read `PAGE` at a time, and the search ends with the first
 * page that has a fitting market or a free number.
 * `load` reads the accounts of a list of addresses, with null for one that does not exist.
 */
export async function chooseReservation({wrapper, core, pool, price, ceiling, slot, load}) {
  for (let first = 0; first < NUMBERS; first += PAGE) {
    const numbers = Array.from({length: PAGE}, (_, i) => reservationNumber(price, first + i));
    const accounts = await load(numbers.map(number => reservedMarketAddress(wrapper, pool, number)));
    const found = numbers.findIndex((_, i) => fits(readMarket(accounts[i], core), {ceiling, slot}));
    if (found >= 0) return {number: numbers[found], reserved: true};
    // Numbers are taken from the lowest, so a page with a free number is the last one worth reading.
    const open = accounts.findIndex(free);
    if (open >= 0) return {number: numbers[open], reserved: false};
  }
  throw new Error('no free reservation number for this price account');
}

/**
 * The lamports a new reservation puts down: the rent of its market. They come back to the payer only when Core closes
 * that market: after `MARKET_MAX_STALENESS_SLOTS` without a price anybody may wind an unused one down, resolve it and
 * close it. Core does not close a market while somebody's payment sits in its insurance or buffer pot, and this
 * version has no way to take one out. A market that a graduation took keeps its rent as long as it lives.
 */
export const reservationRent = ({rentBase, rentPerByte}) => rentBase + rentPerByte * BigInt(SIZE.market);
