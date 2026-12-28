// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Graduation in two steps: the pool's addresses and record, the quantities the Wrapper derives, and the
// choice of a reservation. All numbers are BigInt.
import {findProgramAddress} from '../../../../client/lib/solana.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';
import {SIZE, readMarket, takesOpenings} from './core-accounts.mjs';
import {SYSTEM_PROGRAM} from './addresses.mjs';
import {SIDE, largestFill} from './matcher.mjs';
import {pack} from './bytes.mjs';
import {fields} from './records.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
const min = (a, b) => (a < b ? a : b);

export const POOL_SIZE = 640;
export const POOL_MAGIC = 'PUPOOL03';
/** A reservation older than this is not used: Core lets anyone wind an unpriced market down after twice as long. */
export const REUSE_SLOTS = POLICY.MARKET_MAX_STALENESS_SLOTS / 2n;
/** How many numbers are read at once when a reservation is searched. */
export const PAGE = 16;

const derive = (program, tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], program);
const key = value => pack(['key', value]);

export const reservedMarketAddress = (wrapper, pool, number) => derive(wrapper, 'mrkt', key(pool), pack(['u64', number])).address;

/** Every address of the pool of `{mint, epoch}` and of its reservation `number`, with the bumps in the Wrapper's order. */
export function poolAddresses(wrapper, adapterProgram, mint, epoch, number) {
  const pool = derive(wrapper, 'curv', key(mint), pack(['u16', epoch]));
  const own = tag => derive(wrapper, tag, key(pool.address));
  const numbered = tag => derive(wrapper, tag, key(pool.address), pack(['u64', number]));
  const reserveReceiver = own('escr');
  const market = numbered('mrkt');
  const adapterState = numbered('adpt');
  const found = {
    pool, reserveReceiver, market, adapterState, oracleAuthority: derive(adapterProgram, 'orac', key(adapterState.address)),
    rewardRecipient: own('rwrd'), portfolio: own('pfl_'), matcherContext: derive(wrapper, 'mctx', key(pool.address), pack(['u32', 0])),
    depositEscrow: own('desc'), shareEscrow: own('sesc'), releaseEscrow: own('resc'), feeEscrow: own('fesc'),
  };
  return {...Object.fromEntries(Object.entries(found).map(([name, {address}]) => [name, address])), number, bumps: Object.values(found).map(({bump}) => bump)};
}

const POOL = {bump: ['u8', 8], rewardBump: ['u8', 9], unit: ['i8', 10], epoch: ['u16', 12], mint: ['key', 16], curve: ['key', 48], shareMint: ['key', 80],
  market: ['key', 112], portfolio: ['key', 144], matcherContext: ['key', 176], adapterState: ['key', 208], price: ['key', 240], mintRef: ['key', 272],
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

/** What a graduation derives from the evidence and the pool's cash for its matcher. */
export function matcherQuantities(price, depth, cash) {
  const risk = depth * POLICY.DEPTH_RISK_NUM / POLICY.DEPTH_RISK_DEN;
  const baseCapacity = min(POLICY.OI_QUANTITY_MAX, min(cash, risk) * POLICY.POS_SCALE / (POLICY.INVENTORY_DEN * price));
  return {depth: risk, baseCapacity, maxOi: min(POLICY.OI_QUANTITY_MAX, baseCapacity * POLICY.MAX_OI_CAPACITIES)};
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
 * the worst price that the taker accepts, if there is one.
 *
 * Returns `{fills, next, total}`. `fills` are up to two orders of `{price, qty}`, each the largest that Core takes: a fill
 * never takes the pool through zero, so while the pool holds the other side the first is what it holds, which the market's
 * ceiling does not bind, and the second adds. `next` is the size of the first and `total` of both; an order above such a
 * size may be refused whole. Margin checks still apply, and the pool's money, and with it the second fill, moves with the
 * first. At an old price, and in a market that is not active, no room is given; in wind-down the pool's own position can
 * still be taken over, at the mark, which is no opening.
 */
export function openingRoom(pool, {takerBuys, market, slot, makerSide, held, limit}) {
  if (!takesOpenings(market, slot)) return {fills: [], next: 0n, total: 0n};
  const {markPrice: mark, imBps, mmBps, maxOi, oiLong, oiShort} = market;
  const row = {takerBuys: takerBuys ? 1n : 0n, oldPrice: 0n, mark, bandBps: imBps - mmBps, qty: POLICY.OI_QUANTITY_MAX};
  const within = {ceilingRoom: maxOi - (oiLong > oiShort ? oiLong : oiShort), limit};
  const reduces = held !== 0n && makerSide === (takerBuys ? SIDE.long : SIDE.short);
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

/**
 * The reservation to graduate with: the first number whose market fits, else the first free number, which has to be
 * reserved. `ceiling` is the current one, and a market fits by the rule of the programs, which `fits` repeats; it
 * also has to be young enough. Numbers are counted from zero, so that everybody finds the reservations of everybody
 * else. They are read `PAGE` at a time, and the search ends with the first page that has a fitting market or a free
 * number: a fitting market in a later page, which only a caller that skipped numbers can have left, is not looked
 * for. After `pages` full pages it gives up; the caller may search on with more, or reserve any free number.
 * `load` reads the accounts of a list of addresses, with null for one that does not exist.
 */
export async function chooseReservation({wrapper, core, pool, ceiling, slot, load, pages = 64}) {
  for (let page = 0; page < pages; page += 1) {
    const numbers = Array.from({length: PAGE}, (_, i) => BigInt(page * PAGE + i));
    const accounts = await load(numbers.map(number => reservedMarketAddress(wrapper, pool, number)));
    const found = numbers.findIndex((_, i) => fits(readMarket(accounts[i], core), {ceiling, slot}));
    if (found >= 0) return {number: numbers[found], reserved: true};
    // Numbers are taken from the lowest, so a page with a free number is the last one worth reading.
    const open = accounts.findIndex(free);
    if (open >= 0) return {number: numbers[open], reserved: false};
  }
  throw new Error('no free reservation number');
}

/**
 * The lamports a new reservation puts down: the rent of its market. They come back to the payer only when Core closes
 * that market: after `MARKET_MAX_STALENESS_SLOTS` without a price anybody may wind an unused one down, resolve it and
 * close it. Core does not close a market while somebody's payment sits in its insurance or buffer pot, and this
 * version has no way to take one out. A market that a graduation took keeps its rent as long as it lives.
 */
export const reservationRent = ({rentBase, rentPerByte}) => rentBase + rentPerByte * BigInt(SIZE.market);
