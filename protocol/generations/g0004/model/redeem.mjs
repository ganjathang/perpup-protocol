// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A reference for a priced redemption, written from the rule and independent of the program and the client. All amounts
// are BigInt atoms. `node redeem.mjs` rewrites redeem-vectors.json; with an argument it answers that one case.
import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const BPS = 10_000n;
const POS_SCALE = 1_000_000n;
const U64 = (1n << 64n) - 1n;

export const POLICY = {reserveBps: 33_300n, openBps: 40_000n, ceilingBps: 25_000n, exitFeeBps: 20n};
/** The working value of the multiple of the pool's own position and the values it is compared at. */
export const RESERVES = [33_300n, 30_000n, 40_000n, 75_000n];
export const ACCEPT_ZERO = 1;
export const TAKE_FREE = 2;

const min = (...all) => all.reduce((a, b) => (a < b ? a : b));
const atLeastZero = a => (a < 0n ? 0n : a);
const up = (a, b) => (a + b - 1n) / b;

const larger = (a, b) => (a > b ? a : b);

/**
 * What stays in the pool, each value at the mark and rounded up: a multiple of its own position's value and, while
 * anything is open in the market, a multiple of the larger open side or of the market's ceiling per side. `side` is the
 * larger open side in contracts, `ceiling` the most contracts a side takes; without a `side` nothing is open. Where the
 * market is not `active`, only the own position counts. A figure that does not fit 64 bits is the largest 64-bit word.
 */
export function reserve({contracts, side = 0n, ceiling = 0n, mark, active = true}, reserveBps) {
  const scaled = (a, b, d) => min(up(a * b, d), U64);
  const part = (count, bps) => scaled(scaled(count, mark, POS_SCALE), bps, BPS);
  const own = part(contracts, reserveBps);
  if (!active || side === 0n) return own;
  return larger(own, larger(part(side, POLICY.openBps), part(ceiling, POLICY.ceilingBps)));
}

/**
 * `Q`. `capital` and `locked` are the pool portfolio's free and locked money, `margin` what Core wants both together to
 * cover after a withdrawal: free capital is what Core lets the pool withdraw.
 */
export function quotable(state, {reserveBps} = POLICY) {
  const {capital, locked = 0n, margin = 0n} = state;
  const equity = capital + locked;
  const free = atLeastZero(min(capital, equity - margin));
  return atLeastZero(min(free, equity - reserve(state, reserveBps)));
}

/** What `burned` of `supply` shares are paid out of `state`. */
function paid(state, burned, policy) {
  const {supply, profit = 0n} = state;
  const equity = state.capital + (state.locked ?? 0n);
  const gross = burned * equity / supply;
  const fee = burned === supply ? 0n : up(gross * policy.exitFeeBps, BPS);
  return {gross, fee, pay: gross - fee, forfeit: burned * min(equity + profit, U64) / supply - gross};
}

/** The signed limit that a payment of `burned` shares misses, or null. The limits are meant for all `shares`. */
function missed({pay, forfeit}, burned, {shares, minOut = 0n, maxForfeit = U64, flags = 0}) {
  return burned === 0n ? 'nothing is free'
    : pay * shares < minOut * burned ? 'below the least payment'
    : pay === 0n && !(flags & ACCEPT_ZERO) ? 'nothing is paid'
    : forfeit * shares > maxForfeit * burned ? 'too much unpaid gain'
    : null;
}

/**
 * A priced redemption of `shares` out of `supply`. `profit` is the pool's unpaid gain. Where the request can be filled
 * as signed, `burned` shares end, `kept` go back to the holder, `pay` leaves the pool and `fee` stays in it. Where it
 * cannot, the answer names why: the holder's own execution (`byOwner`) has it in `returned` and all shares come back,
 * anybody else's `waits`: nothing happens and the request stays.
 */
export function redemption(state, order, policy = POLICY) {
  const {shares, flags = 0, byOwner = false} = order;
  const equity = state.capital + (state.locked ?? 0n);
  const free = quotable(state, policy);
  const burned = equity === 0n ? shares : min(shares, free * state.supply / equity);
  const partial = !(flags & TAKE_FREE) && burned < shares;
  const broken = missed(paid(state, partial ? shares : burned, policy), partial ? shares : burned, order)
    ?? (partial ? 'not all of it is free' : null);
  return {free, burned, kept: shares - burned, ...paid(state, burned, policy), returned: byOwner ? broken : null,
    waits: !byOwner && broken !== null};
}

/* The reserve around the largest 64-bit word, the same for the client: counts and a mark whose figure does not fit. */
const WORD = 2n ** 64n - 1n;
const AT_ONE = {contracts: 0n, side: 1n, ceiling: 0n, mark: 1_000_000n};
export const BOUNDARY = [
  {...AT_ONE, side: WORD / 4n, expected: (WORD / 4n) * 4n},
  {...AT_ONE, side: WORD / 4n + 1n, expected: WORD},
  {...AT_ONE, ceiling: (WORD / 5n) * 2n, expected: (WORD / 5n) * 5n},
  {...AT_ONE, ceiling: (WORD / 5n) * 2n + 1n, expected: WORD},
  {contracts: 0n, side: 10n ** 13n, ceiling: 1n, mark: 10n ** 12n, expected: WORD},
  {contracts: 0n, side: 1n, ceiling: 10n ** 13n, mark: 10n ** 12n, expected: WORD},
  // Winding down only the own position counts: the last value whose multiple fits, and the first that does not.
  {contracts: 5_539_562_784_897n, side: 5_539_562_784_897n, ceiling: 0n, mark: 10n ** 12n, active: false, expected: 18_446_744_073_707_010_000n},
  {contracts: 5_539_562_784_898n, side: 5_539_562_784_898n, ceiling: 0n, mark: 10n ** 12n, active: false, expected: WORD},
];

/* The vectors. A pool of 1,000 with the matcher's limit of 132, in a market at a price of 50. */

const USDC = 1_000_000n;
const MARK = 50_000_000n;
const contractsOf = value => value * USDC * POS_SCALE / MARK;
/** A position of the pool, which is then the larger open side, in a market whose ceiling per side is `ceiling`. */
const position = (value, ceiling = 0n) => ({contracts: contractsOf(value), side: contractsOf(value), ceiling: contractsOf(ceiling), mark: MARK});
/** 1,000 shares for 1,000 of equity, in atoms of 6 decimals. */
const pool = (value, equity = 1_000n * USDC, supply = 1_000n * USDC) => ({capital: equity, supply, ...position(value)});
/** The pool flat or short `value`, while others hold `side` in a market with a ceiling of `ceiling` per side. */
const open = (value, side, ceiling, equity = 1_000n * USDC) => ({...pool(value, equity), side: contractsOf(side), ceiling: contractsOf(ceiling)});

export const NAMED = [
  ...[0n, 33n, 66n, 132n].flatMap(value => [
    {name: `position ${value}, everything asked, in full or nothing`, state: pool(value), order: {shares: 1_000n * USDC}},
    {name: `position ${value}, everything asked, what is free`, state: pool(value), order: {shares: 1_000n * USDC, flags: TAKE_FREE}},
    {name: `position ${value}, a tenth`, state: pool(value), order: {shares: 100n * USDC}},
    {name: `position ${value}, deposit 780 and redeem it`, state: pool(value), order: {shares: 780n * USDC, flags: TAKE_FREE}},
  ]),
  {name: 'the least payment scales with what is burned: passes', state: pool(132n), order: {shares: 1_000n * USDC, minOut: 998n * USDC, flags: TAKE_FREE}},
  {name: 'the least payment scales with what is burned: one atom more', state: pool(132n), order: {shares: 1_000n * USDC, minOut: 998n * USDC + 1n, flags: TAKE_FREE}},
  {name: 'the least payment of a full redemption', state: pool(0n), order: {shares: 100n * USDC, minOut: 99_800_000n}},
  {name: 'the least payment of a full redemption, one atom more', state: pool(0n), order: {shares: 100n * USDC, minOut: 99_800_001n}},
  {name: 'nothing is free: everything returns, also with an accepted zero', state: pool(300n, 500n * USDC), order: {shares: 100n * USDC, flags: ACCEPT_ZERO | TAKE_FREE}},
  {name: 'a share worth more than what is free', state: {...pool(0n, 1_000n * USDC, 3n), ...position(250n)}, order: {shares: 1n, flags: ACCEPT_ZERO | TAKE_FREE}},
  {name: 'a pool without equity, unaccepted', state: pool(0n, 0n), order: {shares: 100n * USDC}},
  {name: 'a pool without equity, accepted', state: pool(0n, 0n), order: {shares: 100n * USDC, flags: ACCEPT_ZERO}},
  {name: 'a payment of one atom goes to the fee', state: pool(0n, 1_000n * USDC, 1_000n * USDC), order: {shares: 1n}},
  {name: 'the same, accepted', state: pool(0n, 1_000n * USDC, 1_000n * USDC), order: {shares: 1n, flags: ACCEPT_ZERO}},
  {name: 'the last share pays no fee', state: pool(0n), order: {shares: 1_000n * USDC}},
  {name: 'one share short of the last pays it', state: pool(0n), order: {shares: 1_000n * USDC - 1n}},
  {name: 'in full or nothing, not all free: the holder executes', state: pool(132n), order: {shares: 1_000n * USDC, byOwner: true}},
  {name: 'in full or nothing, not all free, the least payment of all missed', state: pool(132n), order: {shares: 1_000n * USDC, minOut: 1_000n * USDC}},
  {name: 'in full or nothing, not all free, the least payment of all met to the atom', state: pool(132n), order: {shares: 1_000n * USDC, minOut: 1_000n * USDC - 0n}},
  {name: 'nothing open: the ceiling holds nothing back', state: open(0n, 0n, 132n), order: {shares: 1_000n * USDC, flags: TAKE_FREE}},
  {name: 'one contract open beside a flat pool', state: {...open(0n, 0n, 132n), side: 1n}, order: {shares: 1_000n * USDC, flags: TAKE_FREE}},
  {name: 'a quarter of the ceiling open', state: open(0n, 33n, 132n), order: {shares: 1_000n * USDC, flags: TAKE_FREE}},
  {name: 'the open side above five eighths of the ceiling', state: open(0n, 132n, 132n), order: {shares: 1_000n * USDC, flags: TAKE_FREE}},
  {name: 'the pool holds less than the larger side', state: open(33n, 100n, 132n), order: {shares: 1_000n * USDC, flags: TAKE_FREE}},
  {name: 'no atom is free', state: open(0n, 1n, 132n, 330n * USDC), order: {shares: 100n * USDC, flags: ACCEPT_ZERO | TAKE_FREE}},
  {name: 'one atom is free', state: open(0n, 1n, 132n, 330n * USDC + 1n), order: {shares: 1_000n * USDC, flags: ACCEPT_ZERO | TAKE_FREE}},
  {name: 'a price that does not divide', state: pool(66n, 997_654_321n, 1_234_567_891n), order: {shares: 1_000_000_007n, flags: TAKE_FREE}},
];

/** A small generator with a fixed seed. */
export function draws(seed) {
  let state = BigInt(seed);
  return bound => {
    state ^= (state << 13n) & U64;
    state ^= state >> 7n;
    state ^= (state << 17n) & U64;
    return state % bound;
  };
}
export function drawnCase(below, name) {
  const supply = 1n + below(2_000n * USDC);
  const state = {...pool(below(350n), below(2_000n * USDC), supply)};
  state.side += contractsOf(below(2n) * below(200n));
  state.ceiling = contractsOf(below(2n) * below(400n));
  const shares = 1n + [supply, below(supply), below(supply / 1_000n + 1n)][Number(below(3n))] % supply;
  const flags = Number(below(4n));
  const gross = shares * state.capital / supply;
  const minOut = below(3n) ? 0n : below(gross + 2n);
  return {name, state, order: {shares, minOut, flags, byOwner: below(2n) === 0n}};
}

export function vectors() {
  const below = draws(0x9e3779b97f4a7c15n);
  const cases = [...NAMED, ...Array.from({length: 40}, (_, i) => drawnCase(below, `drawn ${i}`))];
  return RESERVES.map(reserveBps => ({reserveBps, exitFeeBps: POLICY.exitFeeBps,
    cases: cases.map(({name, state, order}) => ({name, side: 0n, ceiling: 0n, ...state, shares: order.shares, minOut: order.minOut ?? 0n, flags: order.flags ?? 0,
      byOwner: order.byOwner ?? false, expected: redemption(state, order, {...POLICY, reserveBps})}))}));
}
export const rendered = () => `${JSON.stringify(vectors(), (_, v) => (typeof v === 'bigint' ? Number(v) : v), 1)}\n`;

/** What a pool of 1,000 with a position of `value` gives: what is free, and the position against what the others keep. */
export function figures(value, reserveBps) {
  const policy = {...POLICY, reserveBps};
  const state = pool(value);
  const largest = redemption(state, {shares: 1_000n * USDC, flags: TAKE_FREE}, policy);
  // 220 belong to others; somebody deposits 780, the position is opened, and they take out what is free of theirs.
  const drain = redemption(state, {shares: 780n * USDC, flags: TAKE_FREE}, policy);
  const after = ({pay}) => ({paid: pay, stays: state.capital - pay, share: value * USDC * 10_000n / (state.capital - pay)});
  return {free: largest.free, largest: after(largest), drain: after(drain)};
}

/** `node redeem.mjs '{"state":…,"order":…,"reserveBps":…}'` answers one case, numbers as decimal strings. */
export function answer(text) {
  const {state, order, reserveBps} = JSON.parse(text);
  const big = found => Object.fromEntries(Object.entries(found).map(([name, value]) => [name, BigInt(value)]));
  const result = redemption(big(state), {...big(order), flags: order.flags ?? 0, byOwner: Boolean(order.byOwner)}, {...POLICY, reserveBps: BigInt(reserveBps)});
  return JSON.stringify(result, (_, v) => (typeof v === 'bigint' ? v.toString() : v));
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  if (process.argv[2]) console.log(answer(process.argv[2]));
  else writeFileSync(new URL('redeem-vectors.json', import.meta.url), rendered());
}
