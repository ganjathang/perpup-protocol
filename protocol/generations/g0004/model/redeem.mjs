// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A reference for a priced redemption, written from the rule and independent of the program and the client. All amounts
// are BigInt atoms. `node redeem.mjs` rewrites redeem-vectors.json; with an argument it answers that one case.
import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const BPS = 10_000n;
const POS_SCALE = 1_000_000n;
const U64 = (1n << 64n) - 1n;

export const POLICY = {reserveBps: 33_300n, exitFeeBps: 20n};
/** The working value and the values the reserve is compared at. */
export const RESERVES = [33_300n, 30_000n, 40_000n, 75_000n];
export const ACCEPT_ZERO = 1;
export const TAKE_FREE = 2;

const min = (...all) => all.reduce((a, b) => (a < b ? a : b));
const atLeastZero = a => (a < 0n ? 0n : a);
const up = (a, b) => (a + b - 1n) / b;

/** What stays in the pool for its open position: a multiple of the position's value at the mark, rounded up. */
export const reserve = ({contracts, mark}, reserveBps) => up(up(contracts * mark, POS_SCALE) * reserveBps, BPS);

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
 * A priced redemption of `shares` out of `supply`. `profit` is the pool's unpaid gain. The answer's `returned` names
 * why all shares come back unchanged, or is null. `waits` says that nothing happens: the request stays. Otherwise
 * `burned` shares end, `kept` go back to the holder, `pay` leaves the pool and `fee` stays in it.
 *
 * In full or nothing (without `TAKE_FREE`): a limit that all shares miss sends them back. If all limits hold but not
 * all of it is free, the request waits, unless its holder is the one who executes (`byOwner`).
 */
export function redemption(state, order, policy = POLICY) {
  const {shares, flags = 0, byOwner = false} = order;
  const equity = state.capital + (state.locked ?? 0n);
  const free = quotable(state, policy);
  const burned = equity === 0n ? shares : min(shares, free * state.supply / equity);
  const partial = !(flags & TAKE_FREE) && burned < shares;
  const figures = paid(state, partial ? shares : burned, policy);
  const broken = missed(figures, partial ? shares : burned, order);
  const returned = broken ?? (partial && byOwner ? 'not all of it is free' : null);
  return {free, burned, kept: shares - burned, ...paid(state, burned, policy), returned, waits: partial && returned === null};
}

/* The vectors. A pool of 1,000 with the matcher's limit of 132, in a market at a price of 50. */

const USDC = 1_000_000n;
const MARK = 50_000_000n;
const position = value => ({contracts: value * USDC * POS_SCALE / MARK, mark: MARK});
/** 1,000 shares for 1,000 of equity, in atoms of 6 decimals. */
const pool = (value, equity = 1_000n * USDC, supply = 1_000n * USDC) => ({capital: equity, supply, ...position(value)});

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
    cases: cases.map(({name, state, order}) => ({name, ...state, shares: order.shares, minOut: order.minOut ?? 0n, flags: order.flags ?? 0,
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
