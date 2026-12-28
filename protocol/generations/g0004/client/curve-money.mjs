// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Reference model of the curve's money. Every step takes a state and returns a new one, or a refusal by name.
// Amounts are BigInt base units.
import {checkTerm} from './offer.mjs';

const BPS = 10_000n;
export const BUFFER_BPS = 80n;
/** Most of the curve's opening price that the pot may hold per issued share. Working value. */
export const POT_CAP_BPS = 2_000n;
export const U64_MAX = (1n << 64n) - 1n;
const QUOTE_MULT = 19n, SHARE_MULT = 4_000n;

const min = (a, b) => (a < b ? a : b);
const up = (a, b) => (a + b - 1n) / b;
const refuse = refusal => ({ok: false, refusal});
const fits = (...values) => values.every(value => typeof value !== 'bigint' || (value >= 0n && value <= U64_MAX));

export const virtualQuote = s => QUOTE_MULT * s.target + s.reserve;
export const issued = s => SHARE_MULT * s.target - s.virtualShares;
export const fullBuffer = s => s.target * BUFFER_BPS / BPS;
export const potCap = (s, shares = issued(s)) => shares * QUOTE_MULT * s.capBps / (SHARE_MULT * BPS);
/** What the fee escrow holds for somebody. The carry counts fifths already paid out in full units, not money. */
export const feesOwed = s => s.buffer + s.pot + s.pool + s.protocol + s.ownerless;

/** The opening price path: no reserve, no holders, bound to no release. */
const restart = s => Object.assign(s, {virtualShares: SHARE_MULT * s.target, reserve: 0n, phase: 'open', reopened: false, bound: 0n});

export function newCurve({target, curveFee, capBps = POT_CAP_BPS, epoch = 0n, head = 1n}) {
  checkTerm('target', target);
  checkTerm('curveFee', curveFee);
  return restart({target, curveFee, capBps, epoch, resetNonce: 0n, head, overtaken: false, supply: 0n,
    buffer: 0n, pot: 0n, pool: 0n, protocol: 0n, carry: 0n, ownerless: 0n, reserveEscrow: 0n, feeEscrow: 0n});
}

/** A fifth to the protocol, the rest to the pot. */
function share(s, amount) {
  const sum = s.carry + amount;
  s.protocol += sum / 5n;
  s.carry = sum % 5n;
  s.pot += amount - sum / 5n;
}

function capPot(s) {
  const excess = s.pot - potCap(s);
  if (excess > 0n) { s.pot -= excess; s.pool += excess; }
}

/** An overtaken curve without holders never starts again: what waited for holders is ownerless. */
function retire(s) {
  if (!s.overtaken) return;
  s.ownerless += s.buffer + s.pool;
  s.buffer = 0n;
  s.pool = 0n;
}

/** Every value of the new state and of the result fits 64 bits, before anything moves. */
const done = (state, amounts = {}) => (fits(...Object.values(state), ...Object.values(amounts)) ? {ok: true, state, ...amounts} : refuse('overflow'));

export function purchase(s, {net, maxSpend, minShares, epoch, resetNonce, release}) {
  if (!fits(net, maxSpend, minShares)) return refuse('overflow');
  if (s.phase !== 'open' || s.reserve >= s.target) return refuse('buyPhase');
  if (epoch !== s.epoch) return refuse('buyEpoch');
  if (resetNonce !== s.resetNonce) return refuse('buyNonce');
  if (s.supply === 0n && s.overtaken) return refuse('overtaken');
  if (release !== (s.supply === 0n ? s.head : s.bound)) return refuse('buyRelease');
  if (s.supply === 0n && s.reserve !== 0n) return refuse('noHolders');
  const taken = min(net, s.target - s.reserve);
  if (taken === 0n) return refuse('buyZero');
  const minted = taken * s.virtualShares / (virtualQuote(s) + taken);
  if (minted === 0n || minted >= s.virtualShares || minted < minShares) return refuse('buyShares');
  const fee = up(taken * s.curveFee, BPS);
  const before = issued(s);
  const entry = before === 0n ? 0n : up(s.pot * minted, before);
  const total = taken + fee + entry;
  if (total > maxSpend) return refuse('maxSpend');

  const next = {...s, bound: release, reserve: s.reserve + taken, virtualShares: s.virtualShares - minted, supply: s.supply + minted,
    reserveEscrow: s.reserveEscrow + taken, feeEscrow: s.feeEscrow + fee + entry, pot: s.pot + entry};
  const need = next.reserve * BUFFER_BPS / BPS - next.buffer;
  const toBuffer = need > 0n ? min(fee, need) : 0n;
  next.buffer += toBuffer;
  share(next, fee - toBuffer);
  capPot(next);
  if (next.reserve === next.target && !next.reopened) next.phase = 'frozen';
  return done(next, {net: taken, fee, entry, total, minted});
}

export function sale(s, {shares, minTotal, acceptZero = false}) {
  if (!fits(shares, minTotal)) return refuse('overflow');
  if (s.phase !== 'open') return refuse('sellPhase');
  if (shares === 0n || shares > s.supply) return refuse('sellShares');
  const last = shares === s.supply;
  const out = last ? s.reserve : shares * virtualQuote(s) / (s.virtualShares + shares);
  if (out > s.reserve) return refuse('ledger');
  const fee = out === 0n ? 0n : min(up(out * s.curveFee, BPS), out - 1n);
  const next = {...s};
  share(next, fee);
  capPot(next);
  const part = last ? next.pot : next.pot * shares / issued(next);
  const total = out - fee + part;
  if (total === 0n && !acceptZero) return refuse('sellZero');
  if (total < minTotal) return refuse('sellMinimum');
  Object.assign(next, {pot: next.pot - part, reserve: next.reserve - out, virtualShares: next.virtualShares + shares,
    supply: next.supply - shares, reserveEscrow: next.reserveEscrow - out, feeEscrow: next.feeEscrow + fee - part});
  if (last) { restart(next); retire(next); }
  else capPot(next);
  return done(next, {out, fee, part, total});
}

/** Pays the protocol's part, ownerless money and whatever was sent without a purchase. */
export function sweep(s) {
  const reserveSurplus = s.reserveEscrow - s.reserve;
  const feeSurplus = s.feeEscrow - feesOwed(s);
  if (reserveSurplus < 0n || feeSurplus < 0n) return refuse('ledger');
  const next = {...s, protocol: 0n, ownerless: 0n, reserveEscrow: s.reserve, feeEscrow: s.buffer + s.pot + s.pool};
  return done(next, {protocol: s.protocol, ownerless: s.ownerless, donations: reserveSurplus + feeSurplus,
    total: s.protocol + s.ownerless + reserveSurplus + feeSurplus});
}

export function reset(s) {
  if (s.phase !== 'open') return refuse('resetPhase');
  if (s.supply !== 0n) return refuse('resetSupply');
  const next = {...s, ownerless: s.ownerless + s.reserve + s.pot, feeEscrow: s.feeEscrow + s.reserve,
    reserveEscrow: s.reserveEscrow - s.reserve, pot: 0n};
  restart(next);
  retire(next);
  return done(next);
}

/** A later release becomes the head. */
export const newRelease = s => done({...s, head: s.head + 1n});

/** Another opening takes the slot from a curve that is bound to an older release. */
export function takeover(s) {
  if (s.overtaken || s.bound === 0n || s.bound >= s.head || s.phase === 'graduated') return refuse('notOvertakable');
  return done({...s, overtaken: true});
}

export function burn(s, {shares}) {
  if (shares === 0n || shares > s.supply) return refuse('burnShares');
  return done({...s, supply: s.supply - shares});
}

/** The end of the pause after the first filling; the model has no clock. */
export function reopen(s) {
  if (s.phase !== 'frozen') return refuse('notFrozen');
  return done({...s, phase: 'open', reopened: true});
}

export function donate(s, {reserve = 0n, fees = 0n}) {
  return done({...s, reserveEscrow: s.reserveEscrow + reserve, feeEscrow: s.feeEscrow + fees});
}

/** Handover and its finalisation: the reserve and the LPs' part leave for the two receivers. */
export function handover(s) {
  if (s.phase === 'graduated' || s.reserve !== s.target) return refuse('notFull');
  if (s.supply < s.target) return refuse('supplyBelowTarget');
  const lps = s.pot + s.pool;
  const extra = min(lps, s.supply - s.target);
  const capital = s.target + extra;
  const buffer = s.buffer + lps - extra;
  const next = {...s, phase: 'graduated', reserve: 0n, buffer: 0n, pot: 0n, pool: 0n,
    reserveEscrow: s.reserveEscrow - s.target, feeEscrow: s.feeEscrow - s.buffer - lps};
  return done(next, {capital, toBuffer: buffer, total: capital + buffer});
}

export const STEPS = {purchase, sale, sweep, reset, newRelease, takeover, burn, reopen, donate, handover};
