// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Reference model of the curve's money. Every step takes a state and returns a new one, or a refusal by name.
// Amounts are BigInt base units.
import {KINDS, checkTerm} from './offer.mjs';

const BPS = 10_000n;
export const BUFFER_BPS = 80n;
/** Most of the curve's opening price that the pot may hold per issued share. It bounds what an entry adds to a purchase. */
export const POT_CAP_BPS = 2_000n;
export const U64_MAX = (1n << 64n) - 1n;
const QUOTE_MULT = 9n, SHARE_MULT = 2_000n;
/** The shares for one atom in a fair launch. */
export const FAIR_SHARES = 200n;

const min = (a, b) => (a < b ? a : b);
const up = (a, b) => (a + b - 1n) / b;
const refuse = refusal => ({ok: false, refusal});
const fits = (...values) => values.every(value => typeof value !== 'bigint' || (value >= 0n && value <= U64_MAX));
const inside = (value, bits) => value >= 0n && value < 1n << BigInt(bits);

/** Why `args` are not exactly these fields, each of its width in bits (0: a flag), or null. */
function refused(args, widths) {
  const names = Object.keys(widths);
  if (Object.keys(args).length !== names.length
    || !names.every(name => Object.hasOwn(args, name) && typeof args[name] === (widths[name] ? 'bigint' : 'boolean'))) return 'malformed';
  return names.every(name => !widths[name] || inside(args[name], widths[name])) ? null : 'overflow';
}

/** A step that looks at nothing before its arguments are the expected ones. */
const taking = (widths, apply) => (state, args = {}) => {
  const refusal = refused(args, widths);
  return refusal ? refuse(refusal) : apply(state, args);
};

export const virtualQuote = s => QUOTE_MULT * s.target + s.reserve;
export const issued = s => SHARE_MULT * s.target - s.virtualShares;
export const fullBuffer = s => s.target * BUFFER_BPS / BPS;
const fair = s => s.kind === KINDS.fair;
/** A fair launch keeps no pot. */
export const potCap = (s, shares = issued(s)) => (fair(s) ? 0n : shares * QUOTE_MULT * s.capBps / (SHARE_MULT * BPS));
/** What the fee escrow holds for somebody. The carry counts fifths already paid out in full units, not money. */
export const feesOwed = s => s.buffer + s.pot + s.pool + s.protocol + s.ownerless;

/** The opening price path: no reserve, no holders, bound to no release. */
const restart = s => Object.assign(s, {virtualShares: SHARE_MULT * s.target, reserve: 0n, phase: 'open', reopened: false, bound: 0n});

export function newCurve({target, curveFee, capBps = POT_CAP_BPS, epoch = 0n, head = 1n, kind = KINDS.curve}) {
  checkTerm('target', target);
  checkTerm('curveFee', curveFee);
  checkTerm('kind', kind);
  if (!inside(capBps, 16) || !inside(epoch, 16) || !inside(head, 64)) throw new RangeError('cap, epoch or head is out of range');
  return restart({target, curveFee, capBps, epoch, head, kind, overtaken: false, supply: 0n,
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

const PURCHASE = {net: 64, maxSpend: 64, minShares: 64, epoch: 16, release: 64};

export const purchase = taking(PURCHASE, (s, {net, maxSpend, minShares, epoch, release}) => {
  if (s.phase !== 'open' || s.reserve >= s.target) return refuse('buyPhase');
  if (epoch !== s.epoch) return refuse('buyEpoch');
  if (s.supply === 0n && s.overtaken) return refuse('overtaken');
  if (release !== (s.supply === 0n ? s.head : s.bound)) return refuse('buyRelease');
  if (s.supply === 0n && s.reserve !== 0n) return refuse('noHolders');
  const taken = min(net, s.target - s.reserve);
  if (taken === 0n) return refuse('buyZero');
  const minted = fair(s) ? taken * FAIR_SHARES : taken * s.virtualShares / (virtualQuote(s) + taken);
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
});

export const sale = taking({shares: 64, minTotal: 64, acceptZero: 0}, (s, {shares, minTotal, acceptZero}) => {
  if (s.phase !== 'open') return refuse('sellPhase');
  if (shares === 0n || shares > s.supply) return refuse('sellShares');
  const last = shares === s.supply;
  const out = last ? s.reserve : fair(s) ? shares / FAIR_SHARES : shares * virtualQuote(s) / (s.virtualShares + shares);
  if (out > s.reserve) return refuse('ledger');
  const fee = out === 0n ? 0n : min(up(out * s.curveFee, BPS), out - 1n);
  const next = {...s};
  share(next, fee);
  const part = fair(s) ? 0n : last ? next.pot : next.pot * shares / issued(next);
  const total = out - fee + part;
  if (total === 0n && !acceptZero) return refuse('sellZero');
  if (total < minTotal) return refuse('sellMinimum');
  Object.assign(next, {pot: next.pot - part, reserve: next.reserve - out, virtualShares: next.virtualShares + shares,
    supply: next.supply - shares, reserveEscrow: next.reserveEscrow - out, feeEscrow: next.feeEscrow + fee - part});
  // The cap applies once the shares have left, to what stays.
  if (last) { restart(next); capPot(next); retire(next); }
  else capPot(next);
  return done(next, {out, fee, part, total});
});

/** Pays the protocol's part, ownerless money and whatever was sent without a purchase. */
export const sweep = taking({}, s => {
  const reserveSurplus = s.reserveEscrow - s.reserve;
  const feeSurplus = s.feeEscrow - feesOwed(s);
  if (reserveSurplus < 0n || feeSurplus < 0n) return refuse('ledger');
  const next = {...s, protocol: 0n, ownerless: 0n, reserveEscrow: s.reserve, feeEscrow: s.buffer + s.pot + s.pool};
  return done(next, {protocol: s.protocol, ownerless: s.ownerless, donations: reserveSurplus + feeSurplus,
    total: s.protocol + s.ownerless + reserveSurplus + feeSurplus});
});

export const reset = taking({}, s => {
  if (s.phase !== 'open') return refuse('resetPhase');
  if (s.supply !== 0n) return refuse('resetSupply');
  const next = {...s, ownerless: s.ownerless + s.reserve + s.pot, feeEscrow: s.feeEscrow + s.reserve,
    reserveEscrow: s.reserveEscrow - s.reserve, pot: 0n};
  restart(next);
  retire(next);
  return done(next);
});

/** A later release becomes the head. */
export const newRelease = taking({}, s => done({...s, head: s.head + 1n}));

/** Another opening takes the slot from a curve that is bound to an older release. */
export const takeover = taking({}, s => {
  if (s.overtaken || s.bound === 0n || s.bound >= s.head || s.phase === 'graduated') return refuse('notOvertakable');
  return done({...s, overtaken: true});
});

export const burn = taking({shares: 64}, (s, {shares}) => {
  if (shares === 0n || shares > s.supply) return refuse('burnShares');
  return done({...s, supply: s.supply - shares});
});

/** The end of the pause after the first filling; the model has no clock. */
export const reopen = taking({}, s => {
  if (s.phase !== 'frozen') return refuse('notFrozen');
  return done({...s, phase: 'open', reopened: true});
});

export const donate = taking({reserve: 64, fees: 64}, (s, {reserve, fees}) =>
  done({...s, reserveEscrow: s.reserveEscrow + reserve, feeEscrow: s.feeEscrow + fees}));

/** Handover and its finalisation: the reserve and the LPs' part leave for the two receivers. */
export const handover = taking({}, s => {
  if (s.phase === 'graduated' || s.reserve !== s.target) return refuse('notFull');
  if (s.supply < s.target) return refuse('supplyBelowTarget');
  const lps = s.pot + s.pool;
  // Behind a fair launch the fees add at most the fee rate of the target; the rest goes to the buffer receiver.
  const limit = fair(s) ? s.target * s.curveFee / BPS : lps;
  const extra = min(min(lps, limit), s.supply - s.target);
  const capital = s.target + extra;
  const buffer = s.buffer + lps - extra;
  const next = {...s, phase: 'graduated', reserve: 0n, buffer: 0n, pot: 0n, pool: 0n,
    reserveEscrow: s.reserveEscrow - s.target, feeEscrow: s.feeEscrow - s.buffer - lps};
  return done(next, {capital, toBuffer: buffer, total: capital + buffer});
});

export const STEPS = {purchase, sale, sweep, reset, newRelease, takeover, burn, reopen, donate, handover};
