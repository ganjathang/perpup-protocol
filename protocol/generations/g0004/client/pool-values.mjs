// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What an instruction on a pool will give, from the accounts a page reads before its owner signs. The
// arithmetic is the Wrapper's, on BigInt.
//
// The Wrapper values a pool after Core's refresh of the pool portfolio. The portfolio given here has to
// be a refreshed one at the mark, as a simulation of that refresh returns it; a fee settlement in front
// of every instruction is computed here. Where Core refuses that refresh, the next steps take the portfolio as it
// is on chain.
import {SIDE, isEmpty} from './core-accounts.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
const U64 = (1n << 64n) - 1n;
/** The scale of Core's price counters `kLong` and `kShort`, from `Percolator/Layout.lean` of the pinned Core. */
const K_SCALE = 10_000n;
/** Core's code for a refresh that it refuses because a loss is larger than the money. */
const CORE_INSUFFICIENT_MARGIN = 107;
const isZeroKey = key => /^1+$/.test(key);
const smaller = (a, b) => (a < b ? a : b);

export const REDEEM_FLAGS = {acceptZero: 1, noLock: 4};
/** Below this age of the market's last update a locked cohort can be settled. */
export const SETTLE_MAX_AGE_SLOTS = POLICY.LP_SETTLE_MAX_AGE_SLOTS;

/**
 * The market as the pool knows it. Core can close a market and another can be reserved at its address: an
 * instance with another DEX or id is gone for this pool, like a closed account. `dex` is the DEX of the pool's
 * release, which every function on a pool needs.
 */
export function asFound({pool, dex}, market) {
  if (market.state === 'gone' || market.state === 'malformed') return market;
  if (dex === undefined && market.dex !== undefined) throw new TypeError('the inputs of a pool need `dex`, the DEX of its release');
  return market.dex === dex && market.marketId === pool.marketId ? market : {state: 'gone'};
}

/** What the fee settlement moves: the pool's part of the reward with its carry, the treasury's part, and
    the market's buffer once the market is resolved. A market that is not the pool's pays nothing; `dex` is the
    DEX of the pool's release. */
export function settledFees(pool, found, dex) {
  const market = asFound({pool, dex}, found);
  if (market.state === 'gone') return {toCapital: 0n, treasury: 0n, buffer: 0n, carry: pool.feeCarry};
  const share = market.rewardAccrued * POLICY.LP_FEE_SHARE_BPS + pool.feeCarry;
  const toPool = share / POLICY.BPS;
  const buffer = market.state === 'resolved' ? market.buffer : 0n;
  return {toCapital: toPool + buffer, treasury: market.rewardAccrued - toPool, buffer, carry: share % POLICY.BPS};
}

const max0 = a => (a < 0n ? 0n : a);
const larger = (a, b) => (a > b ? a : b);

/** What an instruction on a pool waits for: the code the program refuses with today, why, the step that the
    chain takes now (or null), and in `needs` what that step or the next one requires and who can supply it. */
const waiting = (code, reason, send, needs) => ({code, reason, send, ...(needs && {needs})});
const needs = (what, from) => ({what, from});

/**
 * How many cranks the mark still needs to reach `price`, as `{least, most}`. With positions open Core moves the
 * mark by at most `maxMoveBps` of itself at a time, and by half of that in the slot right after the last move:
 * `least` with a slot between the cranks, `most` with a crank in every slot (null when half a step is nothing).
 * Null when the mark cannot move that far, and for a market that is not active: its mark takes no price.
 */
export function markSteps(market, price) {
  if (market.state !== undefined && market.state !== 'active') return null;
  if (isEmpty(market)) {
    const steps = market.markPrice === price ? 0 : 1;
    return {least: steps, most: steps};
  }
  const count = bps => {
    let mark = market.markPrice;
    for (let steps = 0; steps <= 20_000; steps++) {
      if (mark === price) return steps;
      const most = mark * bps / POLICY.BPS;
      if (most === 0n) return null;
      mark += price > mark ? smaller(price - mark, most) : -smaller(mark - price, most);
    }
    return null;
  };
  const least = count(market.maxMoveBps);
  return least === null ? null : {least, most: count(market.maxMoveBps > 1n ? market.maxMoveBps / 2n : market.maxMoveBps)};
}

/**
 * The market as the pool's next instruction finds it. In a resolved market the Wrapper first sends the
 * pool's own claim to Core; the last claim of a market hands what is left on to the insurance or the
 * reward pot. `claimed` is what the claim adds to the pool's capital. While another portfolio's gain is
 * open, what the pool will get is not known: the answer is what has to happen first.
 */
export function afterClaim({pool, dex, market: found, portfolio}) {
  const market = asFound({pool, dex}, found);
  const own = portfolio.legs.find(leg => leg.market === pool.market);
  if (market.state !== 'resolved') return {market, own, claimed: 0n, waits: null};
  const gain = own ? own.posPnl : 0n;
  if (market.totalPosPnl > gain) {
    return {market, own, claimed: 0n, waits: waiting(1412, 'gains of other portfolios in the market are not claimed yet', 'claimResolved',
      needs('the portfolios whose gain is open', 'anyone'))};
  }
  if (!own) return {market, own, claimed: 0n, waits: null};
  const claimed = market.resolvedDen === 0n ? 0n : gain * market.resolvedNum / market.resolvedDen;
  const left = market.realizedPool - claimed;
  const insured = !isZeroKey(market.insuranceAuth);
  const loose = isZeroKey(market.bufferAuth) ? market.buffer : 0n;
  const orphan = insured ? 0n : market.insurance;
  const looseIn = insured && isZeroKey(market.rewardRecipient) ? loose : 0n;
  return {
    market: {
      ...market, realizedPool: 0n, totalPosPnl: 0n, buffer: market.buffer - loose, insurance: market.insurance - orphan + (insured ? left + looseIn : 0n),
      rewardAccrued: market.rewardAccrued + (insured ? 0n : left) + loose - looseIn + orphan,
    },
    own: undefined, claimed, waits: null,
  };
}

/**
 * Shares, money and pending gain of a pool. `market` is `readMarket`'s answer, `portfolio`
 * `readPortfolio`'s, `dex` the DEX of the pool's release. Null when the market is malformed. Only `{waits}` when the market is resolved and
 * gains of others are still unclaimed.
 */
export function poolValues({pool, dex, shareSupply, market: found, portfolio}) {
  if (found.state === 'malformed') return null;
  const {market, own, claimed, waits} = afterClaim({pool, dex, market: found, portfolio});
  if (waits) return {waits};
  const capital = portfolio.capital + claimed + settledFees(pool, market, dex).toCapital;
  const equity = capital + portfolio.totalLockedMm;
  const margin = portfolio.totalIm;
  return {
    waits: null,
    ordinary: shareSupply, locked: pool.lockedShares, total: shareSupply + pool.lockedShares, capital, equity, margin,
    profit: own && market.state !== 'gone' ? own.posPnl : 0n,
    buffer: market.state === 'active' ? market.buffer : 0n,
    positioned: Boolean(own && own.side !== 0),
    available: margin > equity / POLICY.LP_RESERVE_MULT ? 0n : smaller(capital, equity - POLICY.LP_RESERVE_MULT * margin),
  };
}

/** The price of a deposit: all that a share is worth, the unpaid gain and the buffer included. */
export const depositBase = ({equity, profit, buffer}) => equity + profit + buffer;

/** Shares minted and what they cost; zero shares when the whole amount goes back. */
export function depositOutcome(values, {amount, minOut}) {
  const nothing = {minted: 0n, cost: 0n, returned: amount};
  const base = depositBase(values);
  const {total, profit} = values;
  if (base > U64 || total === 0n || base === 0n) return nothing;
  if (profit > base / (POLICY.BPS / POLICY.LP_DEPOSIT_PENDING_BPS)) return nothing;
  const minted = amount * total / base;
  if (minted === 0n || minted < minOut || minted > U64 - total) return nothing;
  const cost = (minted * base + total - 1n) / total;
  return {minted, cost, returned: amount - cost};
}

/**
 * What leaving with `shares` gives up, in two figures: the part of the pool's gain that is not paid yet,
 * and the part of the market's buffer, which the pool only gets when the market is resolved. Both stay
 * with the pool. The first is the number the program bounds, which saturates at 64 bits.
 */
export function givenUp({total, equity, profit, buffer}, shares) {
  const cash = shares * equity / total;
  return {
    unpaidProfit: shares * smaller(equity + profit, U64) / total - cash,
    buffer: shares * (equity + profit + buffer) / total - shares * (equity + profit) / total,
  };
}

/**
 * A warning for the step that extinguishes the last shares of a running market while its buffer remains:
 * nobody would hold the buffer any more, and after the resolution it goes to the treasury. Null otherwise.
 * It refuses nothing: leaving in full stays the holder's choice.
 *
 * `extinguished` is what the step ends for good: `paid` of a redemption that is not returned, or the locked
 * shares of a settlement. Shares that a redemption locks still hold their part, so a redemption that pays a
 * part and locks the rest gives no warning.
 *
 * `keep` is a rest of shares that avoids it: a hundredth of the shares, rounded up, and at least one share
 * atom for every quote atom that stays without cash behind it (buffer and unpaid gain). A share then costs
 * a joiner at most one quote atom more than the cash behind it, so the joiner's rounding stays what it was.
 * Cash left in the pool does not count: it shrinks with the rest and leaves the price of a share as it is.
 * `held` caps the rest. Where it does, `capped` is true and the promise about the joiner's rounding does not
 * hold: such a rest keeps the buffer, and a joiner's smallest step can then be larger.
 */
export function lastShares(values, extinguished, held) {
  const {total, profit, buffer} = values;
  if (buffer === 0n || extinguished !== total) return null;
  const rest = larger((total + 99n) / 100n, buffer + profit);
  return {buffer, keep: smaller(held, rest), capped: rest > held};
}

/**
 * Shares paid out and locked, the payment, and what the paid shares give up. `returned` says that all
 * shares come back unchanged; the other numbers then say what was refused. `maxForfeit` bounds the unpaid
 * gain only.
 */
export function redemptionOutcome(values, {shares, minOut, flags, maxForfeit}) {
  const {ordinary, total, equity, available} = values;
  const cover = equity === 0n || ordinary * equity <= available * total;
  const paid = cover ? shares : smaller(shares, shares * available * total / (ordinary * equity));
  const pay = paid * equity / total;
  const gone = givenUp(values, paid);
  const lock = shares - paid;
  const returned = pay < minOut || (pay === 0n && (flags & REDEEM_FLAGS.acceptZero) === 0) || gone.unpaidProfit > maxForfeit
    || (lock !== 0n && (flags & REDEEM_FLAGS.noLock) !== 0);
  return {paid, pay, givenUp: gone, lock, returned};
}

/**
 * What `RedeemResolved` does with `shares` of a holder who has `held`: its payment, the holder's part of
 * all that is there, or what refuses it. `clock` (`slot` and unix time `now`) is required: it tells what a
 * market that is not resolved yet takes next.
 */
export function resolvedRedemption(inputs, clock, shares, {minOut = 0n, flags = 0, held = inputs.shareSupply} = {}) {
  if (typeof clock?.slot !== 'bigint') throw new TypeError('resolvedRedemption needs `clock`, {slot, now}, before the shares');
  const {pool} = inputs;
  const market = asFound(inputs, inputs.market);
  if (flags !== 0 && flags !== REDEEM_FLAGS.acceptZero) return {waits: waiting(1403, 'this instruction takes no other flag than the accepted zero', null)};
  if (shares === 0n || shares > held) return {waits: waiting(1431, 'the holder does not have that many shares', null)};
  if (market.state === 'malformed') return {waits: waiting(1407, 'the market account cannot be read', null)};
  if (market.state === 'active') {
    if (isOverdue(market, clock)) return {waits: overdue(1407)};
    return {waits: unhealthy(1407, inputs, market) ?? waiting(1407, 'the market is not resolved', 'requestRedeem')};
  }
  if (market.state === 'windDown') return {waits: windingDown(1407, inputs, market)};
  if (pool.lockedShares !== 0n) {
    const first = settlement(inputs, clock).waits;
    return {waits: waiting(1415, 'locked shares are settled first', first ? first.send : 'settleLocked', first?.needs)};
  }
  const values = poolValues(inputs);
  if (values.waits) return {waits: values.waits};
  const pay = shares * values.equity / values.total;
  // The program takes a payment of nothing only with exactly this flag byte.
  if (pay === 0n && flags !== REDEEM_FLAGS.acceptZero) {
    return {waits: waiting(1446, 'these shares get nothing, which has to be accepted', null, needs('a signature that accepts nothing', 'the holder'))};
  }
  if (pay < minOut) return {waits: waiting(1430, 'the payment is below the signed minimum', null, needs('a signature with a lower minimum', 'the holder'))};
  return {waits: null, pay};
}

/** The payment of the locked cohort from these values, or the code that refuses it for one of them. */
export function cohortPayment({locked, total, equity, profit, available}) {
  if (locked === 0n) return {code: 1441, payment: null};
  const payment = locked * equity / total;
  if (locked * profit / total > 0n) return {code: 1442, payment};
  return {code: payment > available ? 1443 : null, payment};
}

/** Core lets anyone start the wind-down of this Active market now. */
const isOverdue = (market, {slot}) => max0(slot - market.lastOracleSlot) > market.maxStaleness;
const overdue = code => waiting(code, 'the market has had no price for too long', 'startWindDown');
/**
 * Whether Core refuses to refresh the pool's portfolio and closes its position instead. The condition is Core's
 * own (pin be0d1cf1): `closeBroken` in `Percolator/Core/Impl/PortfolioWalk.lean` goes on only when the debts are
 * larger than the free money, and `settle` in `Impl/Settle.lean` takes a loss from the unpaid gain, then from the
 * money locked for the position. The pool trades in one market, so its free money is its capital. A portfolio
 * with positions in several markets cannot be judged from one market: the answer is then false. It is false as
 * well where Core does not take the position: the portfolio of another DEX, the leg of another market id
 * (`PortfolioWalk.lean`), or an active market without a mark (`young` in `Impl/Portfolio.lean`).
 */
function isBroke({pool, dex}, market, {dex: of, capital, legs}) {
  const [leg] = legs;
  if (of !== dex || legs.length !== 1 || leg.market !== pool.market || leg.marketId !== market.marketId || leg.side === SIDE.none) return false;
  if (market.state === 'active' && market.markPrice === 0n) return false;
  const k = leg.side === SIDE.long ? market.kLong : market.kShort;
  if (leg.entryK <= k) return false;
  const scale = POLICY.POS_SCALE * K_SCALE;
  const lost = smaller(U64, (leg.rawBasis * (leg.entryK - k) + scale - 1n) / scale);
  return lost > leg.posPnl + leg.lockedMm + capital;
}

/**
 * The step for a pool whose portfolio Core does not refresh, or null when it refreshes it. The fee settlement
 * credits the pool's capital without a refresh, in an active market and in one that winds down, so it comes first
 * where that is enough. Otherwise Core closes the position, in a market that winds down or has a young price.
 */
function unhealthy(code, inputs, market) {
  const {pool, dex, portfolio} = inputs;
  if (!isBroke(inputs, market, portfolio)) return null;
  const credited = {...portfolio, capital: portfolio.capital + settledFees(pool, market, dex).toCapital};
  if (!isBroke(inputs, market, credited)) {
    return waiting(code, 'the pool cannot pay its loss until its fees are settled', 'settleFees',
      needs("the Wrapper's SettleFees (opcode 9) on the pool", 'anyone'));
  }
  return waiting(code, 'the pool cannot pay its loss, so its portfolio cannot be refreshed', 'liquidate',
    needs("Core's liquidate (opcode 12) on the pool's portfolio, with the DEX and the market", 'anyone'));
}

/** A market that winds down resolves once nobody holds anything in it. */
function windingDown(code, inputs, market) {
  if (isEmpty(market)) return waiting(code, 'the market is winding down and not resolved yet', 'resolve');
  return unhealthy(code, inputs, market) ?? waiting(code, 'positions are still open', 'clearPosition',
    needs("the portfolios that hold a position, each refreshed first; Core's liquidate closes one that cannot be refreshed", 'anyone'));
}

const isLater = (a, b) => a > b;

/** Whether the price account shows the current round of the reference, recent by its time and its signed
    slot, with no movement limit armed. */
export function isEvidenceUsable({price, mintRef}, {slot, now}) {
  if (!price.digest.equals(mintRef.digest) || price.publishTime !== mintRef.time) return false;
  const time = price.publishTime;
  const recent = isLater(time, now) ? time - now <= POLICY.EVIDENCE_MAX_FUTURE_SECONDS : now - time <= POLICY.EVIDENCE_MAX_AGE_SECONDS;
  const signed = price.signedSlot <= slot && slot - price.signedSlot <= POLICY.EVIDENCE_MAX_AGE_SLOTS;
  const armed = mintRef.armed === 1 && !isLater(mintRef.armedAt, now) && now - mintRef.armedAt < POLICY.ARMED_SECONDS;
  return recent && signed && !armed;
}

/** What is missing when the price account cannot be used. */
function publication(mintRef, {now}) {
  const armed = mintRef?.armed === 1 && !isLater(mintRef.armedAt, now) && now - mintRef.armedAt < POLICY.ARMED_SECONDS;
  return armed ? needs('the end of the armed movement limit, then a current price publication', 'time, then anyone with a current price update')
    : needs('a current price publication', 'anyone with a current price update');
}

/**
 * What `SettleLocked` does at `clock` (`slot` and unix time `now`): what it waits for, or its payment and
 * what the cohort gives up of the unpaid gain and the buffer. With an open position `inputs` needs the
 * price account and the mint reference (`readPrice`, `readReference`).
 */
export function settlement(inputs, clock) {
  const {pool, portfolio, price, mintRef} = inputs;
  const market = asFound(inputs, inputs.market);
  if (pool.lockedShares === 0n) return {waits: waiting(1441, 'no shares are locked', null)};
  if (market.state === 'malformed') return {waits: waiting(1407, 'the market account cannot be read', null)};
  if (market.state === 'windDown') return {waits: windingDown(1413, inputs, market)};
  if (market.state === 'active') {
    if (isOverdue(market, clock)) return {waits: overdue(1413)};
    const usable = Boolean(price && mintRef) && isEvidenceUsable({price, mintRef}, clock);
    // The mark takes a price once in a slot, and only one that can be shown now.
    const crank = (code, reason, more) => {
      if (!usable) return waiting(code, reason, null, publication(mintRef, clock));
      if (clock.slot <= market.lastOracleSlot) return waiting(code, reason, null, needs('the next slot', 'time'));
      return {...waiting(code, reason, 'crank', needs('the price recorded by the Adapter in the same slot as the crank', 'anyone')), ...more};
    };
    // What the Wrapper asks of the market before it has Core refresh the pool.
    const early = () => {
      if (max0(clock.slot - market.lastOracleSlot) > SETTLE_MAX_AGE_SLOTS) return crank(1471, 'the price of the market is too old');
      if (!portfolio.legs.some(leg => leg.market === pool.market && leg.side !== 0)) return null;
      if (!usable) return waiting(1433, 'the pool holds a position and there is no recent price for it', null, publication(mintRef, clock));
      if (market.markPrice === price.price) return null;
      const steps = markSteps(market, price.price);
      const about = steps === null ? '' : `, about ${steps.least} to ${steps.most ?? 'more'} price steps from here`;
      return crank(1418, `valuations wait until the mark has reached the price${about}`, {steps});
    };
    const waits = early();
    const stuck = unhealthy(waits ? waits.code : CORE_INSUFFICIENT_MARGIN, inputs, market);
    if (stuck ?? waits) return {waits: stuck ?? waits};
  }
  const values = poolValues(inputs);
  if (values.waits) return {waits: values.waits};
  const {code, payment} = cohortPayment(values);
  if (code === 1442) {
    return {waits: waiting(code, 'the gain of the locked shares is not paid yet', 'refresh',
      needs('the losing positions, refreshed so that they pay it', 'anyone'))};
  }
  if (code === 1443) {
    return {waits: waiting(code, 'the free money of the pool does not cover the locked shares', null,
      needs('a trade that makes the position of the pool smaller', 'a trader'))};
  }
  return {waits: null, payment, givenUp: givenUp(values, values.locked)};
}

/** A holder's part of a settled cohort. */
export const lotPayment = ({start, lock}, {shares, payment}) => payment * (start + lock) / shares - payment * start / shares;
