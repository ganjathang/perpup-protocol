// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What an instruction on a pool will give, from the accounts a page reads before its owner signs. The
// arithmetic is the Wrapper's, on BigInt.
//
// The Wrapper values a pool after Core's refresh of the pool portfolio. The portfolio given here has to
// be a refreshed one at the mark, as a simulation of that refresh returns it; a fee settlement in front
// of every instruction is computed here. Where Core refuses that refresh, the next steps take the portfolio as it
// is on chain.
import {values as releasedPolicy} from '../../g0003/sources/policy/commitment.mjs';
import {SIDE, isEmpty} from './core-accounts.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
const U64 = (1n << 64n) - 1n;
/** How long an armed movement limit of the released line counts; this line has none. */
export const RELEASED_ARMED_SECONDS = releasedPolicy().find(([name]) => name === 'ARMED_SECONDS')[1];
/** The scale of Core's price counters `kLong` and `kShort`, from `Percolator/Layout.lean` of the pinned Core. */
const K_SCALE = 10_000n;
/** Core's code for a refresh that it refuses because a loss is larger than the money. */
const CORE_INSUFFICIENT_MARGIN = 107;
const isZeroKey = key => /^1+$/.test(key);
const smaller = (a, b) => (a < b ? a : b);

/** `acceptZero`: a payment of nothing is taken. `takeFree`: what is free is taken; without it a redemption is
    in full or nothing. */
export const REDEEM_FLAGS = {acceptZero: 1, takeFree: 2};
export const REDEEM_EXIT_FEE_BPS = POLICY.LP_EXIT_FEE_BPS;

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

/** `mark` after one move to `price` of at most `bps` of itself. */
function toward(mark, price, bps) {
  const most = mark * bps / POLICY.BPS;
  return mark + (price > mark ? smaller(price - mark, most) : -smaller(mark - price, most));
}

/**
 * The mark that an instruction behind one crank in `slot` meets, where the crank brings `price`: Core's rule. A crank
 * moves once a slot, with positions open by at most `maxMoveBps` of the mark and by half of that in the slot right after
 * the last move; without positions it takes the price. A market that is not active keeps its mark.
 */
export function markAfterStep(market, price, slot) {
  if ((market.state !== undefined && market.state !== 'active') || slot <= market.lastOracleSlot) return market.markPrice;
  if (isEmpty(market)) return price;
  const half = slot === market.lastOracleSlot + 1n && market.maxMoveBps > 1n;
  return toward(market.markPrice, price, half ? market.maxMoveBps / 2n : market.maxMoveBps);
}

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
      if (mark * bps / POLICY.BPS === 0n) return null;
      mark = toward(mark, price, bps);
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
 * Shares, money, position and pending gain of a pool. `market` is `readMarket`'s answer, `portfolio`
 * `readPortfolio`'s, `dex` the DEX of the pool's release. Null when the market is malformed. Only `{waits}` when the market is resolved and
 * gains of others are still unclaimed. `price` is `readPrice`'s answer behind a look: `moves` is what the position gains
 * or loses up to it, and `worth` what the shares are paid from. Without it both are those of the mark.
 */
export function poolValues({pool, dex, shareSupply, market: found, portfolio, price}) {
  if (found.state === 'malformed') return null;
  const {market, own, claimed, waits} = afterClaim({pool, dex, market: found, portfolio});
  if (waits) return {waits};
  const capital = portfolio.capital + claimed + settledFees(pool, market, dex).toCapital;
  const equity = capital + portfolio.totalLockedMm;
  const margin = portfolio.totalIm;
  const value = positionValue(market, own);
  const reserve = poolReserve(market, value);
  const profit = own && market.state !== 'gone' ? own.posPnl : 0n;
  const moves = lookMoves(market, own, price);
  return {
    waits: null,
    total: shareSupply, capital, equity, margin,
    profit, moves, worth: worthAtLook({profit, moves}, equity),
    buffer: market.state === 'active' ? market.buffer : 0n,
    positioned: Boolean(own && own.side !== 0),
    value, reserve, available: freeQuote({capital, equity, margin, reserve}),
  };
}

const up = (a, b) => (a + b - 1n) / b;

/** The contracts that the units of a position are worth, as Core counts them. */
function heldContracts(market, own) {
  const [units, contracts] = own.side === SIDE.long ? [market.rawBasisLong, market.oiLong] : [market.rawBasisShort, market.oiShort];
  return units <= contracts ? own.rawBasis : up(own.rawBasis * contracts, units);
}

/** The value of the pool's position at the mark, as the Wrapper counts it: the contracts that its units are worth
    times the mark, each rounded up. 0 without a position. */
export function positionValue(market, own) {
  if (!own || own.side === SIDE.none || market.state === 'gone') return 0n;
  return up(heldContracts(market, own) * market.markPrice, POLICY.POS_SCALE);
}

/** The kind of a price record whose source is Pyth. */
const PYTH_KIND = 2;

/**
 * What the pool's position gains from the mark to the last look, or loses below zero, rounded up. 0 without a position,
 * for a Pyth price, which has no looks, and in a market that takes no price any more.
 */
export function lookMoves(market, own, price) {
  if (!own || own.side === SIDE.none || market.state !== 'active' || !price || price.kind === PYTH_KIND) return 0n;
  const rises = price.lookPrice >= market.markPrice;
  const way = scaled(heldContracts(market, own), rises ? price.lookPrice - market.markPrice : market.markPrice - price.lookPrice, POLICY.POS_SCALE);
  return (own.side === SIDE.long) === rises ? way : -way;
}

/** What shares are paid from in a pool with `equity`: a loss up to the look takes the unpaid gain first, and only the rest
    of it lowers the payment. A gain up to the look is not paid out. */
const worthAtLook = ({profit = 0n, moves = 0n}, equity) => max0(smaller(equity, equity + profit + moves));

/** `ceil(a x b / d)` as the program's word holds it: the largest one where it does not fit. */
const scaled = (a, b, d) => smaller(up(a * b, d), U64);

/** A value of the reserve rounded up, of `bps` of `count` contracts at the mark. */
const openPart = (count, mark, bps) => scaled(scaled(count, mark, POLICY.POS_SCALE), bps, POLICY.BPS);

/**
 * What a redemption leaves in the pool: a multiple of its own position's `value` and, while anything is open in an
 * active market, a multiple of the larger open side or of the market's ceiling per side, both at the mark, whichever
 * is larger, and never less than Core's least margin of a position with the fee of taking it over. Where the program's word would not hold the figure it takes the largest one, and nothing is free either way.
 */
export function poolReserve(market, value) {
  const own = scaled(value, POLICY.LP_RESERVE_POSITION_BPS, POLICY.BPS);
  if (market.state !== 'active') return own;
  const side = larger(market.oiLong, market.oiShort);
  if (side === 0n) return own;
  return [openPart(side, market.markPrice, POLICY.LP_RESERVE_OPEN_BPS),
    openPart(market.maxOi, market.markPrice, POLICY.LP_RESERVE_CEILING_BPS), POLICY.LP_RESERVE_LEAST].reduce(larger, own);
}

/** `Q`: what a redemption may take. The reserve stays, and so does what Core does not let a portfolio withdraw. */
export function freeQuote({capital, equity, margin, reserve}) {
  const free = margin > equity ? 0n : smaller(capital, equity - margin);
  return reserve > equity ? 0n : smaller(free, equity - reserve);
}

/** The price of a deposit: all that a share is worth, the unpaid gain, the buffer and a gain up to the look included. */
export const depositBase = ({equity, profit, buffer, moves = 0n}) => equity + profit + buffer + max0(moves);

/** Why a request that could be filled as signed waits for its owner or for a later look. */
export const LOOK_FAR = 'the price that the pool of the coin shows now is too far from the mark for anybody but the owner of the request: '
  + 'its owner can execute it now, anybody else once the mark has followed';

/**
 * Whether anybody but its owner may execute a request at this look: what the way from the mark to it costs the owner is at
 * most the exit fee's part of what the shares are priced from at the mark. A deposit pays for a gain of the pool up to the
 * look, a redemption for a loss that the unpaid gain does not cover.
 */
export function othersMayExecute(values, deposit) {
  const {equity, profit = 0n, buffer = 0n, moves = 0n} = values;
  return deposit ? max0(moves) * POLICY.BPS <= (equity + profit + buffer) * REDEEM_EXIT_FEE_BPS
    : max0(-moves - profit) * POLICY.BPS <= equity * REDEEM_EXIT_FEE_BPS;
}

/** What leaving at once with `minted` new shares, bought for `cost`, loses: the program's `exitLoss`. */
export function exitLoss(values, minted, cost) {
  const after = values.total + minted;
  const gross = minted * worthAtLook(values, smaller(values.equity + cost, U64)) / after;
  return cost - gross + up(gross * REDEEM_EXIT_FEE_BPS, POLICY.BPS);
}

/** The default slippage of a request, in basis points. */
export const SLIPPAGE_BPS = 300n;
/** How far below the payment shown the least payment of a redemption lies by default. The payment shown is already that of
    the worse of mark and look, so the way of the mark up to the look needs no room in it. */
export const PAYMENT_SLIPPAGE_BPS = 100n;

/**
 * The most a deposit may lose by leaving at once, as signed: `amount` times the slippage, whatever the pool is like
 * now. `neededBps` is the slippage that the pool of `values` needs, or null where the deposit cannot be filled for
 * another reason. A limit below it is not built. `minOut` is what the deposit mints now less the slippage, or null where
 * it mints nothing now: then the least has to be named.
 */
export function depositLimit(values, amount, slippageBps = SLIPPAGE_BPS) {
  const {minted, loss, returnReason} = depositOutcome(values, {amount, minOut: 0n});
  return {maxLoss: amount * slippageBps / POLICY.BPS, neededBps: returnReason ? null : up(loss * POLICY.BPS, amount), returnReason,
    minOut: returnReason ? null : up(minted * (POLICY.BPS - slippageBps), POLICY.BPS)};
}

/**
 * The limits that a redemption of `shares` signs at a slippage, at most 10,000 basis points. With `V` the payment for
 * all of them plus the unpaid gain that all of them give up, at the values now: the least payment is `V` less the
 * slippage, the largest unpaid gain given up is the slippage's part of `V`. What is free and the flags do not enter.
 * Without a slippage the defaults hold, and the least payment is also within `PAYMENT_SLIPPAGE_BPS` of the payment now.
 * `neededBps` is set where the pool already takes more gain than that.
 */
export function redemptionLimits(values, {shares}, slippageBps) {
  if (slippageBps === undefined) {
    const {pay, ...limits} = limitsAt(values, shares, SLIPPAGE_BPS);
    return {...limits, minOut: larger(limits.minOut, up(pay * (POLICY.BPS - PAYMENT_SLIPPAGE_BPS), POLICY.BPS))};
  }
  const {pay, ...limits} = limitsAt(values, shares, slippageBps);
  return limits;
}

function limitsAt(values, shares, slippageBps) {
  const {total} = values;
  const gross = shares * worthAtLook(values, values.equity) / total;
  const pay = gross - (shares === total ? 0n : up(gross * REDEEM_EXIT_FEE_BPS, POLICY.BPS));
  const forfeit = givenUp(values, shares).unpaidProfit;
  const worth = pay + forfeit;
  const maxForfeit = worth * slippageBps / POLICY.BPS;
  return {pay, minOut: up(worth * (POLICY.BPS - slippageBps), POLICY.BPS), maxForfeit,
    neededBps: forfeit > maxForfeit ? up(forfeit * POLICY.BPS, worth) : null};
}

/**
 * Shares minted and what they cost; zero shares where the deposit cannot be filled, for `returnReason`. Then its
 * holder's execution (`byOwner`) gives the whole amount back, and anybody else's is refused: the request `waits`.
 * It also waits where only the look is too far from the mark for others (`far`).
 * `loss` is what leaving at once would lose; `maxLoss` is the signed limit, without which there is none to apply.
 */
export function depositOutcome(values, {amount, minOut, maxLoss = U64, byOwner = false}) {
  const nothing = returnReason => ({minted: 0n, cost: 0n, returned: amount, returnReason, waits: !byOwner});
  const base = depositBase(values);
  const {total} = values;
  if (total === 0n || base === 0n) return nothing('pool has no shares or value');
  if (base > U64) return nothing('pool value is too large');
  const minted = amount * total / base;
  if (minted < minOut) return nothing('minimum missed');
  if (minted === 0n) return nothing('deposit buys no shares');
  if (minted > U64 - total) return nothing('too many shares');
  const cost = (minted * base + total - 1n) / total;
  const loss = exitLoss(values, minted, cost);
  if (loss > maxLoss) return {...nothing('leaving at once costs more than signed'), loss};
  const far = !othersMayExecute(values, true);
  return {minted, cost, returned: amount - cost, loss, far, waits: far && !byOwner};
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
 * What leaving with `shares` gives up the last shares leave unpaid gain or buffer without a holder.
 *
 * `extinguished` is what the step ends for good: `burned` of a redemption that is not returned.
 *
 * `keep` is a rest of shares that avoids it: a hundredth of the shares, rounded up, and at least one share
 * atom for every quote atom that stays without cash behind it (buffer and unpaid gain). A share then costs
 * a joiner at most one quote atom more than the cash behind it, so the joiner's rounding stays what it was.
 * Cash left in the pool does not count: it shrinks with the rest and leaves the price of a share as it is.
 * `held` caps the rest. Where it does, `capped` is true and the promise about the joiner's rounding does not
 * hold: a joiner's smallest step can then be larger.
 */
export function lastShares(values, extinguished, held) {
  const {total, profit, buffer} = values;
  if (buffer + profit === 0n || extinguished !== total) return null;
  const rest = larger((total + 99n) / 100n, buffer + profit);
  return {buffer, keep: smaller(held, rest), capped: rest > held};
}

/** The signed limits for a positive burn, rounded towards the holder's bounds. */
export function redemptionLimitsForBurn({shares, minOut, maxForfeit}, burned) {
  return {leastUsdcBaseUnits: up(minOut * burned, shares), mostUnpaidGainGivenUpUsdcBaseUnits: maxForfeit * burned / shares};
}

/** Why a redemption in full or nothing cannot be filled while not all of it is free. */
export const NOT_ALL_FREE = 'not all of it is free';
/** Why a pool that has money at the mark ends no share: its position has lost all of it at the price of the look. */
export const NOTHING_AT_LOOK = 'nothing is left at the price that the pool of the coin shows now';

/**
 * What an execution does with a redemption request of `shares`: `burned` shares end and `kept` go back to the
 * holder. `pay` is what arrives, `gross - fee`; the fee stays in the pool, and is nothing when the last share ends.
 * `givenUp` is what the burned shares leave behind. `minOut` and `maxForfeit` are meant for all `shares` and hold
 * for a part at the same rate. `maxForfeit` bounds the unpaid gain only.
 *
 * `returnReason` says why the request cannot be filled as signed. Then its holder's execution (`byOwner`) gives all
 * shares back (`returned`), and anybody else's is refused: the request `waits`. It also waits where only the look is too
 * far from the mark for others (`far`).
 */
export function redemptionOutcome(values, {shares, minOut, flags, maxForfeit, byOwner = false}) {
  const {total, equity, available} = values;
  const worth = worthAtLook(values, equity);
  const burned = equity === 0n ? shares : smaller(shares, available * total / equity);
  const partial = (flags & REDEEM_FLAGS.takeFree) === 0 && burned < shares;
  const paid = count => {
    const gross = count * worth / total;
    const fee = count === total ? 0n : up(gross * REDEEM_EXIT_FEE_BPS, POLICY.BPS);
    return {gross, fee, pay: gross - fee, givenUp: givenUp(values, count)};
  };
  const tested = partial ? shares : burned;
  const all = paid(tested);
  const missed = equity > 0n && worth === 0n ? NOTHING_AT_LOOK : redemptionReturnReason({burned: tested, pay: all.pay, unpaidProfit: all.givenUp.unpaidProfit}, {shares, minOut, flags, maxForfeit});
  const returnReason = missed ?? (partial ? NOT_ALL_FREE : null);
  const far = returnReason === null && !othersMayExecute(values, false);
  return {burned, kept: shares - burned, ...(partial ? paid(burned) : all), returned: returnReason !== null && byOwner, far,
    waits: (returnReason !== null || far) && !byOwner, ...(returnReason && {returnReason})};
}

function redemptionReturnReason({burned, pay, unpaidProfit}, {shares, minOut, flags, maxForfeit}) {
  if (burned === 0n) return 'nothing free';
  if (pay * shares < minOut * burned) return 'minimum missed';
  if (pay === 0n && (flags & REDEEM_FLAGS.acceptZero) === 0) return 'zero payment not accepted';
  if (unpaidProfit * shares > maxForfeit * burned) return 'unpaid gain exceeds the signed limit';
  return null;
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

/** Whether the price account's publication is recent by its time and its signed slot. The released line, which
    gives its `mintRef`, also asks for the reference's current round and no armed movement limit. */
export function isEvidenceUsable({price, mintRef}, {slot, now}) {
  if (mintRef && (!price.digest.equals(mintRef.digest) || price.publishTime !== mintRef.time)) return false;
  const time = price.publishTime;
  const recent = isLater(time, now) ? time - now <= POLICY.EVIDENCE_MAX_FUTURE_SECONDS : now - time <= POLICY.EVIDENCE_MAX_AGE_SECONDS;
  const signed = price.signedSlot <= slot && slot - price.signedSlot <= POLICY.EVIDENCE_MAX_AGE_SLOTS;
  const armed = mintRef?.armed === 1 && !isLater(mintRef.armedAt, now) && now - mintRef.armedAt < RELEASED_ARMED_SECONDS;
  return recent && signed && !armed;
}

/** What is missing when the price account cannot be used. */
function publication(mintRef, {now}) {
  const armed = mintRef?.armed === 1 && !isLater(mintRef.armedAt, now) && now - mintRef.armedAt < RELEASED_ARMED_SECONDS;
  return armed ? needs('the end of the armed movement limit, then a current price publication', 'time, then anyone with a current price update')
    : needs('a current price publication', 'anyone with a current price update');
}
