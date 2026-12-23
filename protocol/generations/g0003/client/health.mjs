// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The health of a portfolio at the marks of all its markets, as Core finds it when every position is
// refreshed in one transaction with the takeover (Core operations 10 and 12, `settleAndRefreshLeg`). The keeper decides
// with it and the app shows it: nothing here needs more than the decoded accounts.
import {SIDE, isOpen} from './core-accounts.mjs';
import {marginsOf} from './evidence.mjs';
import {atMark} from './mark.mjs';

const BPS = 10_000n;
const MAX_U64 = 2n ** 64n - 1n;
const UNIT_SCALE = 10_000_000_000n; // a millionth of a lot, times the four further digits of an index
const least = (...all) => all.reduce((a, b) => (a < b ? a : b));

/** Index, open part and raw quantity of the side a leg is on. */
export const sideOf = ({side}, market) => (side === SIDE.long
  ? {index: market.kLong, open: market.oiLong, raw: market.rawLong} : {index: market.kShort, open: market.oiShort, raw: market.rawShort});

/** The result since the position was last settled: a gain rounded down, a loss away from zero. */
function resultOf(leg, market) {
  if (!isOpen(leg)) return 0n;
  const moved = leg.quantity * (sideOf(leg, market).index - leg.entryK);
  return moved >= 0n ? least(moved / UNIT_SCALE, MAX_U64) : -least((-moved + UNIT_SCALE - 1n) / UNIT_SCALE, MAX_U64);
}

/** Core counts profit that was not paid yet only while the market is active and its price is not stale. */
export const countsProfit = (market, slot) => market.state === 'active' && (slot > market.lastOracleSlot ? slot - market.lastOracleSlot : 0n) <= market.maxStaleness;

/** What of a leg cannot be settled: a position needs a market that is active or in wind-down, unpaid profit any readable one. */
const isUnreadable = (leg, market) => !market || (isOpen(leg) ? market.state !== 'active' && market.state !== 'windDown' : market.state === 'malformed' || (market.state === 'gone' && leg.profit > 0n));

/**
 * Whether Core pays `profit` out at a refresh. The market owes its winners `openProfit`, this one included:
 * what losers paid in has to back all of it, together with what the market's insurance may advance, which
 * is nothing in the markets of this release.
 */
function isPaidOut(profit, market) {
  const owed = market.openProfit;
  if (market.state !== 'active' || profit === 0n) return false;
  if (market.realizedProfit >= owed) return true;
  const limit = least(market.insurance + market.fronted, MAX_U64) * BigInt(market.maxFrontBps) / BPS;
  const advance = limit > market.fronted ? least(limit - market.fronted, market.insurance) : 0n;
  return market.realizedProfit + advance >= owed && profit <= owed;
}

/** The market after a loser paid this in: what the insurance advanced is repaid first. */
function paidIn(market, amount) {
  const repaid = least(amount, market.fronted);
  return {...market, fronted: market.fronted - repaid, insurance: market.insurance + repaid, realizedProfit: market.realizedProfit + amount - repaid};
}
/** The market after it paid a winner: what losers paid in goes first. */
function paidOut(market, amount) {
  const advanced = amount - least(amount, market.realizedProfit);
  return {...market, openProfit: market.openProfit - amount, realizedProfit: market.realizedProfit - amount + advanced, insurance: market.insurance - advanced, fronted: market.fronted + advanced};
}

/**
 * Settles one leg. A loss is paid from its own profit, then from free collateral, then from what is locked
 * for this leg alone. Profit that is backed becomes free collateral. Then the leg locks its maintenance
 * margin again, as far as the free collateral goes, or gives back what it no longer needs.
 */
function settleLeg(leg, market, free) {
  const result = resultOf(leg, market);
  const gain = result > 0n ? least(result, MAX_U64 - leg.profit, MAX_U64 - market.openProfit) : 0n;
  let due = result < 0n ? -result : 0n;
  const pay = from => { const part = least(due, from); due -= part; return from - part; };
  const earned = leg.profit + gain;
  const [profitLeft, freeLeft, lockedLeft] = [pay(earned), pay(free), pay(leg.lockedMm)];
  const settled = paidIn({...market, openProfit: market.openProfit + gain - (earned - profitLeft)}, free - freeLeft + leg.lockedMm - lockedLeft);
  const paid = isPaidOut(profitLeft, settled) ? profitLeft : 0n;
  const {open, raw} = sideOf(leg, market);
  const [maintenance, initial] = marginsOf(leg, market, open, raw);
  const capital = freeLeft + paid + lockedLeft;
  const locked = least(maintenance, capital);
  // Core clears a position when its open part, rounded down, is nothing; in wind-down it clears every one.
  const isDead = isOpen(leg) && (open < raw ? leg.quantity * open / raw : leg.quantity) === 0n;
  const isEnding = isOpen(leg) && market.state === 'windDown';
  return {free: capital - locked, market: paidOut(settled, paid), leg: {market: leg.market, side: leg.side, quantity: leg.quantity, result, paid, profit: profitLeft - paid, locked, maintenance, initial, missing: due, isDead, isEnding}};
}

/** `{portfolio, markets, leg}` after a refresh of the leg in the market `key`. */
export function refreshLeg(portfolio, markets, key) {
  const before = portfolio.legs.find(({market}) => market === key);
  const {free, market, leg} = settleLeg(before, markets.get(key), portfolio.capital);
  const after = {...before, entryK: isOpen(before) ? sideOf(before, market).index : before.entryK, profit: leg.profit, lockedMm: leg.locked, mm: leg.maintenance, im: leg.initial};
  const legs = portfolio.legs.flatMap(other => (other !== before ? [other] : isOpen(after) || after.profit > 0n ? [after] : []));
  return {portfolio: {...portfolio, capital: free, legs}, markets: new Map([...markets, [key, market]]), leg};
}

/** `{portfolio, markets, legs}` after the legs in the markets of `order` were refreshed in this order. */
export function settleInOrder(portfolio, markets, order) {
  const legs = [];
  let state = {portfolio, markets};
  for (const key of order) {
    const {leg, ...next} = refreshLeg(state.portfolio, state.markets, key);
    legs.push(leg);
    state = next;
  }
  return {...state, legs};
}

/**
 * An order in which every loss is paid, if there is one; otherwise one that pays as many as possible first.
 * It is searched, not guessed: a leg locks margin only as far as the free collateral goes, so a gain can be
 * worth more after a loss than before it. Of two orders of the same legs the one that leaves more free
 * collateral is never worse, so one per set of legs is kept: at most 256 for the eight legs of Core.
 */
function bestOrder(legs, markets, capital) {
  const reached = [{free: capital, order: []}];
  let most = reached[0];
  for (let set = 0; set < 2 ** legs.length; set++) {
    const from = reached[set];
    if (!from) continue;
    if (from.order.length > most.order.length) most = from;
    legs.forEach((leg, i) => {
      if (set & (1 << i)) return;
      const {free, leg: {missing}} = settleLeg(leg, markets.get(leg.market), from.free);
      const to = set | (1 << i);
      if (missing === 0n && (!reached[to] || free > reached[to].free)) reached[to] = {free, order: [...from.order, leg.market]};
    });
  }
  return [...most.order, ...legs.map(({market}) => market).filter(market => !most.order.includes(market))];
}

/** `{portfolio, markets, legs}` after every leg that can be refreshed was, in the best order. */
export function settleBest(portfolio, markets) {
  const held = portfolio.legs.filter(leg => (isOpen(leg) || leg.profit > 0n) && markets.get(leg.market).state !== 'resolved');
  return settleInOrder(portfolio, markets, bestOrder(held, markets, portfolio.capital));
}

/**
 * Whether Core's takeover (mode 1) accepts the position in `target` of a portfolio whose legs are settled, `target`
 * included; `probes` are markets marked as unable to pay, which give no equity. Upstream #366: the portfolio is
 * below maintenance, or the position alone is below half of its own. Upstream #338: a position that covers its own
 * margin is left while another one does not.
 */
export function takeoverRule({capital: free, legs}, markets, target, slot, probes = []) {
  const credited = leg => (countsProfit(markets.get(leg.market), slot) ? leg.profit : 0n);
  const open = legs.filter(isOpen);
  const equity = free + legs.filter(({market}) => !probes.includes(market)).reduce((total, leg) => total + leg.lockedMm + credited(leg), 0n);
  const isBelow = equity < open.reduce((total, leg) => total + leg.mm, 0n);
  const leg = legs.find(({market}) => market === target);
  const own = free + leg.lockedMm + leg.profit;
  const isShort = isBelow || own < leg.mm / 2n;
  const isCovered = isShort && own >= leg.mm
    && open.some(other => (probes.includes(other.market) ? other.mm > 0n : free + other.lockedMm + credited(other) < other.mm));
  return {isTakeable: isShort && !isCovered, isCovered, isBelow};
}

/** Up to this many positions and unpaid profits every order of the refreshes is tried; above it only the two usual ones. */
export const ALL_ORDERS_LEGS = 4;

/**
 * The orders in which anyone may refresh the legs in `keys` before a takeover in `target`: every leg at least
 * once, at most one of them twice, `target` last. The two usual ones come first: the others in the order given,
 * and the same with `target` refreshed before them as well. With three legs these are 8 orders, with four 42, and
 * the number grows faster than the factorial: above `ALL_ORDERS_LEGS` only the two usual ones are tried.
 */
export function ordersBefore(keys, target) {
  const last = [...keys.filter(key => key !== target), target];
  const found = [last, [target, ...last]];
  if (keys.length > ALL_ORDERS_LEGS) return found;
  const known = new Set(found.map(order => order.join()));
  const extend = order => {
    if (order.at(-1) === target && keys.every(key => order.includes(key)) && !known.has(order.join())) found.push(order);
    if (order.length <= keys.length) for (const key of keys) if (order.at(-1) !== key) extend([...order, key]);
  };
  extend([]);
  return found;
}

/**
 * Whether the position in `target` is in reach of a takeover in any order of the refreshes: the account is below
 * its maintenance margin, which no order changes while every loss is paid, or the position can be left with less
 * than half of its own. What is its own is least when the others lock all they can before it: then it is the
 * collateral of the account less the margins of the others, and at least what was locked for it and its profit,
 * less its loss. In reach is more than taken: upstream's #338 can still leave it.
 * `health` is `{equity, maintenance, free, legs}` as in `healthOf`.
 */
function isInReach({equity, maintenance, free, legs}, portfolio, target) {
  const [now, before] = [legs, portfolio.legs].map(all => all.find(({market}) => market === target));
  const sum = field => legs.reduce((total, leg) => total + leg[field], 0n);
  const most = (a, b) => (a > b ? a : b);
  const left = free + sum('locked') - (sum('maintenance') - now.maintenance);
  const own = most(most(left, 0n) + now.profit, before.lockedMm + before.profit + now.result);
  return equity < maintenance || own < now.maintenance / 2n;
}

/**
 * The refreshes after which Core accepts a takeover of the position in `target`, the one of `target` itself last
 * (the takeover does that one), or null when no order does it. `health` is that of `healthOf` for the same state.
 */
export function takeoverOrder(portfolio, markets, slot, target, health = healthOf(portfolio, markets, slot)) {
  if (!isOpen(portfolio.legs.find(({market}) => market === target)) || health.legs.length === 0) return null;
  const isPaid = health.legs.every(({missing}) => missing === 0n);
  if (isPaid && !isInReach(health, portfolio, target)) return null;
  return ordersBefore(health.legs.map(({market}) => market), target).find(order => {
    const state = settleInOrder(portfolio, markets, order);
    return state.legs.every(({missing}) => missing === 0n) && takeoverRule(state.portfolio, state.markets, target, slot).isTakeable;
  }) ?? null;
}

/** What Core pays for profit in a resolved market: the share that the losers' payments cover. */
const claimOf = ({market, profit}, {resolvedShare, resolvedOf}) => ({market, profit, paid: resolvedOf === 0n ? 0n : profit * resolvedShare / resolvedOf});

/**
 * `{status, equity, maintenance, initial, free, legs, claims, unread}` of a portfolio; `free` is the collateral no position has locked after the refreshes. `markets` holds decoded
 * markets by address. `status` is `flat`, also with profit still to be paid; `healthy`; `below` maintenance, or
 * with a position that can be taken over in some order of the refreshes because it is below half of its own, every position able to pay its loss; `insolvent` when in every order of the refreshes one cannot, which
 * refuses the takeover of that one also while the equity is positive, because the margin locked for
 * another market never pays; or `unknown` when a market in `unread` is not readable.
 *
 * `legs` holds every position and every unpaid profit in the order in which they have to be refreshed: in
 * another order Core can refuse with 107. Profit in a resolved market is not among them: it counts for
 * nothing until it is claimed (Core operation 17), and `claims` names it with what the claim pays.
 * `paid` is the profit that this refresh pays out; anyone may send it. The takeover comes last, whatever
 * the place of its own market in the order.
 */
export function healthOf(portfolio, markets, slot) {
  const unread = portfolio.legs.filter(leg => isUnreadable(leg, markets.get(leg.market))).map(({market}) => market);
  if (unread.length) return {status: 'unknown', equity: null, maintenance: null, initial: null, free: null, legs: [], claims: [], unread};
  const claims = portfolio.legs.filter(leg => leg.profit > 0n && markets.get(leg.market).state === 'resolved').map(leg => claimOf(leg, markets.get(leg.market)));
  const {portfolio: {capital: free}, legs} = settleBest(portfolio, markets);
  const sum = (rows, field) => rows.reduce((total, row) => total + row[field], 0n);
  const equity = least(free + sum(legs, 'locked') + sum(legs.filter(({market}) => countsProfit(markets.get(market), slot)), 'profit'), MAX_U64);
  const [maintenance, initial] = [sum(legs, 'maintenance'), sum(legs, 'initial')];
  const found = {equity, maintenance, free, legs};
  const status = !legs.some(isOpen) ? 'flat' : legs.some(({missing}) => missing > 0n) ? 'insolvent'
    : equity < maintenance || legs.some(({market}) => takeoverOrder(portfolio, markets, slot, market, found)) ? 'below' : 'healthy';
  return {status, equity, maintenance, initial, free, legs, claims, unread};
}

/**
 * Whether Core accepts a takeover of the open position in the market `key`: `now`, in some order of the refreshes;
 * `ended` when the market does not trade any more, where Core refuses one and the position is cleared instead;
 * `later` otherwise. `health` is that of `healthOf`, when the caller has it.
 */
export function takeoverOf(portfolio, markets, slot, key, health = healthOf(portfolio, markets, slot)) {
  if (markets.get(key).state !== 'active') return 'ended';
  return takeoverOrder(portfolio, markets, slot, key, health) ? 'now' : 'later';
}

/** The furthest mark that is looked at for a short: beyond a thousand times the mark of now nothing is stated. */
const FAR = 1_000n;

/**
 * What a position panel shows: `{status, legs}` with `status` as in `healthOf` and, for each open position,
 * `{market, side, quantity, takeover, isTakeable, takeablePrice, reason}`. `takeover` is that of `takeoverOf`: `now`,
 * `later` or `ended`; `isTakeable` is true for `now` only.
 *
 * `takeablePrice` is for `later`: the first mark of its market, going down for a long and up for a short, at which
 * the position comes in reach of a takeover, with every other market, the collateral and the position as they are.
 * It is never later than the first price at which others can close it; with several positions it can be earlier,
 * because upstream's #338 leaves a position that covers its own margin while another one is short. The marks in
 * reach are one range to the furthest mark, so halving finds the first one. Both hold apart from rounding: Core
 * rounds results and margins to whole atoms, and the worst an independent scan found was 0.00023 % of the mark.
 *
 * `reason` says why a position with `later` has no price: `none` when it is in reach at no mark down to 1 for a
 * long, or up to a thousand times this one for a short; `reached` when it is in reach already and only left for
 * now; `unstated` when nothing can be said, because the market has funding or the account cannot pay already.
 * Null for every other row.
 */
export function positionsOf(portfolio, markets, slot) {
  const health = healthOf(portfolio, markets, slot);
  const {status, legs} = health;
  /** Whether the position in `target` is in reach with its market at `mark`, also because the account cannot pay; null with funding. */
  const reaches = (target, mark) => {
    const moved = mark === markets.get(target).mark ? markets.get(target) : atMark(markets.get(target), mark);
    if (!moved) return null;
    const there = healthOf(portfolio, new Map([...markets, [target, moved]]), slot);
    return there.status === 'insolvent' || isInReach(there, portfolio, target);
  };
  const priceOf = (key, {mark}, side) => {
    let [near, far] = [mark, side === SIDE.long ? 1n : mark * FAR];
    if (status === 'insolvent' || reaches(key, far) === null) return [null, 'unstated'];
    if (reaches(key, mark)) return [null, 'reached'];
    if (!reaches(key, far)) return [null, 'none'];
    while ((far > near ? far - near : near - far) > 1n) {
      const middle = (near + far) / 2n;
      if (reaches(key, middle)) far = middle; else near = middle;
    }
    return [far, null];
  };
  const rows = status === 'unknown' ? [] : legs.filter(isOpen).map(({market: key, side, quantity}) => {
    const takeover = takeoverOf(portfolio, markets, slot, key, health);
    const [takeablePrice, reason] = takeover === 'later' ? priceOf(key, markets.get(key), side) : [null, null];
    return {market: key, side, quantity, takeover, isTakeable: takeover === 'now', takeablePrice, reason};
  });
  return {status, legs: rows};
}
