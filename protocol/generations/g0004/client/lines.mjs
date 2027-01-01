// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What differs between this line's Core and the released one for the commands on a portfolio: layouts, the refresh and
// the instructions. `site.line` names the line of the coin; without it, it is this one. The released readers answer by
// this line's names, so that the figures and the commands are one path.
import {settleBest} from '../../g0003/client/health.mjs';
import * as old from '../../g0003/client/core-accounts.mjs';
import {trade as oldTrade} from '../../g0003/client/instructions/market.mjs';
import * as oldLp from '../../g0003/client/instructions/lp.mjs';
import {withdrawCollateral} from '../../g0003/client/instructions/trading-account.mjs';
import {pack} from './bytes.mjs';
import {SIDE, SIZE, readMarket, readPortfolio} from './core-accounts.mjs';
import * as core from './instructions/core.mjs';
import * as lp from './instructions/lp.mjs';
import {checkMark} from './matcher.mjs';
import {afterFills, holding} from './portfolio-assert.mjs';
import {releasedAfter, releasedFill} from './released-fill.mjs';

const STALE_FEED = 300;
/** The matcher's refusal of a fill that reduces the pool behind a look of an earlier slot. */
const LOOK_NEEDED = 1702;
/** The matcher's refusals of a fill that adds to the pool's position: at an old price, and outside the market's band. */
const OLD_PRICE = 106;
const OUTSIDE_BAND = 130;
const byNumber = legs => [...legs].sort((a, b) => (a.number < b.number ? -1 : 1));
const readonly = pubkey => ({pubkey, isSigner: false, isWritable: false});

/** What the pool holds that a taker on this side would take off it. */
const reducible = (theirs, buys) => (theirs && theirs.effective > 0n && (theirs.side === SIDE.long) === buys ? theirs.effective : 0n);

export const CURRENT = {
  list: [SIZE.portfolio, 40],
  dexAt: 8,
  readPortfolio, readMarket, holding,
  order: (portfolio, legs) => byNumber(legs),
  refresh(site, portfolio) {
    // A closed leg that is still owed is refreshed too: that is when its gain is paid.
    const markets = portfolio.legs.filter(leg => (leg.side !== 0 || leg.posPnl > 0n) && leg.state !== 'resolved').map(leg => leg.market);
    return markets.length ? [core.refreshPortfolio({core: site.core, dex: site.dex, portfolio: portfolio.address, markets})] : [];
  },
  liquidation: (site, portfolio) => core.liquidate({core: site.core, dex: site.dex, portfolio: portfolio.address,
    markets: portfolio.legs.filter(leg => leg.side !== 0 && leg.state !== 'resolved').map(leg => leg.market)}),
  withdraw: (site, {portfolio, owner, destination, amount, markets}) => core.withdrawCollateral({core: site.core, dex: site.dex,
    portfolio, owner, destination, mint: site.quoteMint, vault: site.vault, amount, markets}),
  trade(site, pool, {taker, wallet, market, buys, quantity, limit}) {
    const orders = taker.legs.map(({market: passed}) => ({market: passed, onlyReduces: passed === market, takerBuys: passed === market && buys,
      quantity: passed === market ? quantity : 0n, limit: passed === market ? limit : 0n}));
    return core.tradeWithMatcher({core: site.core, dex: site.dex, taker: taker.address, takerOwner: wallet, maker: pool.portfolio,
      matcher: site.matcherProgram, context: pool.matcherContext, orders});
  },
  /** The markets of a portfolio that its refresh needs a price of. */
  priced: portfolio => portfolio.legs.filter(leg => (leg.side !== 0 || leg.posPnl > 0n) && leg.state === 'active').map(leg => leg.market),
  /**
   * The quantities of the fills that make up an order: the pool's matcher takes no fill through flat, so an order beyond
   * what the pool holds on the other side of the taker is one fill up to that and one for the rest.
   */
  fills(theirs, {buys, quantity}) {
    const held = reducible(theirs, buys);
    return held > 0n && held < quantity ? [held, quantity - held] : [quantity];
  },
  /**
   * What goes between the price steps and the fills of every order. A fill that adds to the pool's position is taken only
   * at a mark that the matcher has checked in its slot. A fill that reduces it reads from the same check the last look of
   * the pool price: a look of the slot prices it where that is worse than the mark, after a look 1 to 150 slots old it is
   * refused.
   */
  markCheck(site, pool) {
    return [checkMark({program: site.matcherProgram, context: pool.matcherContext, portfolio: pool.portfolio,
      market: pool.market, adapter: pool.adapterState, price: pool.price})];
  },
  /** Whether part of this order adds to the pool's position. */
  adds: (theirs, {buys, quantity}) => quantity > reducible(theirs, buys),
  /** A refusal whose words say more than its code. */
  declines: (code, market) => {
    if (code === LOOK_NEEDED) {
      return 'the pool takes this close only with a new look of the pool price in the same transaction, or more than 150 slots '
        + 'after the last look: send it again';
    }
    if (code === OLD_PRICE) {
      return market?.state === 'windDown'
        ? 'the market is winding down and the pool takes no close that adds to its position: use `clear`, which closes the '
          + 'position without the pool'
        : 'the market has no current price, and until it has one the pool takes no close that adds to its position: send it '
          + 'again after a new price';
    }
    return code === OUTSIDE_BAND ? 'the market price is too far from the pool price for a close that adds to the pool\'s '
      + 'position: send it again once the market price has caught up' : null;
  },
  /** Whether waiting does not help against this refusal. */
  lasts: (code, market) => code === OLD_PRICE && market?.state === 'windDown',
  /** What a full fill leaves, known before the trade. The pool of this line says itself what it cannot take. */
  plan(node, pool, {state, before, theirs, order}) {
    const expected = afterFills(state, before, theirs, order, this.fills(theirs, order));
    if (!expected) throw new Error('Core cannot count this fill');
    return {expected, most: null};
  },
  assert: (pool, portfolio, mask, values) => lp.assertPortfolio({wrapper: pool.wrapper, market: pool.market}, {portfolio, mask, ...values}),
};

/** The released line: its own layouts, one refresh for each market in an order that pays every loss, its matcher's fill. */
export const RELEASED = {
  list: [old.PORTFOLIO_SIZE, old.LAYOUTS.portfolio.owner[1]],
  readPortfolio(account, coreProgram) {
    const found = old.readPortfolio(account, coreProgram);
    return found && {...found, totalLockedMm: found.lockedMargin, totalIm: found.initialMargin,
      legs: found.legs.map(leg => ({...leg, rawBasis: leg.quantity, posPnl: leg.profit}))};
  },
  readMarket(account, coreProgram) {
    const found = old.readMarket(account, coreProgram);
    return {...found, markPrice: found.mark, rawBasisLong: found.rawLong, rawBasisShort: found.rawShort};
  },
  /** A leg of the released line names its market by the address alone. */
  holding: (portfolio, market, key, dex) => portfolio && holding({...portfolio,
    legs: portfolio.legs.map(leg => (leg.market === key ? {...leg, marketId: market.marketId} : leg))}, market, key, dex),
  order(portfolio, legs, markets) {
    if (legs.some(leg => !['active', 'windDown', 'resolved'].includes(leg.state))) return legs;
    const first = settleBest(portfolio, markets).legs.map(leg => leg.market);
    const place = leg => (first.includes(leg.market) ? first.indexOf(leg.market) : first.length);
    return [...legs].sort((a, b) => place(a) - place(b));
  },
  refresh: (site, portfolio) => portfolio.legs.filter(leg => (leg.side !== 0 || leg.posPnl > 0n) && ['active', 'windDown'].includes(leg.state))
    .map(leg => ({programId: site.core, data: pack(['u8', 10], ['u8', 0]), keys: [{pubkey: site.dex, isSigner: false, isWritable: true},
      {pubkey: leg.market, isSigner: false, isWritable: true}, {pubkey: portfolio.address, isSigner: false, isWritable: true}]})),
  liquidation: null,
  dexAt: old.LAYOUTS.portfolio.dex[1],
  withdraw: (site, {portfolio, owner, destination, amount, markets}) => withdrawCollateral({core: site.core, dex: site.dex,
    quoteMint: site.quoteMint, vault: site.vault, tokenProgram: site.tokenProgram}, {portfolio, trader: owner, tokenAccount: destination, amount, markets}),
  async plan(node, pool, {state, before, theirs, order}) {
    const [context] = await node.load([pool.matcherCtx]);
    if (!context) throw new Error('the matcher of the pool cannot be read, so no fill is told');
    const {mode, most} = releasedFill(state, theirs, {buys: order.buys, context: context.data});
    return {mode, most, expected: releasedAfter(state, before, theirs, {quantity: order.quantity, mode})};
  },
  trade(site, pool, {taker, wallet, market, buys, quantity, limit, mode}) {
    const built = oldTrade(pool, {trader: wallet, portfolio: taker.address, mode, isBuy: buys, quantity, limit});
    const others = taker.legs.filter(leg => leg.market !== market && leg.side !== 0).map(leg => readonly(leg.market));
    return {...built, keys: [...built.keys, ...others]};
  },
  markCheck: () => [],
  adds: () => false,
  fills: (theirs, {quantity}) => [quantity],
  /** Its pool takes an order only at a price younger than a minute, and a market that ends none at all. */
  declines: code => (code === STALE_FEED ? 'the price is older than the minute the released pool trades at: close after a new price, '
    + 'or let the market end (wind-down, clear, claim)' : null),
  assert: (pool, portfolio, mask, values) => oldLp.assertPortfolio(pool, {portfolio, mask, ...values}),
};

export const lineOf = site => site.line ?? CURRENT;
