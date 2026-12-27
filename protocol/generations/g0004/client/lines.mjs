// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What differs between this line's Core and the released one for the commands on a portfolio: layouts, the refresh and
// the instructions. `site.line` names the line of the coin; without it, it is this one. The released readers answer by
// this line's names, so that the figures and the commands are one path.
import {settleBest} from '../../g0003/client/health.mjs';
import * as old from '../../g0003/client/core-accounts.mjs';
import {FILL_MODE, trade as oldTrade} from '../../g0003/client/instructions/market.mjs';
import * as oldLp from '../../g0003/client/instructions/lp.mjs';
import {withdrawCollateral} from '../../g0003/client/instructions/trading-account.mjs';
import {pack} from './bytes.mjs';
import {SIZE, readMarket, readPortfolio} from './core-accounts.mjs';
import * as core from './instructions/core.mjs';
import * as lp from './instructions/lp.mjs';
import {afterFill, holding} from './portfolio-assert.mjs';

const STALE_FEED = 300;
const byNumber = legs => [...legs].sort((a, b) => (a.number < b.number ? -1 : 1));
const readonly = pubkey => ({pubkey, isSigner: false, isWritable: false});

export const CURRENT = {
  list: [SIZE.portfolio, 40],
  readPortfolio, readMarket, holding,
  order: (portfolio, legs) => byNumber(legs),
  refresh(site, portfolio) {
    const markets = portfolio.legs.filter(leg => leg.side !== 0 && leg.state !== 'resolved').map(leg => leg.market);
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
  /** What a full fill leaves, known before the trade. */
  declines: () => null,
  expected(state, before, theirs, order) {
    const found = afterFill(state, before, theirs, order);
    if (!found) throw new Error('Core cannot count this fill');
    return found;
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
  withdraw: (site, {portfolio, owner, destination, amount, markets}) => withdrawCollateral({core: site.core, dex: site.dex,
    quoteMint: site.quoteMint, vault: site.vault, tokenProgram: site.tokenProgram}, {portfolio, trader: owner, tokenAccount: destination, amount, markets}),
  trade(site, pool, {taker, wallet, market, buys, quantity, limit}) {
    const built = oldTrade(pool, {trader: wallet, portfolio: taker.address, mode: FILL_MODE.closing, isBuy: buys, quantity, limit});
    const others = taker.legs.filter(leg => leg.market !== market && leg.side !== 0).map(leg => readonly(leg.market));
    return {...built, keys: [...built.keys, ...others]};
  },
  /** Its pool takes an order only at a price younger than a minute, and a market that ends none at all. */
  declines: code => (code === STALE_FEED ? 'the price is older than the minute the released pool trades at: close after a new price, '
    + 'or let the market end (wind-down, clear, claim)' : null),
  /** The released Core rounds a cut side in its own way: what the simulated fill leaves is what is bound. */
  expected: () => null,
  assert: (pool, portfolio, mask, values) => oldLp.assertPortfolio(pool, {portfolio, mask, ...values}),
};

export const lineOf = site => site.line ?? CURRENT;
