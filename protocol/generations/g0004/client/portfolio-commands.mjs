// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a portfolio. `clear`, `claim`, `liquidate`, `wind-down` and `resolve` need no owner: anyone may send
// them, and whoever waits for the end of a market does.
import {readMarket, readPortfolio} from './core-accounts.mjs';
import * as core from './instructions/core.mjs';
import * as lp from './instructions/lp.mjs';
import {AROUND_TRADE, afterFill, holding} from './portfolio-assert.mjs';
import {liquidation, need, portfolioOf, refresh, refreshed, unrefreshed, withdrawable} from './refreshed.mjs';
import {described} from './pool-commands.mjs';
import {tokenAccountOf} from './site.mjs';

const marketOf = found => need(found.pool, 'the coin has no market').market;

/** The close that the pool takes in full, bound by an assertion before the trade and one behind it. */
async function close(site, node, wallet, {portfolio, limit, amount}, found) {
  const market = marketOf(found);
  const {pool} = found;
  const taker = await portfolioOf(site, node, portfolio, wallet);
  const leg = need(taker.legs.find(l => l.market === market && l.side !== 0), 'there is no position in this market');
  const maker = await portfolioOf(site, node, pool.portfolio);
  const addresses = [portfolio, pool.portfolio, market];
  const now = await refreshed(site, node, wallet, [maker, taker], addresses);
  if (now.code !== null) throw new Error(unrefreshed(now.code));
  const [mine, theirs] = [0, 1].map(i => readPortfolio(now.accounts[i], site.core));
  const state = readMarket(now.accounts[2], site.core);
  const before = need(holding(mine, state, market, site.dex), 'the position is not of this market');
  if (before.effective === 0n) throw new Error('the position is worth no contract: it cannot be sold, clear it');
  need(limit, 'a close needs a price limit (--limit): the fill includes the spread of the pool, and only the limit bounds it');
  const quantity = amount ?? before.effective;
  if (quantity <= 0n || quantity > before.effective) throw new Error(`the position is worth ${before.effective} contracts`);
  const buys = leg.side === 2;
  const expected = need(afterFill(state, before, holding(theirs, state, market, site.dex), {buys, quantity}), 'Core cannot count this fill');
  const orders = taker.legs.map(({market: passed}) => ({market: passed, onlyReduces: passed === market, takerBuys: passed === market && buys,
    quantity: passed === market ? quantity : 0n, limit: passed === market ? limit : 0n}));
  const trade = core.tradeWithMatcher({core: site.core, dex: site.dex, taker: portfolio, takerOwner: wallet, maker: pool.portfolio,
    matcher: site.matcherProgram, context: pool.matcherContext, orders});
  const fresh = [...refresh(site, maker), ...refresh(site, taker)];
  const tried = await node.simulate([...fresh, trade], wallet, [portfolio]);
  if (tried.code !== null) throw new Error(`the trade is refused (${tried.code}): the price limit, or the pool takes nothing now`);
  const after = holding(readPortfolio({owner: site.core, data: tried.accounts[0]}, site.core), state, market, site.dex);
  if (after.side !== expected.side || after.quantity !== expected.quantity) {
    const takes = before.effective - after.effective;
    throw new Error(`the pool takes ${takes} of these ${quantity} contracts now: name --amount ${takes}, or wait`);
  }
  const assert = (mask, values) => lp.assertPortfolio({wrapper: pool.wrapper, market}, {portfolio, mask, ...values});
  return described([...fresh, assert(AROUND_TRADE.before, before), trade, assert(AROUND_TRADE.after, {...expected, freeCapital: 0n})],
    {gives: `${quantity} contracts of the position in ${portfolio}`, worstPrice: limit, proceeds: 'stay in the portfolio until withdrawn'});
}

/** A command that anyone may send: it takes nothing of the sender. */
const open = (instructions, market) => described(instructions, {gives: 'nothing of yours', actsOn: market});

export const PORTFOLIO_COMMANDS = {
  async withdraw(site, node, wallet, {portfolio, amount, destination}) {
    const found = await portfolioOf(site, node, portfolio, wallet);
    let out = amount;
    if (out === undefined) {
      const now = await refreshed(site, node, wallet, [found], [portfolio]);
      if (now.code !== null) throw new Error(unrefreshed(now.code));
      out = withdrawable(readPortfolio(now.accounts[0], site.core));
    }
    const to = destination ?? tokenAccountOf(wallet, site.quoteMint);
    return described([...refresh(site, found), core.withdrawCollateral({core: site.core, dex: site.dex, portfolio, owner: wallet,
      destination: to, mint: site.quoteMint, vault: site.vault, amount: out, markets: found.legs.map(leg => leg.market)})],
    {receives: `${out} USDC base units from the portfolio ${portfolio}`, paidTo: to});
  },
  close,
  async clear(site, node, wallet, {portfolio}, found) {
    const market = marketOf(found);
    return open([...refresh(site, await portfolioOf(site, node, portfolio)), core.clearPosition({core: site.core, market, portfolio})], portfolio);
  },
  async liquidate(site, node, wallet, {portfolio}) {
    return described([liquidation(site, await portfolioOf(site, node, portfolio))],
      {actsOn: portfolio, effect: 'closes its positions that cannot bear their loss; Core takes its liquidation fee from that portfolio'});
  },
  async claim(site, node, wallet, {portfolio}, found) {
    const market = marketOf(found);
    const {legs} = await portfolioOf(site, node, portfolio);
    const leg = need(legs.find(l => l.market === market), 'there is nothing to claim in this market');
    return open([core.claimResolved({core: site.core, market, portfolio, place: leg.place})], portfolio);
  },
  'wind-down': async (site, node, wallet, args, found) => open([core.startWindDown({core: site.core, market: marketOf(found)})], marketOf(found)),
  resolve: async (site, node, wallet, args, found) => open([core.resolveMarket({core: site.core, market: marketOf(found)})], marketOf(found)),
};
