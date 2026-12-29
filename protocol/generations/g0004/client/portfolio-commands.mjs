// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a portfolio. `clear`, `claim`, `liquidate`, `wind-down` and `resolve` need no owner: anyone may send
// them, and whoever waits for the end of a market does.
import {withRefreshes} from './attempt.mjs';
import * as core from './instructions/core.mjs';
import {lineOf} from './lines.mjs';
import {AROUND_TRADE} from './portfolio-assert.mjs';
import {liquidation, behindPrices, need, ownPortfolio, portfolioAfter, portfolioOf, pricesFor, refresh, refusal, refreshed, unrefreshed, withdrawable, withPrices} from './refreshed.mjs';
import {tokenAccountOf} from './site.mjs';

const marketOf = found => need(found.pool, 'the coin has no market').market;

/** The close that the pool takes in full, bound by an assertion before the trade and one behind it. */
async function close(site, node, wallet, {portfolio, limit, amount}, found) {
  const line = lineOf(site);
  const market = marketOf(found);
  const {pool} = found;
  const taker = await portfolioOf(site, node, portfolio, wallet);
  const leg = need(taker.legs.find(l => l.market === market && l.side !== 0), 'there is no position in this market');
  const maker = await portfolioOf(site, node, pool.portfolio);
  const addresses = [portfolio, pool.portfolio, market];
  const buys = leg.side === 2;
  const read = async after => {
    const now = await refreshed(site, node, wallet, [maker, taker], addresses, {own: market, after});
    if (now.code !== null) throw refusal(now.old ?? unrefreshed(now.code));
    const [mine, theirs] = [0, 1].map(i => portfolioAfter(site, now.accounts[i]));
    const state = line.readMarket(now.accounts[2], site.core);
    return {mine, state, theirHolding: line.holding(theirs, state, market, site.dex), steps: now.steps, old: now.old};
  };
  let seen = await read([]);
  // A close that the pool does not offset adds to it: the matcher checks the mark that the steps bring.
  const check = line.markCheck(site, pool, {buys, theirs: seen.theirHolding});
  if (check.length) seen = await read(check);
  const {mine, state, theirHolding, old} = seen;
  const before = need(line.holding(mine, state, market, site.dex), 'the position is not of this market');
  if (before.effective === 0n) throw refusal('the position is worth no contract: it cannot be sold, clear it');
  // A limit of 0 is none.
  if (!limit) throw new Error('a close needs a price limit (--limit): the fill includes the spread of the pool, and only the limit bounds it');
  const quantity = amount ?? before.effective;
  if (quantity <= 0n || quantity > before.effective) throw new Error(`the position is worth ${before.effective} contracts`);
  const {expected, most, mode} = await line.plan(node, pool, {state, before, theirs: theirHolding, order: {buys, quantity}});
  if (most !== null && quantity > most) {
    if (most === 0n) throw refusal('the pool takes nothing of this position now: wait, or let the market end');
    // The smaller amount is named only if it passes all of this itself.
    await close(site, node, wallet, {portfolio, limit, amount: most}, found);
    throw refusal(`the pool takes ${most} of these ${quantity} contracts now: name --amount ${most}, or wait`, {takes: most});
  }
  const trade = line.trade(site, pool, {taker, wallet, market, buys, quantity, limit, mode});
  const fresh = [...refresh(site, maker), ...refresh(site, taker)];
  const tried = await behindPrices(site, node, wallet, seen.steps, [...check, ...fresh, trade], [portfolio]);
  const steps = [...tried.prefix, ...check];
  if (tried.code !== null) {
    throw refusal(old ?? line.declines(tried.code) ?? `the trade is refused (${tried.code}): the price limit, or the pool takes nothing now`);
  }
  const simulated = need(tried.accounts[0], 'the simulated trade shows no portfolio');
  const after = line.holding(portfolioAfter(site, {owner: site.core, data: simulated}), state, market, site.dex);
  if (after.side !== expected.side || after.quantity !== expected.quantity) {
    const takes = before.effective - after.effective;
    throw refusal(`the pool takes ${takes} of these ${quantity} contracts now: name --amount ${takes}, or wait`, {takes});
  }
  const assert = (mask, values) => line.assert(pool, portfolio, mask, values);
  return [...steps, ...fresh, assert(AROUND_TRADE.before, before), trade, assert(AROUND_TRADE.after, {...expected, freeCapital: 0n})];
}

export const PORTFOLIO_COMMANDS = {
  async withdraw(site, node, wallet, {portfolio, amount, destination}) {
    const found = await portfolioOf(site, node, portfolio, wallet);
    let out = amount;
    let prices;
    if (out === undefined) {
      const now = await refreshed(site, node, wallet, [found], [portfolio]);
      if (now.code !== null) throw refusal(now.old ?? unrefreshed(now.code));
      out = withdrawable(portfolioAfter(site, now.accounts[0]));
      prices = now;
    }
    const {steps, old} = prices ?? await pricesFor(site, node, wallet, [found]);
    return withPrices(site, node, wallet, steps, [...refresh(site, found), lineOf(site).withdraw(site, {portfolio, owner: wallet,
      destination: destination ?? tokenAccountOf(wallet, site.quoteMint), amount: out, markets: found.legs.map(leg => leg.market)})], old);
  },
  close,
  async clear(site, node, wallet, {portfolio}, found) {
    const market = marketOf(found);
    const held = await portfolioOf(site, node, portfolio);
    const others = {...held, legs: held.legs.filter(leg => leg.market !== market)};
    const {steps, old} = await pricesFor(site, node, wallet, [held], market);
    const {instructions} = await withRefreshes(node, wallet, [...refresh(site, others), ...refresh(site, held)],
      [core.clearPosition({core: site.core, market, portfolio})], [], steps);
    return withPrices(site, node, wallet, steps, instructions.filter(ix => !steps.includes(ix)), old);
  },
  /** Anyone may refresh a portfolio: its loss is what a winner's unpaid gain waits for. */
  async refresh(site, node, wallet, {portfolio}) {
    const found = await portfolioOf(site, node, portfolio);
    const {steps, old} = await pricesFor(site, node, wallet, [found]);
    return withPrices(site, node, wallet, steps, refresh(site, found), old);
  },
  async liquidate(site, node, wallet, {portfolio}) {
    const found = await portfolioOf(site, node, portfolio);
    const {steps, old} = await pricesFor(site, node, wallet, [found]);
    return withPrices(site, node, wallet, steps, [liquidation(site, found)], old);
  },
  async claim(site, node, wallet, {portfolio}, found) {
    const market = marketOf(found);
    const {legs} = await ownPortfolio(site, node, portfolio);
    const leg = need(legs.find(l => l.market === market), 'there is nothing to claim in this market');
    return [core.claimResolved({core: site.core, market, portfolio, place: leg.place})];
  },
  'wind-down': async (site, node, wallet, args, found) => [core.startWindDown({core: site.core, market: marketOf(found)})],
  resolve: async (site, node, wallet, args, found) => [core.resolveMarket({core: site.core, market: marketOf(found)})],
};
