// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A portfolio with its positions, and what Core's refresh makes of it: the node is asked to simulate, so that an amount
// is that of the state after the refresh, and a refusal is known before anything is signed.
import {readMarket, readPortfolio} from './core-accounts.mjs';
import * as core from './instructions/core.mjs';

/** Core's refusal of a portfolio that cannot bear its loss. Every other refusal says nothing about the portfolio. */
export const CORE_INSOLVENT = 107;

/** Why a refresh that was refused forbids what a command would do. */
export const unrefreshed = code => (code === CORE_INSOLVENT
  ? 'Core refuses the refresh (107): the position cannot bear its loss'
  : `the refresh could not be simulated (${code}): nothing about the amounts is known, ask again`);

export const need = (value, message) => {
  if (value === null || value === undefined) throw new Error(message);
  return value;
};

export async function portfolioOf(site, node, address, wallet) {
  const [account] = await node.load([need(address, 'this command needs a portfolio')]);
  const portfolio = need(readPortfolio(account, site.core), 'the portfolio is not one of this program');
  const markets = await node.load(portfolio.legs.map(leg => leg.market));
  const legs = portfolio.legs.map((leg, i) => {
    const {marketId: number, state} = readMarket(markets[i], site.core);
    return {...leg, number, state};
  }).sort((a, b) => (a.number < b.number ? -1 : 1));
  if (wallet && portfolio.owner !== wallet) throw new Error('the portfolio has another owner');
  return {...portfolio, address, legs};
}

/** The markets that a walk over the portfolio names; one in a resolved market has nothing left to refresh. */
const openMarkets = legs => legs.filter(leg => leg.side !== 0 && leg.state !== 'resolved').map(leg => leg.market);

export function refresh(site, portfolio) {
  const markets = openMarkets(portfolio.legs);
  return markets.length ? [core.refreshPortfolio({core: site.core, dex: site.dex, portfolio: portfolio.address, markets})] : [];
}
export const liquidation = (site, portfolio) =>
  core.liquidate({core: site.core, dex: site.dex, portfolio: portfolio.address, markets: openMarkets(portfolio.legs)});

/** Whether Core would liquidate the portfolio now. */
export const liquidates = async (site, node, wallet, portfolio) =>
  (await node.simulate([liquidation(site, portfolio)], wallet, [portfolio.address])).code === null;

/** The refusal of a refresh of the portfolios, or null and the accounts at `addresses` behind it. */
export async function refreshed(site, node, wallet, portfolios, addresses) {
  const instructions = portfolios.flatMap(portfolio => refresh(site, portfolio));
  if (!instructions.length) return {code: null, accounts: await node.load(addresses)};
  const {code, accounts} = await node.simulate(instructions, wallet, addresses);
  if (code !== null) return {code, accounts: await node.load(addresses)};
  // A simulation returns the data alone; the owner of an account is not changed by it.
  const before = await node.load(addresses);
  if (!addresses.every((_, i) => accounts[i] && before[i])) throw new Error('the simulated state cannot be read, so no amount is told');
  return {code, accounts: accounts.map((data, i) => ({owner: before[i].owner, data}))};
}

/** A portfolio of the state behind a simulation: one that cannot be read is an error, never an empty one. */
export const portfolioAfter = (account, core) => need(readPortfolio(account, core), 'the simulated portfolio cannot be read, so no amount is told');

/** What Core pays out: the free money, less what the locks leave of the initial margin of the open positions. */
export function withdrawable({capital, totalLockedMm, totalIm}) {
  const short = totalIm > totalLockedMm ? totalIm - totalLockedMm : 0n;
  return capital > short ? capital - short : 0n;
}
