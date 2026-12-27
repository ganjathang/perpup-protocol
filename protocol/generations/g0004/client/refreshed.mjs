// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A portfolio with its positions, and what Core's refresh makes of it: the node is asked to simulate, so that an amount
// is that of the state after the refresh, and a refusal is known before anything is signed.
import {lineOf} from './lines.mjs';

/** Core's refusal of a portfolio that cannot bear its loss. Every other refusal says nothing about the portfolio. */
export const CORE_INSOLVENT = 107;

/** Why a refresh that was refused forbids what a command would do. */
export const unrefreshed = code => (code === CORE_INSOLVENT
  ? 'Core refuses the refresh (107): the position cannot bear its loss'
  : `the refresh could not be simulated (${code}): nothing about the amounts is known, ask again`);

/** What the programs would refuse, told apart from a node that fails or a state that cannot be read. */
export const refusal = (message, more) => Object.assign(new Error(message), {refused: true, ...more});

export const need = (value, message) => {
  if (value === null || value === undefined) throw new Error(message);
  return value;
};

export async function portfolioOf(site, node, address, wallet) {
  const line = lineOf(site);
  const [account] = await node.load([need(address, 'this command needs a portfolio')]);
  const portfolio = need(line.readPortfolio(account, site.core), 'the portfolio is not one of this program');
  const accounts = await node.load(portfolio.legs.map(leg => leg.market));
  const markets = new Map();
  const legs = portfolio.legs.map((leg, i) => {
    const market = line.readMarket(accounts[i], site.core);
    markets.set(leg.market, market);
    return {...leg, number: market.marketId, state: market.state};
  });
  if (wallet && portfolio.owner !== wallet) throw new Error('the portfolio has another owner');
  return {...portfolio, address, legs: line.order(portfolio, legs, markets)};
}

export const refresh = (site, portfolio) => lineOf(site).refresh(site, portfolio);
export const liquidation = (site, portfolio) => need(lineOf(site).liquidation,
  'this client does not liquidate in the released line')(site, portfolio);

/** Whether Core would liquidate the portfolio now. */
export const liquidates = async (site, node, wallet, portfolio) => Boolean(lineOf(site).liquidation)
  && (await node.simulate([liquidation(site, portfolio)], wallet, [portfolio.address])).code === null;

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
export const portfolioAfter = (site, account) => need(account && lineOf(site).readPortfolio(account, site.core),
  'the simulated portfolio cannot be read, so no amount is told');

/** What Core pays out: the free money, less what the locks leave of the initial margin of the open positions. */
export function withdrawable({capital, totalLockedMm, totalIm}) {
  const short = totalIm > totalLockedMm ? totalIm - totalLockedMm : 0n;
  return capital > short ? capital - short : 0n;
}
