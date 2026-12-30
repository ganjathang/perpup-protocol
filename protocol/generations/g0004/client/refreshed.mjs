// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A portfolio with its positions, and what Core's refresh makes of it: the node is asked to simulate, so that an amount
// is that of the state after the refresh, and a refusal is known before anything is signed.
import {lineOf} from './lines.mjs';
import {TOO_LARGE, fits} from './packet.mjs';
import {priceSteps} from './price-steps.mjs';
import {present} from './reads.mjs';
import {MARK_BEHIND} from './requests.mjs';

/** Core's refusal of a portfolio that cannot bear its loss. Every other refusal says nothing about the portfolio. */
export const CORE_INSOLVENT = 107;

/** Why a refresh that was refused forbids what a command would do. */
export const unrefreshed = code => (code === CORE_INSOLVENT
  ? 'Core refuses the refresh (107): the position cannot bear its loss'
  : code === TOO_LARGE ? 'the refresh does not fit in one transaction: nothing about the amounts is known'
    : `the refresh could not be simulated (${code}): nothing about the amounts is known, ask again`);

/** What the programs would refuse, told apart from a node that fails or a state that cannot be read. */
export const refusal = (message, more) => Object.assign(new Error(message), {refused: true, ...more});

export const need = (value, message) => {
  if (value === null || value === undefined) throw new Error(message);
  return value;
};

export async function portfolioOf(site, node, address, wallet) {
  const [account] = await node.load([need(address, 'this command needs a portfolio')]);
  return portfolioFrom(site, node, address, need(account, `there is no account at ${address}: check --portfolio`), wallet);
}

/** A portfolio of the configuration's DEX, as its account alone tells it. */
function portfolioHeader(site, address, account) {
  const portfolio = need(lineOf(site).readPortfolio(account, site.core), 'the portfolio is not one of this program');
  // Its money and positions are its DEX's: no instruction of another DEX is built for it.
  if (portfolio.dex !== site.dex) throw new Error(`the portfolio ${address} belongs to another DEX (${portfolio.dex}) than the configuration`);
  return portfolio;
}

/** The same, read from the node, for an instruction that names no market of the portfolio's other positions. */
export async function ownPortfolio(site, node, address) {
  const [account] = await node.load([need(address, 'this command needs a portfolio')]);
  return portfolioHeader(site, address, need(account, `there is no account at ${address}: check --portfolio`));
}

/** The portfolio of an account that is read already, with its positions' markets. */
export async function portfolioFrom(site, node, address, account, wallet) {
  const line = lineOf(site);
  const portfolio = portfolioHeader(site, address, account);
  const accounts = await node.load(portfolio.legs.map(leg => leg.market));
  const markets = new Map();
  const legs = portfolio.legs.map((leg, i) => {
    const market = line.readMarket(present(accounts[i], `the market ${leg.market}`), site.core);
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
  && (await node.simulate([...(await pricesFor(site, node, wallet, [portfolio])).steps, liquidation(site, portfolio)], wallet,
    [portfolio.address])).code === null;

/**
 * The price steps of the active markets in which the portfolios are refreshed, `{steps, old}` of `price-steps.mjs`; `own`
 * is the market the command is about. The released line has none.
 */
export async function pricesFor(site, node, wallet, portfolios, own) {
  const line = lineOf(site);
  if (!line.priced) return {steps: [], old: null};
  const addresses = [...new Set(portfolios.flatMap(line.priced))];
  const accounts = await node.load(addresses);
  const markets = addresses.map((address, i) => ({address, ...line.readMarket(accounts[i], site.core)}));
  return priceSteps(site, node, wallet, markets, own);
}

/**
 * Simulates `rest` behind the price steps, then behind the source's own step alone, then alone, and gives the first that
 * the node takes as `{prefix, code, accounts}`, else the first of all. A market that was cranked in this slot keeps its
 * mark, so a newer look or record would leave the price account or the Adapter apart from it. `whole` is what would be
 * signed behind the price steps, where that is more than is simulated: a form that does not fit with it is left out, and
 * `oversized` says so where no other one passes. `keeps` says which of the three prefixes may be used at all.
 */
export async function behindPrices(site, node, wallet, steps, rest, addresses = [], whole = rest, tables, keeps = () => true) {
  const look = sourceSteps(site, steps);
  let first, oversized = false;
  for (const prefix of [steps, look, []].filter((prefix, i, all) => !i || prefix.length < all[i - 1].length).filter(keeps)) {
    if (!fits([...prefix, ...whole], wallet, 0, tables)) {
      oversized = true;
      continue;
    }
    const tried = {prefix, ...await node.simulate([...prefix, ...rest], wallet, addresses, tables)};
    if (tried.code === null) return tried;
    first ??= tried;
  }
  return oversized ? {...(first ?? {prefix: [], code: TOO_LARGE, accounts: []}), oversized} : first;
}

/** `rest` with what of the price steps the node takes ahead of it, or a plain refusal where it takes neither. */
export async function withPrices(site, node, wallet, steps, rest, old) {
  if (!steps.length && !old) return rest;
  const {prefix, code} = await behindPrices(site, node, wallet, steps, rest);
  if (code === null) return [...prefix, ...rest];
  if (code === TOO_LARGE) throw refusal('the transaction does not fit in 1232 bytes');
  throw refusal(old ?? `the node refuses this now (${code}), with and without a new price`
    + (code === MARK_BEHIND ? ': the market has not taken the newest price of its source yet: send `price` first, then this again' : ''));
}

/** The step of the price's own source, the look or the copy of a publication, without the record and the crank. */
export const sourceSteps = (site, steps) => steps.filter(ix => ix.programId !== site.adapterProgram && ix.programId !== site.wrapper);

/**
 * The refusal of a refresh of the portfolios, or null and the accounts at `addresses` behind it, with the price steps that
 * went ahead of it. `after` comes behind the price steps and ahead of the refresh; `own` is the command's market. `prices`
 * are the steps of `pricesFor` where the caller has them.
 */
export async function refreshed(site, node, wallet, portfolios, addresses, {own, after = [], prices} = {}) {
  const {steps: all, old} = prices ?? await pricesFor(site, node, wallet, portfolios, own);
  const rest = [...after, ...portfolios.flatMap(portfolio => refresh(site, portfolio))];
  if (!all.length && !rest.length) {
    const accounts = await node.load(addresses);
    addresses.forEach((address, i) => present(accounts[i], `the account ${address}`));
    return {code: null, accounts, steps: all, old};
  }
  const {code, accounts, prefix: steps} = await behindPrices(site, node, wallet, all, rest, addresses);
  if (code !== null) return {code, accounts: await node.load(addresses), steps: all, old};
  // A simulation returns the data alone; the owner of an account is not changed by it.
  const before = await node.load(addresses);
  addresses.forEach((address, i) => present(before[i], `the account ${address}`));
  if (!addresses.every((_, i) => accounts[i])) throw new Error('the simulated state cannot be read, so no amount is told');
  return {code, accounts: accounts.map((data, i) => ({owner: before[i].owner, data})), steps, old};
}

/** A portfolio of the state behind a simulation: one that cannot be read is an error, never an empty one. */
export const portfolioAfter = (site, account) => need(account && lineOf(site).readPortfolio(account, site.core),
  'the simulated portfolio cannot be read, so no amount is told');

/** What Core pays out: the free money, less what the locks leave of the initial margin of the open positions. */
export function withdrawable({capital, totalLockedMm, totalIm}) {
  const short = totalIm > totalLockedMm ? totalIm - totalLockedMm : 0n;
  return capital > short ? capital - short : 0n;
}
