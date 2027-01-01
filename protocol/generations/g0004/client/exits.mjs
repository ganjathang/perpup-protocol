// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The way out of everything a wallet holds in one coin, from what a public node answers. `holdings` of `holdings.mjs`
// says for each holding which command is next or what it waits for; `exitInstructions` builds that command. Nothing
// here signs, sends or asks a service. `site` is that of `site.mjs`. `node` is {load(addresses), list(program, size,
// offset, key), rent(size), clock(), simulate(instructions, payer, addresses)}: accounts as {owner, data} or null (null also for an address that holds only SOL), the
// accounts of a program of that size with `key` at `offset` as {address, owner, data}, lamports, {slot, now}, and {code, accounts}
// with the data of the accounts behind the instructions.
import * as releasedCurve from '../../g0003/client/instructions/curve.mjs';
import * as currentCurve from './instructions/curve.mjs';
import {decodeConfig} from './curve-accounts.mjs';
import {quotePurchase} from './curve-quote.mjs';
import {sale} from './curve-sale.mjs';
import {isCurrent, selectMarket} from './markets.mjs';
import {POOL_COMMANDS} from './pool-commands.mjs';
import {poolView} from './pool-snapshot.mjs';
import {PORTFOLIO_COMMANDS, tableOfMarket} from './portfolio-commands.mjs';
import {fits, priorityFee} from './packet.mjs';
import {need, refusal} from './refreshed.mjs';
import {RELEASED} from './lines.mjs';
import {releasedInstructions} from './released.mjs';
import {describe} from './summary.mjs';
import {fundingOf, rentTerms} from './rent.mjs';
import {again} from './reads.mjs';
import {balance, checkDex, createTokenAccount, offerOfSite, readCurveMoney, readSite, tokenAccountOf} from './site.mjs';
import {readMint} from './token-accounts.mjs';

export {createTokenAccount, readSite, tokenAccountOf} from './site.mjs';
export {withdrawable} from './refreshed.mjs';

/** Every command with the options that it takes; `status` takes none. */
export const OPTIONS = {
  status: [],
  buy: ['net', 'max-spend', 'min-shares', 'quote-account', 'share-account'],
  sell: ['shares', 'min', 'flags', 'quote-account', 'share-account'],
  reopen: [],
  withdraw: ['portfolio', 'amount', 'quote-account'],
  refresh: ['portfolio'], close: ['portfolio', 'amount', 'limit'],
  clear: ['portfolio'],
  liquidate: ['portfolio'],
  claim: ['portfolio'],
  'wind-down': [],
  resolve: [],
  'request-redeem': ['shares', 'min', 'max-forfeit', 'slippage', 'flags', 'lot', 'nonce', 'quote-account', 'share-account'],
  'request-deposit': ['amount', 'min', 'max-loss', 'slippage', 'nonce', 'quote-account', 'share-account'],
  execute: ['nonce', 'quote-account', 'share-account'],
  cancel: ['nonce', 'quote-account', 'share-account'],
  collect: ['nonce', 'quote-account', 'share-account'],
  'settle-fees': [],
  'lookup-table': [],
  price: [],
  'settle-locked': [],
  'collect-locked': ['lot', 'quote-account'],
  redeem: ['shares', 'min', 'flags', 'quote-account', 'share-account'],
};
export const COMMANDS = Object.keys(OPTIONS).filter(command => command !== 'status');

/** The commands whose instructions name the curve alone. */
const CURVE_ONLY = ['buy', 'sell', 'reopen'];
const PORTFOLIO_WIDE = ['withdraw', 'refresh', 'liquidate'];

/** Signing must never turn a node's inventory into the caller's choice of market. */
export function requireNamedMarket(site, command, market) {
  if (isCurrent(site) && !PORTFOLIO_WIDE.includes(command) && !site.terms && market === undefined) {
    throw new Error('--send requires --market or terms and epoch in the configuration.');
  }
}
/** Those whose instructions name no DEX, in both lines and in this line alone. */
const NO_DEX = ['request-redeem', 'request-deposit', 'cancel', 'collect', 'collect-locked', 'wind-down'];
const NO_DEX_CURRENT = ['clear', 'claim', 'resolve'];
const takesDex = command => line => !(NO_DEX.includes(command) || (line === 'current' && NO_DEX_CURRENT.includes(command)));
async function readFor(command, site, node, wallet, {userShares}) {
  const sharesAt = shareMint => userShares ?? tokenAccountOf(wallet, shareMint);
  if (CURVE_ONLY.includes(command)) return {...await readCurveMoney(site, node, command === 'sell' ? sharesAt : undefined), older: !isCurrent(site)};
  if (isCurrent(site) && PORTFOLIO_WIDE.includes(command)) {
    await checkDex(site, node);
    return {};
  }
  return readSite(site, node, takesDex(command));
}

export async function siteForCommand(site, node, command, market) {
  if (!COMMANDS.includes(command)) throw new Error(`there is no command ${command}`);
  if (command === 'buy' && !isCurrent(site)) throw new Error('buy requires a g0004 configuration');
  if (PORTFOLIO_WIDE.includes(command)) {
    if (market !== undefined) throw new Error(`${command} takes a portfolio, so it does not take --market`);
    return site;
  }
  return selectMarket(site, node, market);
}

/** The builders of the site's line and the curve as they name it. */
const curveOf = site => (site.terms ? [currentCurve, {offer: offerOfSite(site), epoch: site.epoch}]
  : [releasedCurve, {mint: site.mint, epoch: site.epoch}]);

function buyOnCurve(site, wallet, {net, maxSpend, minShares, userQuote, userShares}, {curve, mint, config}) {
  if (net === undefined || maxSpend === undefined || minShares === undefined) {
    throw new Error('buy needs --net, --max-spend and --min-shares');
  }
  const supply = need(mint && readMint(mint), 'the curve has no share mint').supply;
  let head = curve.headVersion;
  if (supply === 0n) {
    need(config?.owner === site.register, 'the Register config is missing');
    head = decodeConfig(config.data).headVersion;
  }
  const quote = quotePurchase(curve, {supply, head}, net);
  if (!quote.ok) throw new Error(`the curve takes no such purchase (${quote.refusal})`);
  if (quote.total > maxSpend || quote.minted < minShares) {
    throw new Error(`the purchase costs ${quote.total} and mints ${quote.minted}, outside --max-spend or --min-shares`);
  }
  return [currentCurve.buy(site, {offer: curve.offer, epoch: curve.epoch},
    {user: wallet, userShares, userQuote, net, maxSpend, minShares, release: quote.bound.release})];
}

/** A sale on the curve, with the least payment named; nothing for something only with flags 1. */
function sellOnCurve(site, wallet, {shares, held, minOut, flags, userQuote, userShares}, {curve, mint}) {
  const amount = shares ?? held;
  const supply = need(mint && readMint(mint), 'the coin has no share mint').supply;
  if (amount <= 0n || amount > supply) throw new Error('there are not that many shares');
  const pays = sale(curve, supply, amount);
  if (minOut === undefined) throw new Error(`name the least you take (--min): now ${amount} shares are paid ${pays}`);
  if (pays === 0n && flags !== 1) throw new Error(`${amount} shares are paid nothing and would be burned; name --flags 1 to accept that`);
  const [{sell}, named] = curveOf(site);
  return [sell({curve: site.curve, quoteMint: site.quoteMint, tokenProgram: site.tokenProgram}, named,
    {user: wallet, userShares, userQuote, shares: amount, minOut, acceptZero: flags === 1})];
}

/**
 * The instructions of `command`, to be signed by `wallet` alone. `args` holds what the command takes: `portfolio`,
 * `shares` (all of the named account when absent), `amount`, `minOut`, `maxForfeit`, `limit`, `nonce`, `lot`,
 * `flags`, and the token accounts `userQuote` and `userShares` where they are not the associated ones. `rent` is the
 * node's terms where the caller has read them.
 */
export async function exitInstructions(site, node, wallet, command, args = {}) {
  site = await siteForCommand(site, node, command, args.market);
  const found = await readFor(command, site, node, wallet, args);
  return instructionsFor(site, node, wallet, command, args, found);
}

async function instructionsFor(site, node, wallet, command, args, found) {
  if (found.released || found.older) site = {...site, line: RELEASED};
  args = {...args, rent: args.rent ?? await rentTerms(node)};
  const userQuote = args.userQuote ?? tokenAccountOf(wallet, site.quoteMint);
  if (PORTFOLIO_COMMANDS[command] && !found.released) {
    return PORTFOLIO_COMMANDS[command](site, node, wallet, {destination: userQuote, ...args}, found);
  }
  const curve = need(found.curve, 'the coin has no curve');
  if (command === 'reopen') {
    const [{reopen}, named] = curveOf(site);
    return [reopen({curve: site.curve}, named)];
  }
  const userShares = args.userShares ?? tokenAccountOf(wallet, curve.shareMint);
  if (command === 'buy') return buyOnCurve(site, wallet, {...args, userQuote, userShares}, found);
  if (command === 'sell') return sellOnCurve(site, wallet, {...args, held: balance(found.holder), userQuote, userShares}, found);
  const held = balance((await node.load([userShares]))[0]);
  const all = {...args, held, userQuote, userShares, named: {userQuote: args.userQuote, userShares: args.userShares}};
  if (found.released) return releasedInstructions(site, node, wallet, command, all, found.released);
  if (!POOL_COMMANDS[command]) throw new Error(`${command} is a command of the released line: this pool locks no shares`);
  const pool = need(found.pool, 'the coin has no market');
  return POOL_COMMANDS[command](site, node, wallet, all, pool, found.view ?? poolView(site, node, wallet, pool));
}

/**
 * Whether the market of the configuration has its lookup table, and if not the instructions that make it, for `wallet` to
 * sign alone: what a page offers beside an opening. `tableOfMarket` says what comes back.
 */
export async function marketTable(site, node, wallet, {market} = {}) {
  site = await siteForCommand(site, node, 'lookup-table', market);
  return tableOfMarket(site, node, wallet, await readFor('lookup-table', site, node, wallet, {}));
}

/**
 * The whole transaction of a command: the wallet's own token accounts that it names and the chain does not have yet are
 * created first. Where they do not fit beside the command and a priority fee, the transaction is theirs alone and
 * `accountsFirst` says so: the command is sent again after it. The rent is read once; `summary` and `funding` are read out
 * of the instructions themselves, and `args.maxRent` is the most rent in all. A command that values a pool gives `snapshot`,
 * the one reading that its signed `limits` and the figures of the summary both come from. Where `execute` gives
 * `pricesFirst`, the transaction only brings the price: send it, then ask again. `bound` is the request that the command
 * acts on: with it as `args.bound` the next transaction acts on the same one or on none.
 */
export async function transaction(site, node, wallet, command, args = {}) {
  site = await siteForCommand(site, node, command, args.market);
  // Chosen once, also where the answers of the node make it read twice.
  const choice = {bound: args.bound};
  return again(node, () => build(site, node, wallet, command, {...args, choice}));
}

async function build(site, node, wallet, command, args) {
  const found = await readFor(command, site, node, wallet, args);
  const rent = await rentTerms(node);
  if (found.pool) found.view = poolView(site, node, wallet, found.pool);
  const built = await instructionsFor(site, node, wallet, command, {...args, rent}, found);
  const {curve, pool, released, older} = found;
  if (!fits(built, wallet, 0, built.tables)) throw refusal('the transaction does not fit in 1232 bytes: nothing is sent');
  const missing = await missingAccounts(node, wallet, [site.quoteMint, ...(curve ? [curve.shareMint] : [])], built);
  const accountsFirst = missing.length > 0 && !fits([priorityFee(0n), ...missing, ...built], wallet, 0, built.tables);
  const instructions = accountsFirst ? missing : [...missing, ...built];
  const market = pool ?? released?.context;
  const scope = {coin: site.mint, ...(curve ? {curve: curve.key} : {dex: site.dex}),
    ...(market && {pool: market.pool, market: market.market})};
  const {summary, accounts} = await describe(site, node, instructions,
    {released: Boolean(released || older), scope, overtaken: curve?.overtaken === 1, marketState: pool?.found.state, snapshot: found.view?.snapshot, record: args.choice.record});
  if (built.unlooked) summary.push({does: built.unlooked});
  if (built.binds) summary.push({does: 'carries no assertion: the trade is bound by these', binds: built.binds});
  return {instructions, summary, funding: await fundingOf(node, rent, accounts, args.maxRent), ...(built.tables && !accountsFirst && {tables: built.tables}),
    ...(built.limits && !accountsFirst && {snapshot: Object.freeze({...await found.view.snapshot(), limits: Object.freeze(built.limits)})}),
    ...(accountsFirst && {accountsFirst: `this transaction only creates your token accounts, which do not fit beside \`${command}\`. `
      + `Send it, then send \`${command}\` again`}),
    ...(args.choice.bound && {bound: args.choice.bound}),
    ...(built.pricesFirst && {pricesFirst: built.pricesFirst}),
    ...(built.closesNothing && {closesNothing: built.closesNothing})};
}

/**
 * The creation of those of the wallet's own associated token accounts that `instructions` name and the chain does not
 * have. An account of somebody else is never among them: who executes for others pays for none, and what cannot be paid
 * out stays owed to its holder, who collects it.
 */
export async function missingAccounts(node, wallet, mints, instructions) {
  const named = new Set(instructions.flatMap(({keys}) => keys.map(({pubkey}) => pubkey)));
  const own = mints.filter(mint => named.has(tokenAccountOf(wallet, mint)));
  const existing = await node.load(own.map(mint => tokenAccountOf(wallet, mint)));
  return own.filter((_, i) => !existing[i]).map(mint => createTokenAccount(wallet, mint));
}
