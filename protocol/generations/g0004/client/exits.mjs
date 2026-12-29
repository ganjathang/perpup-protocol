// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The way out of everything a wallet holds in one coin, from what a public node answers. `holdings` of `holdings.mjs`
// says for each holding which command is next or what it waits for; `exitInstructions` builds that command. Nothing
// here signs, sends or asks a service. `site` is that of `site.mjs`. `node` is {load(addresses), list(program, size,
// offset, key), rent(size), clock(), simulate(instructions, payer, addresses)}: accounts as {owner, data} or null, the
// accounts of a program of that size with `key` at `offset` as {address, owner, data}, lamports, {slot, now}, and {code, accounts}
// with the data of the accounts behind the instructions.
import * as releasedCurve from '../../g0003/client/instructions/curve.mjs';
import * as currentCurve from './instructions/curve.mjs';
import {sale} from './curve-sale.mjs';
import {POOL_COMMANDS} from './pool-commands.mjs';
import {PORTFOLIO_COMMANDS} from './portfolio-commands.mjs';
import {need} from './refreshed.mjs';
import {RELEASED} from './lines.mjs';
import {releasedInstructions} from './released.mjs';
import {describe} from './summary.mjs';
import {fundingOf, rentTerms} from './rent.mjs';
import {again} from './reads.mjs';
import {balance, createTokenAccount, offerOfSite, readCurve, readSite, tokenAccountOf} from './site.mjs';
import {readMint} from './token-accounts.mjs';

export {createTokenAccount, readSite, tokenAccountOf} from './site.mjs';
export {withdrawable} from './refreshed.mjs';

/** Every command with the options that it takes; `status` takes none. */
export const OPTIONS = {
  status: [],
  sell: ['shares', 'min', 'flags', 'quote-account', 'share-account'],
  reopen: [],
  withdraw: ['portfolio', 'amount', 'quote-account'],
  refresh: ['portfolio'], close: ['portfolio', 'amount', 'limit'],
  clear: ['portfolio'],
  liquidate: ['portfolio'],
  claim: ['portfolio'],
  'wind-down': [],
  resolve: [],
  'request-redeem': ['shares', 'min', 'max-forfeit', 'flags', 'lot', 'nonce', 'quote-account', 'share-account'],
  'request-deposit': ['amount', 'min', 'nonce', 'quote-account', 'share-account'],
  execute: ['nonce', 'quote-account', 'share-account'],
  cancel: ['nonce', 'quote-account', 'share-account'],
  collect: ['nonce', 'quote-account', 'share-account'],
  'settle-fees': [],
  price: [],
  'settle-locked': [],
  'collect-locked': ['lot', 'quote-account'],
  redeem: ['shares', 'min', 'flags', 'quote-account', 'share-account'],
};
export const COMMANDS = Object.keys(OPTIONS).filter(command => command !== 'status');

/** The commands whose instructions name the curve alone. */
const CURVE_ONLY = ['sell', 'reopen'];
/** Those whose instructions name no DEX, in both lines and in this line alone. */
const NO_DEX = ['request-redeem', 'request-deposit', 'cancel', 'collect', 'collect-locked', 'wind-down'];
const NO_DEX_CURRENT = ['clear', 'claim', 'resolve'];
const takesDex = command => line => !(NO_DEX.includes(command) || (line === 'current' && NO_DEX_CURRENT.includes(command)));
const readFor = async (command, site, node) => (CURVE_ONLY.includes(command)
  ? {curve: await readCurve(site, node)} : readSite(site, node, takesDex(command)));

/** The builders of the site's line and the curve as they name it. */
const curveOf = site => (site.terms ? [currentCurve, {offer: offerOfSite(site), epoch: site.epoch}]
  : [releasedCurve, {mint: site.mint, epoch: site.epoch}]);

/** A sale on the curve, with the least payment named; nothing for something only with flags 1. */
async function sellOnCurve(site, node, wallet, {shares, held, minOut, flags, userQuote, userShares}, curve) {
  const amount = shares ?? held;
  const [mint] = await node.load([curve.shareMint]);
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
  if (!COMMANDS.includes(command)) throw new Error(`there is no command ${command}`);
  const found = await readFor(command, site, node);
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
  const held = balance((await node.load([userShares]))[0]);
  const all = {...args, held, userQuote, userShares, named: {userQuote: args.userQuote, userShares: args.userShares}};
  if (command === 'sell') return sellOnCurve(site, node, wallet, all, curve);
  if (found.released) return releasedInstructions(site, node, wallet, command, all, found.released);
  if (!POOL_COMMANDS[command]) throw new Error(`${command} is a command of the released line: this pool locks no shares`);
  return POOL_COMMANDS[command](site, node, wallet, all, need(found.pool, 'the coin has no market'));
}

/**
 * The whole transaction of a command: the wallet's own token accounts that it names and the chain does not have yet are
 * created first. The rent is read once; `summary` and `funding` are read out of the instructions themselves, and
 * `args.maxRent` is the most rent in all.
 */
export const transaction = (site, node, wallet, command, args = {}) =>
  again(node, () => build(site, node, wallet, command, args));

async function build(site, node, wallet, command, args) {
  const rent = await rentTerms(node);
  const built = await exitInstructions(site, node, wallet, command, {...args, rent});
  const {curve, released, older} = await readFor(command, site, node);
  const named = new Set(built.flatMap(instruction => instruction.keys.map(({pubkey}) => pubkey)));
  const mints = [site.quoteMint, ...(curve ? [curve.shareMint] : [])].filter(mint => named.has(tokenAccountOf(wallet, mint)));
  const existing = await node.load(mints.map(mint => tokenAccountOf(wallet, mint)));
  const instructions = [...mints.filter((_, i) => !existing[i]).map(mint => createTokenAccount(wallet, mint)), ...built];
  const {summary, accounts} = await describe(site, node, instructions, {released: Boolean(released || older)});
  return {instructions, summary, funding: await fundingOf(node, rent, accounts, args.maxRent),
    ...(built.closesNothing && {closesNothing: built.closesNothing})};
}
