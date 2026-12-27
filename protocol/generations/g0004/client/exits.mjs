// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The way out of everything a wallet holds in one coin, from what a public node answers. `holdings` of `holdings.mjs`
// says for each holding which command is next or what it waits for; `exitInstructions` builds that command. Nothing
// here signs, sends or asks a service. `site` is that of `site.mjs`. `node` is {load(addresses), list(program, size,
// offset, key), rent(size), clock(), simulate(instructions, payer, addresses)}: accounts as {owner, data} or null, the
// addresses of a program's accounts of that size with `key` at `offset`, lamports, {slot, now}, and {code, accounts}
// with the data of the accounts behind the instructions.
import {reopen, sell} from '../../g0003/client/instructions/curve.mjs';
import {sale} from './curve-sale.mjs';
import {POOL_COMMANDS} from './pool-commands.mjs';
import {PORTFOLIO_COMMANDS} from './portfolio-commands.mjs';
import {need} from './refreshed.mjs';
import {releasedInstructions} from './released.mjs';
import {balance, readSite, tokenAccountOf} from './site.mjs';
import {readMint} from './token-accounts.mjs';

export {createTokenAccount, readSite, tokenAccountOf} from './site.mjs';
export {withdrawable} from './refreshed.mjs';

export const COMMANDS = ['sell', 'reopen', ...Object.keys(PORTFOLIO_COMMANDS), ...Object.keys(POOL_COMMANDS)];

/** A sale on the curve, with the least payment named; nothing for something only with flags 1. */
async function sellOnCurve(site, node, wallet, {shares, held, minOut, flags, userQuote, userShares}, curve) {
  const amount = shares ?? held;
  const [mint] = await node.load([curve.shareMint]);
  const supply = need(mint && readMint(mint), 'the coin has no share mint').supply;
  if (amount <= 0n || amount > supply) throw new Error('there are not that many shares');
  const pays = sale(curve, supply, amount);
  if (minOut === undefined) throw new Error(`name the least you take (--min): now ${amount} shares are paid ${pays}`);
  if (pays === 0n && flags !== 1) throw new Error(`${amount} shares are paid nothing and would be burned; name --flags 1 to accept that`);
  return [sell({curve: site.curve, quoteMint: site.quoteMint, tokenProgram: site.tokenProgram}, {mint: site.mint, epoch: site.epoch},
    {user: wallet, userShares, userQuote, shares: amount, minOut, acceptZero: flags === 1})];
}

/**
 * The instructions of `command`, to be signed by `wallet` alone. `args` holds what the command takes: `portfolio`,
 * `shares` (all of the named account when absent), `amount`, `minOut`, `maxForfeit`, `limit`, `nonce`, `lot`,
 * `flags`, and the token accounts `userQuote` and `userShares` where they are not the associated ones. The lamports
 * that the instructions have the wallet fund are listed in `funding` of the result.
 */
export async function exitInstructions(site, node, wallet, command, args = {}) {
  if (!COMMANDS.includes(command)) throw new Error(`there is no command ${command}`);
  const found = await readSite(site, node);
  const userQuote = args.userQuote ?? tokenAccountOf(wallet, site.quoteMint);
  if (PORTFOLIO_COMMANDS[command]) return PORTFOLIO_COMMANDS[command](site, node, wallet, {destination: userQuote, ...args}, found);
  const curve = need(found.curve, 'the coin has no curve');
  if (command === 'reopen') return [reopen({curve: site.curve}, {mint: site.mint, epoch: site.epoch})];
  const userShares = args.userShares ?? tokenAccountOf(wallet, curve.shareMint);
  const held = balance((await node.load([userShares]))[0]);
  const all = {...args, held, userQuote, userShares, named: {userQuote: args.userQuote, userShares: args.userShares}};
  if (command === 'sell') return sellOnCurve(site, node, wallet, all, curve);
  if (found.released) return releasedInstructions(site, node, wallet, command, all, found.released);
  return POOL_COMMANDS[command](site, node, wallet, all, need(found.pool, 'the coin has no market'));
}
