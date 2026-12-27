// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The way out of the released line's pool towards this line's: a redemption there, built with that line's client,
// before `request-deposit` here. Its records and accounts differ from this line's, so they are read with its layouts.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {lotAddress, lpRequestAddress} from '../../g0003/client/addresses.mjs';
import {readMarket, readPortfolio} from '../../g0003/client/core-accounts.mjs';
import * as lp from '../../g0003/client/instructions/lp.mjs';
import {refreshPortfolio} from '../../g0003/client/instructions/market.mjs';
import {poolValues} from '../../g0003/client/pool-values.mjs';
import {freeLot} from './lots.mjs';
import {RECORD_OWNER, RECORD_SIZE} from './pool-accounts.mjs';
import {REDEEM_FLAGS} from './pool-values.mjs';
import {rentOf} from './rent.mjs';
import {readMint} from './token-accounts.mjs';

export const RELEASED_COMMANDS = ['request-redeem', 'execute', 'cancel', 'collect'];

/** What the redemption would give at the pool's refreshed state, by the released Wrapper's arithmetic. */
async function figures(node, wallet, c, shares, flags) {
  const [mint, market] = await node.load([c.shareMint, c.market]);
  const state = readMarket(market, c.core);
  const [portfolio] = await node.load([c.portfolio]);
  let pool = portfolio;
  if (state.state === 'active' && readPortfolio(portfolio, c.core).legs.length) {
    const {code, accounts} = await node.simulate([refreshPortfolio(c, c.portfolio)], wallet, [c.portfolio]);
    if (code === null) pool = {owner: c.core, data: accounts[0]};
  }
  const values = poolValues({pool: c.record, shareSupply: readMint(mint).supply, market: state, portfolio: readPortfolio(pool, c.core)});
  if (!values) return 'the figures cannot be told in this state of the pool';
  const {ordinary, total, equity, available, pendingProfit} = values;
  const paid = equity === 0n || ordinary * equity <= available * total ? shares
    : [shares, shares * available * total / (ordinary * equity)].sort((a, b) => (a < b ? -1 : 1))[0];
  const lock = shares - paid;
  const locked = lock === 0n ? '' : ` and ${lock} shares would stay${flags & REDEEM_FLAGS.noLock ? ', so all or nothing returns everything' : ' locked'}`;
  return `now ${shares} shares would pay ${paid * equity / total}, giving up ${paid * pendingProfit / total} of unpaid gain${locked}`;
}

export async function releasedInstructions(site, node, wallet, command, args, {record, key, context}) {
  if (!RELEASED_COMMANDS.includes(command)) throw new Error(`a pool of the released line is left with ${RELEASED_COMMANDS.join(', ')}; `
    + 'everything else is that line\'s client');
  const c = {...context, record};
  const {userQuote, userShares, held, named} = args;
  if (command === 'request-redeem') {
    const shares = args.shares ?? held;
    const flags = args.flags ?? REDEEM_FLAGS.noLock;
    if (args.minOut === undefined || args.maxForfeit === undefined) {
      throw new Error('name the least you take (--min) and the most unpaid gain you give up (--max-forfeit): '
        + `${await figures(node, wallet, c, shares, flags)}`);
    }
    const mine = async kind => {
      const addresses = await node.list(site.wrapper, RECORD_SIZE[kind], RECORD_OWNER[kind], wallet);
      const accounts = await node.load(addresses);
      return accounts.filter(account => account?.owner === site.wrapper)
        .map(account => decodeAccount(kind === 'lot' ? 'lot' : 'lpRequest', account.data)).filter(found => found.pool === key);
    };
    const requests = await mine('request');
    let nonce = args.nonce ?? 0;
    while (args.nonce === undefined && requests.some(request => request.nonce === nonce)) nonce += 1;
    const locks = !(flags & REDEEM_FLAGS.noLock);
    const lot = args.lot ?? (locks ? freeLot({lots: await mine('lot'), requests}) : 0);
    const base = await rentOf(node, 0);
    const built = [lp.requestRedeem(c, {user: wallet, userQuote, userShares, shares, minOut: args.minOut, flags, lot, nonce,
      maxForfeit: args.maxForfeit, rentBase: base, rentPerByte: await rentOf(node, 1) - base})];
    built.funding = [{for: 'request', lamports: await rentOf(node, RECORD_SIZE.request)},
      ...(locks ? [{for: 'lot', lamports: await rentOf(node, RECORD_SIZE.lot)}] : [])];
    return built;
  }
  const nonce = args.nonce ?? 0;
  const request = lpRequestAddress(site.wrapper, key, wallet, nonce);
  const [account] = await node.load([request]);
  if (account?.owner !== site.wrapper) throw new Error('there is no such request');
  const found = decodeAccount('lpRequest', account.data);
  if (command === 'collect') return [lp.collectRequest(c, {owner: wallet, request, quoteAccount: userQuote, shareAccount: userShares})];
  const lot = lp.reservesLot(found) ? lotAddress(site.wrapper, key, found.user, found.lot) : null;
  const destination = found.kind === 0 ? named.userQuote : named.userShares;
  return [command === 'execute' ? lp.executeLpRequest(c, {payer: wallet, request, record: found, lot})
    : lp.cancelLpRequest(c, {caller: wallet, request, record: found, lot, destination})];
}
