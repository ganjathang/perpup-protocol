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
import {described} from './pool-commands.mjs';
import {REQUEST_STATE} from './pool-accounts.mjs';
import {encodedRent, rentTerms} from './rent.mjs';
import {chooseRequest, collectSummary, refuseOther, requestRows, requestSummary} from './requests.mjs';
import {tokenAccounts} from './site.mjs';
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
    if (code !== null) return `the figures cannot be told: the refresh of the pool could not be simulated (${code})`;
    pool = {owner: c.core, data: accounts[0]};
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

/** The wallet's records of one kind in the released pool, each with its address. */
async function mine(site, node, wallet, key, kind) {
  const addresses = await node.list(site.wrapper, RECORD_SIZE[kind], RECORD_OWNER[kind], wallet);
  const accounts = await node.load(addresses);
  return addresses.map((address, i) => accounts[i]?.owner === site.wrapper
    && {address, ...decodeAccount(kind === 'lot' ? 'lot' : 'lpRequest', accounts[i].data)}).filter(found => found && found.pool === key);
}

/** The instruction that executes a request of the released pool. */
function execution(site, c, key, wallet, record) {
  const lot = lp.reservesLot(record) ? lotAddress(site.wrapper, key, record.user, record.lot) : null;
  return lp.executeLpRequest(c, {payer: wallet, request: record.address, record, lot});
}

/**
 * The shares and requests of the released pool, which this client can move. What else the wallet holds there is told by
 * that line's own client, and the last row says so.
 */
export async function releasedHoldings(site, node, wallet, {record, key, context}, clock) {
  const c = {...context, record};
  const found = (await tokenAccounts(node, wallet, record.shareMint)).map(({address, amount}) => (
    {holding: 'pool shares', amount, state: 'pool shares of the released line', send: 'request-redeem', waits: null, account: address}));
  const [price, mintRef, market] = await node.load([c.price, c.mintRef, c.market]);
  for (const request of await mine(site, node, wallet, key, 'request')) {
    const trial = async () => (await node.simulate([execution(site, c, key, wallet, request)], wallet, [request.address])).code;
    found.push(...await requestRows({price, mintRef}, readMarket(market, c.core).state, request.address, request, clock, trial));
  }
  return [...found, {holding: 'everything else in the released line', amount: null, state: 'not read', send: null,
    waits: {reason: 'positions, free trading money and locked shares of the released line are told and moved by its own client'}}];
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
    const requests = await mine(site, node, wallet, key, 'request');
    let nonce = args.nonce ?? 0;
    while (args.nonce === undefined && requests.some(request => request.nonce === nonce)) nonce += 1;
    const locks = !(flags & REDEEM_FLAGS.noLock);
    const lot = args.lot ?? (locks ? freeLot({lots: await mine(site, node, wallet, key, 'lot'), requests}) : 0);
    const terms = await rentTerms(node);
    const built = [lp.requestRedeem(c, {user: wallet, userQuote, userShares, shares, minOut: args.minOut, flags, lot, nonce,
      maxForfeit: args.maxForfeit, rentBase: terms.base, rentPerByte: terms.perByte})];
    return described(built, {gives: `${shares} shares from ${userShares}`, leastReceived: `${args.minOut} USDC base units`,
      mostUnpaidGainGivenUp: args.maxForfeit, flags, paidTo: userQuote, sharesReturnedTo: userShares, nonce,
      request: lpRequestAddress(site.wrapper, key, wallet, nonce), ...(locks && {lot, lotAccount: lotAddress(site.wrapper, key, wallet, lot)})},
    [{for: 'request', size: RECORD_SIZE.request}, ...(locks ? [{for: 'lot', size: RECORD_SIZE.lot}] : [])]);
  }
  const state = command === 'collect' ? REQUEST_STATE.collectible : REQUEST_STATE.pending;
  const found = chooseRequest(await mine(site, node, wallet, key, 'request'), state, args.nonce);
  const request = found.address;
  if (command === 'collect') {
    return described([lp.collectRequest(c, {owner: wallet, request, quoteAccount: userQuote, shareAccount: userShares})],
      collectSummary(found, userQuote, userShares));
  }
  const deposit = found.kind === 0;
  refuseOther(command, named, found, command === 'cancel' ? (deposit ? 'userQuote' : 'userShares') : undefined);
  if (command === 'execute') return described([execution(site, c, key, wallet, found)], requestSummary(found));
  const lot = lp.reservesLot(found) ? lotAddress(site.wrapper, key, found.user, found.lot) : null;
  const destination = deposit ? named.userQuote : named.userShares;
  return described([lp.cancelLpRequest(c, {caller: wallet, request, record: found, lot, destination})],
    {returns: `${found.amount} ${deposit ? 'USDC base units' : 'shares'}`, to: destination ?? (deposit ? found.quoteAccount : found.shareAccount),
      nonce: found.nonce, request});
}
