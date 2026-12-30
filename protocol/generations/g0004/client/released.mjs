// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The shares of the released line's pool: redeemed by request while its market runs, to move to a newer pool with
// `request-deposit`, and directly once it has ended. Built and read with that line's client, whose layouts differ.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {lotAddress, lpRequestAddress} from '../../g0003/client/addresses.mjs';
import {readMarket, readPortfolio} from '../../g0003/client/core-accounts.mjs';
import {endBlockers, endInstructions, endStep} from './released-end.mjs';
import * as lp from '../../g0003/client/instructions/lp.mjs';
import {refreshPortfolio} from '../../g0003/client/instructions/market.mjs';
import {poolValues} from '../../g0003/client/pool-values.mjs';
import {values as releasedPolicy} from '../../g0003/sources/policy/commitment.mjs';
import {freeLot} from './lots.mjs';
import {RECORD_OWNER, RECORD_SIZE, readRecord} from './pool-accounts.mjs';
import {REQUEST_STATE} from './pool-accounts.mjs';
import {ownRequest} from './pool-commands.mjs';
import {PORTFOLIO_COMMANDS} from './portfolio-commands.mjs';
import {lotRow} from './released-portfolio.mjs';
import {refuseOther, requestFor, requestRows} from './requests.mjs';
import {newest, readable} from './reads.mjs';
import {need} from './refreshed.mjs';
import {balance, heldBack, readReleasedPool, tokenAccountOf, tokenAccounts} from './site.mjs';
import {readMint} from './token-accounts.mjs';

/** The released line's redemption flags, and the slots from which its requests can only be returned. */
export const RELEASED_FLAGS = {acceptZero: 1, noLock: 4};
const RELEASED_WINDOW = BigInt(releasedPolicy().find(([name]) => name === 'LP_EXPIRY_SLOTS')[1]);
/** The steps of an ended market; all but the last need no request and anyone may send them. */
const END_COMMANDS = ['wind-down', 'clear', 'claim', 'resolve', 'settle-locked', 'settle-fees', 'redeem'];
/** Those of a portfolio, which are this line's with the released layouts and instructions. */
const PORTFOLIO = ['close', 'withdraw', 'refresh'];
export const RELEASED_COMMANDS = ['request-redeem', 'execute', 'cancel', 'collect', 'collect-locked', ...PORTFOLIO, ...END_COMMANDS];

/** What the redemption would give at the pool's refreshed state, by the released Wrapper's arithmetic. */
async function figures(node, wallet, c, named, userShares, flags) {
  // The pool's record, its share supply, its portfolio, the market and the holder's shares, all of one answer of the node or
  // of one simulation.
  const addresses = [c.pool, c.shareMint, c.market, c.portfolio, ...(named === undefined ? [userShares] : [])];
  let [record, mint, market, portfolio, holder] = await node.load(addresses);
  let state = readMarket(market, c.core);
  if (state.state === 'active' && readPortfolio(portfolio, c.core)?.legs.length) {
    const {code, accounts} = await node.simulate([refreshPortfolio(c, c.portfolio)], wallet, addresses);
    if (code !== null) return `the figures cannot be told: the refresh of the pool could not be simulated (${code})`;
    if (!addresses.slice(0, 4).every((_, i) => accounts[i])) return 'the figures cannot be told: the simulation does not show all accounts of the pool';
    [record, mint, market, portfolio, holder] = [record, mint, market, portfolio, holder].map((one, i) => one && {owner: one.owner, data: need(accounts[i], 'the simulated state cannot be read')});
    state = readMarket(market, c.core);
  }
  const shares = named ?? balance(holder);
  const held = readPortfolio(portfolio, c.core);
  if (!held) return 'the figures cannot be told: the portfolio of the pool cannot be read';
  const values = poolValues({pool: readable(readReleasedPool(record, c.wrapper), 'a pool'), shareSupply: readMint(mint).supply, market: state, portfolio: held});
  if (!values) return 'the figures cannot be told in this state of the pool';
  const {ordinary, total, equity, available, pendingProfit} = values;
  const paid = equity === 0n || ordinary * equity <= available * total ? shares
    : [shares, shares * available * total / (ordinary * equity)].sort((a, b) => (a < b ? -1 : 1))[0];
  const lock = shares - paid;
  const locked = lock === 0n ? '' : ` and ${lock} shares would stay${flags & RELEASED_FLAGS.noLock ? ', so all or nothing returns everything' : ' locked'}`;
  return `now ${shares} shares would pay ${paid * equity / total}, giving up ${paid * pendingProfit / total} of unpaid gain${locked}`;
}

/** The wallet's records of one kind in the released pool, each with its address. */
async function mine(site, node, wallet, key, kind) {
  return (await newest(node, await node.list(site.wrapper, RECORD_SIZE[kind], RECORD_OWNER[kind], wallet)))
    .map(account => ({address: account.address, ...decodeAccount(kind === 'lot' ? 'lot' : 'lpRequest', account.data)}))
    .filter(found => found.pool === key);
}

/** The request of this number, read at its address so that no listing is needed; empty where there is none. */
async function numbered(site, node, wallet, key, nonce) {
  const address = lpRequestAddress(site.wrapper, key, wallet, nonce);
  const [account] = await node.load([address]);
  return readRecord('request', account, site.wrapper)
    ? [ownRequest({address, ...decodeAccount('lpRequest', account.data)}, key, wallet)] : [];
}

/** The instruction that executes a request of the released pool. */
function execution(site, c, key, wallet, record) {
  const lot = lp.reservesLot(record) ? lotAddress(site.wrapper, key, record.user, record.lot) : null;
  return lp.executeLpRequest(c, {payer: wallet, request: record.address, record, lot});
}

/** The row of one share account: the next step towards its money, which depends on how the market stands. */
async function shareRow(site, node, wallet, c, market, clock, rent, {address, amount, account}) {
  const row = {holding: 'pool shares', amount, state: `pool shares of the released line, market ${market.state}`, send: null, waits: null, account: address};
  const [quote] = await node.load([tokenAccountOf(wallet, c.quoteMint)]);
  const held = heldBack(account) ?? (quote ? heldBack(quote) : null);
  if (held) return {...row, waits: {reason: held}};
  if (market.state === 'active' && clock.slot - market.lastOracleSlot <= market.maxStaleness) return {...row, send: 'request-redeem'};
  return {...row, ...await endStep(site, node, wallet, c, market, {shares: amount, held: amount, userShares: address,
    userQuote: tokenAccountOf(wallet, c.quoteMint), rent})};
}

/** The shares, requests and locked shares of the released pool. */
export async function releasedHoldings(site, node, wallet, {record, key, context}, clock, rent) {
  const c = {...context, record};
  const [price, mintRef, account] = await node.load([c.price, c.mintRef, c.market]);
  const market = readMarket(account, c.core);
  const found = [];
  for (const shares of await tokenAccounts(node, wallet, record.shareMint)) {
    found.push(await shareRow(site, node, wallet, c, market, clock, rent, shares));
  }
  for (const request of await mine(site, node, wallet, key, 'request')) {
    const trial = () => node.simulate([execution(site, c, key, wallet, request)], wallet, [request.address]);
    found.push(...await requestRows({price, mintRef}, market.state, request.address, request, clock, trial, RELEASED_WINDOW));
  }
  const blockers = found.some(row => row.holding === 'pool shares') ? await endBlockers(site, node, c, market) : [];
  for (const lot of await mine(site, node, wallet, key, 'lot')) {
    if (lot.lock > 0n && !lot.used) found.push(await lotRow(site, node, wallet, c, market, clock, rent, lot));
  }
  return blockers.length ? found.map(row => (row.holding === 'pool shares' ? {...row, blockers} : row)) : found;
}

export async function releasedInstructions(site, node, wallet, command, args, {record, key, context}) {
  if (!RELEASED_COMMANDS.includes(command)) throw new Error(`a pool of the released line is left with ${RELEASED_COMMANDS.join(', ')}; `
    + `this client does not do ${command} there`);
  const c = {...context, record};
  const {userQuote, userShares, held, named, rent} = args;
  if (END_COMMANDS.includes(command)) return endInstructions(site, node, wallet, command, args, c);
  if (PORTFOLIO.includes(command)) return PORTFOLIO_COMMANDS[command](site, node, wallet, {destination: userQuote, ...args}, {pool: c});
  if (command === 'collect-locked') {
    const chosen = args.lot ?? args.choice?.lot;
    const lots = await mine(site, node, wallet, key, 'lot');
    // A lot is settled by the pool's lock epoch as it is now, not as it was before the lots were read.
    const [pool] = await node.load([key]);
    const {lockEpoch} = readable(readReleasedPool(pool, site.wrapper), 'a pool');
    const settled = lots
      .filter(lot => lot.lock > 0n && !lot.used && lot.epoch < lockEpoch && (chosen === undefined || lot.number === chosen));
    if (settled.length !== 1) {
      throw new Error(settled.length ? `several lots are settled: name one with --lot (${settled.map(lot => lot.number).join(', ')})`
        : 'there is no settled lot to collect: status names what it waits for');
    }
    if (args.choice) args.choice.lot = settled[0].number;
    return [lp.collectLocked(c, {holder: wallet, holderQuote: userQuote, epoch: settled[0].epoch, lot: settled[0].number})];
  }
  if (command === 'request-redeem') {
    const shares = args.shares ?? held;
    const flags = args.flags ?? RELEASED_FLAGS.noLock;
    if (args.slippage !== undefined) throw new Error('a pool of the released line takes no --slippage: name --min and --max-forfeit');
    if (args.minOut === undefined || args.maxForfeit === undefined) {
      throw new Error('name the least you take (--min) and the most unpaid gain you give up (--max-forfeit): '
        + `${await figures(node, wallet, c, args.shares, userShares, flags)}`);
    }
    const requests = await mine(site, node, wallet, key, 'request');
    let nonce = args.nonce ?? 0;
    while (args.nonce === undefined && requests.some(request => request.nonce === nonce)) nonce += 1;
    const locks = !(flags & RELEASED_FLAGS.noLock);
    const lot = args.lot ?? (locks ? freeLot({lots: await mine(site, node, wallet, key, 'lot'), requests}) : 0);
    return [lp.requestRedeem(c, {user: wallet, userQuote, userShares, shares, minOut: args.minOut, flags, lot, nonce,
      maxForfeit: args.maxForfeit, rentBase: rent.base, rentPerByte: rent.perByte})];
  }
  const state = command === 'collect' ? REQUEST_STATE.collectible : REQUEST_STATE.pending;
  const found = await requestFor(args.choice, state, args.nonce, {all: () => mine(site, node, wallet, key, 'request'),
    numbered: number => numbered(site, node, wallet, key, number)});
  const request = found.address;
  if (command === 'collect') return [lp.collectRequest(c, {owner: wallet, request, quoteAccount: userQuote, shareAccount: userShares})];
  const deposit = found.kind === 0;
  refuseOther(command, named, found, command === 'cancel' ? (deposit ? 'userQuote' : 'userShares') : undefined);
  if (command === 'execute') return [execution(site, c, key, wallet, found)];
  const lot = lp.reservesLot(found) ? lotAddress(site.wrapper, key, found.user, found.lot) : null;
  return [lp.cancelLpRequest(c, {caller: wallet, request, record: found, lot, destination: deposit ? named.userQuote : named.userShares})];
}
