// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a pool. Nothing that gives something up is signed without the holder's figures: a redemption names its
// least payment and the most unpaid gain it gives up, and is in full or nothing unless `flags` says otherwise.
import {requestAddress} from './addresses.mjs';
import * as lp from './instructions/lp.mjs';
import {RECORD_OWNER, RECORD_SIZE, REQUEST_KIND, REQUEST_STATE, readRecord} from './pool-accounts.mjs';
import {REDEEM_FLAGS, depositOutcome, lastShares, poolValues, redemptionOutcome, resolvedRedemption} from './pool-values.mjs';
import {Incomplete, newest, readable} from './reads.mjs';
import {need, portfolioAfter, portfolioOf, refreshed} from './refreshed.mjs';
import {encodedRent} from './rent.mjs';
import {chooseRequest, refuseOther} from './requests.mjs';
import {tokenAccountOf, usable} from './site.mjs';

const U64 = (1n << 64n) - 1n;

/** The wallet's records of one kind in this pool. */
export async function recordsOf(site, node, kind, poolKey, wallet) {
  return (await newest(node, await node.list(site.wrapper, RECORD_SIZE[kind], RECORD_OWNER[kind], wallet)))
    .map(account => ({address: account.address, ...readable(readRecord(kind, account, site.wrapper), 'a record')}))
    .filter(record => record.pool === poolKey);
}

/** The first request number of the wallet that no request has. */
async function freeNonce(site, node, pool, wallet) {
  const taken = new Set((await recordsOf(site, node, 'request', pool.pool, wallet)).map(({nonce}) => nonce));
  let nonce = 0;
  while (taken.has(nonce)) nonce += 1;
  return nonce;
}

/** The pool's money at its recorded mark after refreshing its portfolio and accounting for fee settlement. */
export async function currentPoolValues(site, node, wallet, pool) {
  let {portfolio} = pool.inputs;
  const unavailable = reason => ({reason});
  if (pool.found.state !== 'active' || !portfolio || portfolio.dex !== pool.dex
      || portfolio.legs.length > 1 || portfolio.legs.some(leg => leg.market !== pool.market)) {
    return unavailable('the figures cannot be told in this state of the pool');
  }
  if (portfolio.legs.length) {
    const before = await portfolioOf(site, node, pool.portfolio);
    const now = await refreshed(site, node, wallet, [before], [pool.portfolio]);
    if (now.code !== null) return unavailable(`the refresh of the pool could not be simulated (${now.code})`);
    portfolio = portfolioAfter(site, now.accounts[0]);
  }
  return {values: poolValues({...pool.inputs, portfolio})};
}

export async function depositPreview(site, node, wallet, pool, record) {
  const {values, reason} = await currentPoolValues(site, node, wallet, pool);
  if (!values) return {unavailable: reason};
  const {minted, cost, returned, returnReason} = depositOutcome(values, record);
  return {sharesMinted: minted, costUsdcBaseUnits: cost, returnedUsdcBaseUnits: returned, ...(returnReason && {returnReason})};
}

function lastShareNotice(values, burned, shares) {
  const last = lastShares(values, burned, shares);
  if (!last) return null;
  const asset = values.profit === 0n ? 'the buffer' : last.buffer === 0n ? 'unpaid gain' : 'unpaid gain and the buffer';
  return {
    message: `Burning the last shares leaves no holder for ${asset}, which can go to the treasury after resolution.`,
    suggestedSharesToKeep: last.keep, keepSuggestionCapped: last.capped,
  };
}

/** A priced redemption at the recorded mark, with the packet's limits applied. */
export async function redemptionPreview(site, node, wallet, pool, limits) {
  const {shares} = limits;
  const {values, reason} = await currentPoolValues(site, node, wallet, pool);
  if (!values || shares === 0n || shares > values.total) {
    return {unavailable: reason ?? 'the requested shares are outside the current supply'};
  }
  const {burned, kept, pay, fee, givenUp, returnReason} = redemptionOutcome(values, limits);
  if (returnReason) {
    return {sharesBurned: 0n, sharesKept: shares, paymentUsdcBaseUnits: 0n, exitFeeUsdcBaseUnits: 0n,
      unpaidGainGivenUpUsdcBaseUnits: 0n, bufferGivenUpUsdcBaseUnits: 0n, returnReason};
  }
  const notice = lastShareNotice(values, burned, shares);
  return {sharesBurned: burned, sharesKept: kept, paymentUsdcBaseUnits: pay, exitFeeUsdcBaseUnits: fee,
    unpaidGainGivenUpUsdcBaseUnits: givenUp.unpaidProfit, bufferGivenUpUsdcBaseUnits: givenUp.buffer,
    ...(notice && {lastShareWarning: notice})};
}

/** What the redemption would give at the pool's refreshed state, for a holder who has not named the bounds yet. */
async function redemptionFigures(site, node, wallet, pool, shares, flags) {
  const {values, reason} = await currentPoolValues(site, node, wallet, pool);
  if (!values || shares === 0n || shares > values.total) return reason ?? 'the requested shares are outside the current supply';
  const {burned, kept, pay, fee, givenUp, returned} = redemptionOutcome(values, {shares, minOut: 0n, flags, maxForfeit: U64});
  const notice = returned ? null : lastShareNotice(values, burned, shares);
  const all = flags & REDEEM_FLAGS.takeFree ? '' : ', so in full or nothing returns everything (--flags 2 takes what is free)';
  const rest = kept === 0n ? '' : `. Only ${burned} of the shares are free now and ${kept} would stay yours${all}`;
  return `now ${burned} shares would pay ${pay} after the exit fee of ${fee}, giving up ${givenUp.unpaidProfit} of unpaid gain and `
    + `${givenUp.buffer} of the buffer${rest}. Name both figures for all ${shares} shares: a part is held to the same rate`
    + (notice ? `. ${notice.message} Keep ${notice.suggestedSharesToKeep} shares to leave a holder.` : '');
}

/** A request read at the address that pool, wallet and number give has to say the same itself. */
export function ownRequest(record, pool, wallet) {
  if (record.pool !== pool || record.user !== wallet) throw new Incomplete('the node gave a request of another pool or wallet');
  return record;
}

/**
 * The request that `command` acts on: the one named, read at its address so that no listing is needed, or the only one
 * in that state among those listed.
 */
async function requestOf(site, node, wallet, pool, state, nonce) {
  if (nonce === undefined) return chooseRequest(await recordsOf(site, node, 'request', pool.pool, wallet), state, nonce);
  const address = requestAddress(site.wrapper, pool.pool, wallet, nonce);
  const [account] = await node.load([address]);
  const record = readRecord('request', account, site.wrapper);
  return chooseRequest(record ? [ownRequest({address, ...record}, pool.pool, wallet)] : [], state, nonce);
}

/** `rent` is the node's terms, read once for the transaction. */
export const POOL_COMMANDS = {
  'request-redeem': async (site, node, wallet, {shares, held, minOut, maxForfeit, lot, nonce, flags, rent, userQuote, userShares}, pool) => {
    const amount = shares ?? held;
    const chosen = flags ?? 0;
    if (lot !== undefined) throw new Error('this pool has no lots: request-redeem does not take --lot here');
    if (!Number.isInteger(chosen) || chosen < 0 || chosen > (REDEEM_FLAGS.acceptZero | REDEEM_FLAGS.takeFree)) {
      throw new Error('--flags is 0 (in full or nothing), 1 (accept a payment of nothing), 2 (take what is free) or 3 (both)');
    }
    if (minOut === undefined || maxForfeit === undefined) {
      throw new Error(`name the least you take (--min) and the most unpaid gain you give up (--max-forfeit): `
        + `${await redemptionFigures(site, node, wallet, pool, amount, chosen)}`);
    }
    return [lp.requestRedeem(pool, {user: wallet, userQuote, userShares, shares: amount, minOut, flags: chosen,
      nonce: nonce ?? await freeNonce(site, node, pool, wallet), maxForfeit, fund: encodedRent(rent, RECORD_SIZE.request)})];
  },
  /** The way into the pool of a newer release: run `request-redeem` with that release's site left, then this one. */
  'request-deposit': async (site, node, wallet, {amount, minOut, nonce, rent, userQuote, userShares}, pool) => [lp.requestDeposit(pool,
    {user: wallet, userQuote, userShares, amount: need(amount, 'a deposit needs an amount'), minOut: need(minOut, 'a deposit needs a least number of shares'),
      nonce: nonce ?? await freeNonce(site, node, pool, wallet), fund: encodedRent(rent, RECORD_SIZE.request)})],
  execute: async (site, node, wallet, {nonce, named}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.pending, nonce);
    refuseOther('execute', named, record);
    return [lp.executeRequest(pool, {payer: wallet, request: record.address, record})];
  },
  /** The owner gets the asset back on the account named, else on the recorded one, else on the usual one. */
  cancel: async (site, node, wallet, {nonce, named}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.pending, nonce);
    const deposit = record.kind === REQUEST_KIND.deposit;
    refuseOther('cancel', named, record, deposit ? 'userQuote' : 'userShares');
    const [recorded, mint] = deposit ? [record.quoteAccount, pool.quoteMint] : [record.shareAccount, pool.shareMint];
    let destination = deposit ? named.userQuote : named.userShares;
    const usual = tokenAccountOf(wallet, mint);
    if (destination === undefined && recorded !== usual && !usable((await node.load([recorded]))[0], wallet, mint)) destination = usual;
    return [lp.cancelRequest(pool, {caller: wallet, request: record.address, record, destination})];
  },
  collect: async (site, node, wallet, {nonce, userQuote, userShares}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.collectible, nonce);
    return [lp.collectRequest(pool, {owner: wallet, request: record.address, quoteAccount: userQuote, shareAccount: userShares})];
  },
  'settle-fees': async (site, node, wallet, args, pool) => [lp.settleFees(pool)],
  redeem: async (site, node, wallet, {shares, held, minOut, flags, userQuote, userShares}, pool) => {
    const amount = shares ?? held;
    const chosen = flags ?? 0;
    if (minOut === undefined) {
      const found = resolvedRedemption(pool.inputs, await node.clock(), amount, {held: amount, flags: REDEEM_FLAGS.acceptZero});
      const figure = found.waits ? found.waits.reason : `now ${amount} shares pay ${found.pay}`;
      throw new Error(`name the least you take (--min): ${figure}`);
    }
    return [lp.redeemResolved(pool, {holder: wallet, holderShares: userShares, holderQuote: userQuote, shares: amount, minOut, flags: chosen})];
  },
};
