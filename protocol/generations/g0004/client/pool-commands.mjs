// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a pool. Nothing that gives something up is signed without the holder's figures: a redemption names its
// least payment and the most unpaid gain it gives up, and is all or nothing unless `flags` says otherwise.
import {readPortfolio} from './core-accounts.mjs';
import * as lp from './instructions/lp.mjs';
import {freeLot} from './lots.mjs';
import {RECORD_OWNER, RECORD_SIZE, REQUEST_KIND, lotAddress, readRecord, requestAddress} from './pool-accounts.mjs';
import {REDEEM_FLAGS, poolValues, redemptionOutcome, resolvedRedemption} from './pool-values.mjs';
import {need, portfolioOf, refreshed} from './refreshed.mjs';
import {rentOf} from './rent.mjs';
import {tokenAccountOf, usable} from './site.mjs';

const U64 = (1n << 64n) - 1n;

async function recordOf(site, node, kind, address) {
  const [account] = await node.load([address]);
  return need(readRecord(kind, account, site.wrapper), `there is no such ${kind}`);
}
/** The wallet's records of one kind in this pool. */
export async function recordsOf(site, node, kind, poolKey, wallet) {
  const addresses = await node.list(site.wrapper, RECORD_SIZE[kind], RECORD_OWNER[kind], wallet);
  const accounts = await node.load(addresses);
  return addresses.map((address, i) => ({address, ...readRecord(kind, accounts[i], site.wrapper)})).filter(record => record.pool === poolKey);
}

/** The first request number of the wallet that no request has. */
async function freeNonce(site, node, pool, wallet) {
  const taken = new Set((await recordsOf(site, node, 'request', pool.pool, wallet)).map(({nonce}) => nonce));
  let nonce = 0;
  while (taken.has(nonce)) nonce += 1;
  return nonce;
}

/** What the redemption would give at the pool's refreshed state, for a holder who has not named the bounds yet. */
async function redemptionFigures(site, node, wallet, pool, shares, flags) {
  const portfolio = await portfolioOf(site, node, pool.portfolio);
  const now = await refreshed(site, node, wallet, [portfolio], [pool.portfolio]);
  const values = poolValues({...pool.inputs, portfolio: readPortfolio(now.accounts[0], site.core)});
  if (!values || values.waits) return 'the figures cannot be told in this state of the pool';
  const {pay, givenUp, lock} = redemptionOutcome(values, {shares, minOut: 0n, flags, maxForfeit: U64});
  const locked = lock === 0n ? '' : ` and ${lock} shares would stay${flags & REDEEM_FLAGS.noLock ? ', so all or nothing returns everything' : ' locked'}`;
  return `now ${shares} shares would pay ${pay}, giving up ${givenUp.unpaidProfit} of unpaid gain and ${givenUp.buffer} of the buffer${locked}`;
}

export const POOL_COMMANDS = {
  'request-redeem': async (site, node, wallet, {shares, held, minOut, maxForfeit, lot, nonce, flags, userQuote, userShares}, pool) => {
    const amount = shares ?? held;
    const chosen = flags ?? REDEEM_FLAGS.noLock;
    if (minOut === undefined || maxForfeit === undefined) {
      throw new Error(`name the least you take (--min) and the most unpaid gain you give up (--max-forfeit): `
        + `${await redemptionFigures(site, node, wallet, pool, amount, chosen)}`);
    }
    const locks = !(chosen & REDEEM_FLAGS.noLock);
    const number = lot ?? (locks ? freeLot({lots: await recordsOf(site, node, 'lot', pool.pool, wallet),
      requests: await recordsOf(site, node, 'request', pool.pool, wallet)}) : 0);
    const base = await rentOf(node, 0);
    const built = [lp.requestRedeem(pool, {user: wallet, userQuote, userShares, shares: amount, minOut, flags: chosen, lot: number,
      nonce: nonce ?? await freeNonce(site, node, pool, wallet), maxForfeit, rentBase: base, rentPerByte: await rentOf(node, 1) - base})];
    built.funding = [{for: 'request', lamports: await rentOf(node, RECORD_SIZE.request)},
      ...(locks ? [{for: 'lot', lamports: await rentOf(node, RECORD_SIZE.lot)}] : [])];
    return built;
  },
  /** The way into the pool of a newer release: run `request-redeem` with that release's site left, then this one. */
  'request-deposit': async (site, node, wallet, {amount, minOut, nonce, userQuote, userShares}, pool) => {
    const fund = await rentOf(node, RECORD_SIZE.request);
    const built = [lp.requestDeposit(pool, {user: wallet, userQuote, userShares, amount: need(amount, 'a deposit needs an amount'),
      minOut: need(minOut, 'a deposit needs a least number of shares'), nonce: nonce ?? await freeNonce(site, node, pool, wallet), fund})];
    built.funding = [{for: 'request', lamports: fund}];
    return built;
  },
  execute: async (site, node, wallet, {nonce}, pool) => {
    const address = requestAddress(site.wrapper, pool.pool, wallet, nonce ?? 0);
    return [lp.executeRequest(pool, {payer: wallet, request: address, record: await recordOf(site, node, 'request', address)})];
  },
  /** The owner gets the asset back on the account named, else on the recorded one, else on the usual one. */
  cancel: async (site, node, wallet, {nonce, named}, pool) => {
    const address = requestAddress(site.wrapper, pool.pool, wallet, nonce ?? 0);
    const record = await recordOf(site, node, 'request', address);
    const deposit = record.kind === REQUEST_KIND.deposit;
    const [recorded, mint] = deposit ? [record.quoteAccount, pool.quoteMint] : [record.shareAccount, pool.shareMint];
    let destination = deposit ? named.userQuote : named.userShares;
    const usual = tokenAccountOf(wallet, mint);
    if (destination === undefined && recorded !== usual && !usable((await node.load([recorded]))[0], wallet, mint)) destination = usual;
    return [lp.cancelRequest(pool, {caller: wallet, request: address, record, destination})];
  },
  collect: async (site, node, wallet, {nonce, userQuote, userShares}, pool) => [lp.collectRequest(pool,
    {owner: wallet, request: requestAddress(site.wrapper, pool.pool, wallet, nonce ?? 0), quoteAccount: userQuote, shareAccount: userShares})],
  'settle-fees': async (site, node, wallet, args, pool) => [lp.settleFees(pool)],
  'settle-locked': async (site, node, wallet, args, pool) => {
    const fund = await rentOf(node, RECORD_SIZE.epochEnd);
    const built = [lp.settleLocked(pool, {payer: wallet, lockEpoch: pool.record.lockEpoch, fund})];
    built.funding = [{for: 'record of the settlement, which stays', lamports: fund}];
    return built;
  },
  'collect-locked': async (site, node, wallet, {lot, userQuote}, pool) => {
    const {epoch} = await recordOf(site, node, 'lot', lotAddress(site.wrapper, pool.pool, wallet, lot ?? 0));
    return [lp.collectLocked(pool, {holder: wallet, holderQuote: userQuote, epoch, lot: lot ?? 0})];
  },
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
