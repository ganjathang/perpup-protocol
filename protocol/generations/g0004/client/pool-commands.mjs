// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a pool. Nothing that gives something up is signed without the holder's figures: a redemption names its
// least payment and the most unpaid gain it gives up, and is all or nothing unless `flags` says otherwise.
import {readPortfolio} from './core-accounts.mjs';
import * as lp from './instructions/lp.mjs';
import {freeLot} from './lots.mjs';
import {RECORD_OWNER, RECORD_SIZE, REQUEST_KIND, REQUEST_STATE, lotAddress, readRecord, requestAddress} from './pool-accounts.mjs';
import {REDEEM_FLAGS, poolValues, redemptionOutcome, resolvedRedemption} from './pool-values.mjs';
import {need, portfolioOf, refreshed} from './refreshed.mjs';
import {encodedRent, rentTerms} from './rent.mjs';
import {chooseRequest, collectSummary, refuseOther, requestSummary} from './requests.mjs';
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
  if (now.code !== null) return `the figures cannot be told: the refresh of the pool could not be simulated (${now.code})`;
  const values = poolValues({...pool.inputs, portfolio: readPortfolio(now.accounts[0], site.core)});
  if (!values || values.waits) return 'the figures cannot be told in this state of the pool';
  const {pay, givenUp, lock} = redemptionOutcome(values, {shares, minOut: 0n, flags, maxForfeit: U64});
  const locked = lock === 0n ? '' : ` and ${lock} shares would stay${flags & REDEEM_FLAGS.noLock ? ', so all or nothing returns everything' : ' locked'}`;
  return `now ${shares} shares would pay ${pay}, giving up ${givenUp.unpaidProfit} of unpaid gain and ${givenUp.buffer} of the buffer${locked}`;
}

/** The request that `command` acts on: the one named, or the only one in that state. */
async function requestOf(site, node, wallet, pool, state, nonce) {
  return chooseRequest(await recordsOf(site, node, 'request', pool.pool, wallet), state, nonce);
}

/** An instruction list with what `exit-cli.mjs` shows before signing and the accounts whose rent it has the wallet fund. */
export const described = (instructions, summary, accounts = []) => Object.assign(instructions, {summary, accounts});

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
    const terms = await rentTerms(node);
    const free = nonce ?? await freeNonce(site, node, pool, wallet);
    const built = [lp.requestRedeem(pool, {user: wallet, userQuote, userShares, shares: amount, minOut, flags: chosen, lot: number,
      nonce: free, maxForfeit, rentBase: terms.base, rentPerByte: terms.perByte})];
    return described(built, {gives: `${amount} shares from ${userShares}`, leastReceived: `${minOut} USDC base units`,
      mostUnpaidGainGivenUp: maxForfeit, flags: chosen, paidTo: userQuote, sharesReturnedTo: userShares, nonce: free,
      request: requestAddress(site.wrapper, pool.pool, wallet, free),
      ...(locks && {lot: number, lotAccount: lotAddress(site.wrapper, pool.pool, wallet, number)})},
    [{for: 'request', size: RECORD_SIZE.request}, ...(locks ? [{for: 'lot', size: RECORD_SIZE.lot}] : [])]);
  },
  /** The way into the pool of a newer release: run `request-redeem` with that release's site left, then this one. */
  'request-deposit': async (site, node, wallet, {amount, minOut, nonce, userQuote, userShares}, pool) => {
    const fund = encodedRent(await rentTerms(node), RECORD_SIZE.request);
    const free = nonce ?? await freeNonce(site, node, pool, wallet);
    const built = [lp.requestDeposit(pool, {user: wallet, userQuote, userShares, amount: need(amount, 'a deposit needs an amount'),
      minOut: need(minOut, 'a deposit needs a least number of shares'), nonce: free, fund})];
    return described(built, {gives: `${amount} USDC base units from ${userQuote}`, leastReceived: `${minOut} shares`, sharesTo: userShares,
      nonce: free, request: requestAddress(site.wrapper, pool.pool, wallet, free)}, [{for: 'request', size: RECORD_SIZE.request}]);
  },
  execute: async (site, node, wallet, {nonce, named}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.pending, nonce);
    refuseOther('execute', named, record);
    return described([lp.executeRequest(pool, {payer: wallet, request: record.address, record})], requestSummary(record));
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
    return described([lp.cancelRequest(pool, {caller: wallet, request: record.address, record, destination})],
      {returns: `${record.amount} ${deposit ? 'USDC base units' : 'shares'}`, to: destination ?? recorded, nonce: record.nonce,
        request: record.address});
  },
  collect: async (site, node, wallet, {nonce, userQuote, userShares}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.collectible, nonce);
    return described([lp.collectRequest(pool, {owner: wallet, request: record.address, quoteAccount: userQuote, shareAccount: userShares})],
      collectSummary(record, userQuote, userShares));
  },
  'settle-fees': async (site, node, wallet, args, pool) => described([lp.settleFees(pool)], {gives: 'nothing of yours'}),
  'settle-locked': async (site, node, wallet, args, pool) => {
    const fund = encodedRent(await rentTerms(node), RECORD_SIZE.epochEnd);
    return described([lp.settleLocked(pool, {payer: wallet, lockEpoch: pool.record.lockEpoch, fund})], {gives: 'nothing of yours but the rent'},
      [{for: 'record of the settlement, which stays', size: RECORD_SIZE.epochEnd}]);
  },
  'collect-locked': async (site, node, wallet, {lot, userQuote}, pool) => {
    const number = lot ?? 0;
    const {epoch, lock} = await recordOf(site, node, 'lot', lotAddress(site.wrapper, pool.pool, wallet, number));
    return described([lp.collectLocked(pool, {holder: wallet, holderQuote: userQuote, epoch, lot: number})],
      {collects: `the payment for ${lock} locked shares of lot ${number}`, paidTo: userQuote});
  },
  redeem: async (site, node, wallet, {shares, held, minOut, flags, userQuote, userShares}, pool) => {
    const amount = shares ?? held;
    const chosen = flags ?? 0;
    if (minOut === undefined) {
      const found = resolvedRedemption(pool.inputs, await node.clock(), amount, {held: amount, flags: REDEEM_FLAGS.acceptZero});
      const figure = found.waits ? found.waits.reason : `now ${amount} shares pay ${found.pay}`;
      throw new Error(`name the least you take (--min): ${figure}`);
    }
    return described([lp.redeemResolved(pool, {holder: wallet, holderShares: userShares, holderQuote: userQuote, shares: amount, minOut, flags: chosen})],
      {gives: `${amount} shares from ${userShares}`, leastReceived: `${minOut} USDC base units`, paidTo: userQuote, flags: chosen});
  },
};
