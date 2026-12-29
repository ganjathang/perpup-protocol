// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a pool. Nothing that gives something up is signed without the holder's figures: a redemption names its
// least payment and the most unpaid gain it gives up, and is in full or nothing unless `flags` says otherwise.
import {requestAddress} from './addresses.mjs';
import * as lp from './instructions/lp.mjs';
import {RECORD_OWNER, RECORD_SIZE, REQUEST_KIND, REQUEST_STATE, readRecord} from './pool-accounts.mjs';
import {REDEEM_FLAGS, poolValues, redemptionOutcome, resolvedRedemption} from './pool-values.mjs';
import {Incomplete, newest, readable} from './reads.mjs';
import {lineOf} from './lines.mjs';
import {priceSource} from './price-steps.mjs';
import {need, portfolioAfter, portfolioOf, pricesFor, refusal, refreshed, withPrices} from './refreshed.mjs';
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

/** What the redemption would give at the pool's refreshed state, for a holder who has not named the bounds yet. */
async function redemptionFigures(site, node, wallet, pool, shares, flags) {
  const portfolio = await portfolioOf(site, node, pool.portfolio);
  const now = await refreshed(site, node, wallet, [portfolio], [pool.portfolio], {own: pool.market});
  if (now.code !== null) return `the figures cannot be told: the refresh of the pool could not be simulated (${now.code})`;
  const values = poolValues({...pool.inputs, portfolio: portfolioAfter(site, now.accounts[0])});
  if (!values || values.waits) return 'the figures cannot be told in this state of the pool';
  const {burned, kept, pay, fee, givenUp} = redemptionOutcome(values, {shares, minOut: 0n, flags, maxForfeit: U64});
  const all = flags & REDEEM_FLAGS.takeFree ? '' : ', so in full or nothing returns everything (--flags 2 takes what is free)';
  const rest = kept === 0n ? '' : `. Only ${burned} of the shares are free now and ${kept} would stay yours${all}`;
  return `now ${burned} shares would pay ${pay} after the exit fee of ${fee}, giving up ${givenUp.unpaidProfit} of unpaid gain and `
    + `${givenUp.buffer} of the buffer${rest}. Name both figures for all ${shares} shares: a part is held to the same rate`;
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

/** The price steps of the pool's market, for a command that values the pool. */
const poolPrices = async (site, node, wallet, pool) => {
  const [account] = await node.load([pool.market]);
  return pricesFor(site, node, wallet, [{legs: [{market: pool.market, side: 1, posPnl: 0n, ...lineOf(site).readMarket(account, site.core)}]}],
    pool.market);
};

/** `rent` is the node's terms, read once for the transaction. */
export const POOL_COMMANDS = {
  'request-redeem': async (site, node, wallet, {shares, held, minOut, maxForfeit, lot, nonce, flags, rent, userQuote, userShares}, pool) => {
    const amount = shares ?? held;
    const chosen = flags ?? 0;
    if (lot !== undefined) throw new Error('this pool has no lots: request-redeem does not take --lot here');
    if (chosen & ~(REDEEM_FLAGS.acceptZero | REDEEM_FLAGS.takeFree)) {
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
    const {steps, old} = await poolPrices(site, node, wallet, pool);
    return withPrices(site, node, wallet, steps, [lp.executeRequest(pool, {payer: wallet, request: record.address, record})], old);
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
  'settle-fees': async (site, node, wallet, args, pool) => {
    const {steps, old} = await poolPrices(site, node, wallet, pool);
    return withPrices(site, node, wallet, steps, [lp.settleFees(pool)], old);
  },
  /**
   * What brings the coin's market to a current price: the source's look or reading, the record and the crank. Anyone may
   * send it. After a silence of a pool source a few of these, some seconds apart, make it publish again.
   */
  price: async (site, node, wallet, args, pool) => {
    const {steps} = await poolPrices(site, node, wallet, pool);
    if (steps.length) return steps;
    const source = await priceSource(node, pool.price);
    throw refusal(source?.pyth ? 'the Pyth publication cannot be copied: it is too old, or not newer than the stored one'
      : 'the pool cannot be looked at now: nothing to send');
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
