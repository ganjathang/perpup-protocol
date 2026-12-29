// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The depositor's instructions of the Wrapper, and `assertPortfolio`, which is for every trader. `c` names
// what every instruction on a pool shares: wrapper, pool, shareMint, market, portfolio, price,
// rewardRecipient, feeEscrow, releaseEscrow, depositEscrow, shareEscrow, dex, vault, quoteMint, tokenProgram,
// core.
import {SYSTEM_PROGRAM, requestAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {CONDITION} from '../portfolio-assert.mjs';
import {REQUEST_KIND} from '../pool-accounts.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

const instruction = (c, keys, ...fields) => ({programId: c.wrapper, keys, data: pack(...fields)});

/** The twelve accounts that every instruction valuing the pool begins with. */
const block = c => [writable(c.pool), writable(c.shareMint), writable(c.market), writable(c.portfolio), readonly(c.price), readonly(c.rewardRecipient), writable(c.feeEscrow),
  readonly(c.dex), writable(c.vault), readonly(c.quoteMint), readonly(c.tokenProgram), readonly(c.core)];

/** `maxLoss` is the most that leaving at once may cost, or the whole amount goes back. */
export const requestDeposit = (c, {user, userQuote, userShares, amount, minOut, nonce, fund, maxLoss}) => instruction(c, [
  paying(user), writable(c.pool), readonly(c.market), writable(c.depositEscrow), writable(requestAddress(c.wrapper, c.pool, user, nonce)), writable(userQuote),
  ...[userShares, c.shareMint, c.quoteMint, c.tokenProgram, SYSTEM_PROGRAM].map(readonly),
], ['u8', 12], ['u64', amount], ['u64', minOut], ['u32', nonce], ['u64', fund], ['u64', maxLoss]);

/** `minOut` and `maxForfeit` are meant for all `shares`; `flags` takes `REDEEM_FLAGS`. */
export const requestRedeem = (c, {user, userQuote, userShares, shares, minOut, flags, nonce, maxForfeit, fund}) => instruction(c, [
  paying(user), writable(c.pool), readonly(c.market), writable(c.shareEscrow), writable(requestAddress(c.wrapper, c.pool, user, nonce)), writable(userShares),
  ...[userQuote, c.shareMint, c.tokenProgram, SYSTEM_PROGRAM].map(readonly),
], ['u8', 16], ['u64', shares], ['u64', minOut], ['u8', flags], ['u32', nonce], ['u64', maxForfeit], ['u64', fund]);

export const executeRequest = (c, {payer, request, record}) => instruction(c, [
  paying(payer), ...block(c), writable(request), writable(record.user), writable(record.quoteAccount), writable(record.shareAccount), writable(c.depositEscrow),
  writable(c.shareEscrow),
], ['u8', 21]);

/** `destination` is the account of the request, unless its owner names another. */
export function cancelRequest(c, {caller, request, record, destination}) {
  const [escrow, recorded, mint] = record.kind === REQUEST_KIND.deposit
    ? [c.depositEscrow, record.quoteAccount, c.quoteMint] : [c.shareEscrow, record.shareAccount, c.shareMint];
  return instruction(c, [
    signer(caller), writable(c.pool), readonly(c.market), readonly(c.price), writable(request), writable(record.user), writable(escrow),
    writable(destination ?? recorded), readonly(mint), readonly(c.tokenProgram),
  ], ['u8', 22]);
}

/** An account of the owner for each part that is owed; without one the mint stands in its place. */
export const collectRequest = (c, {owner, request, quoteAccount, shareAccount}) => instruction(c, [
  paying(owner), writable(c.pool), writable(request), writable(c.depositEscrow), writable(c.shareEscrow), quoteAccount ? writable(quoteAccount) : readonly(c.quoteMint),
  shareAccount ? writable(shareAccount) : readonly(c.shareMint), ...[c.quoteMint, c.shareMint, c.tokenProgram].map(readonly),
], ['u8', 23]);

export const settleFees = c => instruction(c, [
  writable(c.pool), writable(c.market), writable(c.portfolio), readonly(c.rewardRecipient), writable(c.feeEscrow), readonly(c.dex), writable(c.vault),
  ...[c.quoteMint, c.tokenProgram, c.core].map(readonly),
], ['u8', 9]);

/**
 * Brings the market to the recorded price of this slot, or does nothing if somebody else did already. A fill that adds to
 * the pool wants that mark.
 */
export const refreshIfStale = (c, {adapterProgram, adapterState, oracleAuthority}) => instruction(c, [
  writable(c.market), readonly(c.core), readonly(adapterState), readonly(adapterProgram), readonly(oracleAuthority),
], ['u8', 25]);

export const claimFees = (c, {treasury}) => instruction(c,
  [writable(c.pool), writable(c.feeEscrow), readonly(c.quoteMint), writable(treasury), readonly(c.tokenProgram)], ['u8', 10]);

export const redeemResolved = (c, {holder, holderShares, holderQuote, shares, minOut, flags}) => instruction(c,
  [paying(holder), ...block(c), writable(holderShares), writable(holderQuote)], ['u8', 7], ['u64', shares], ['u64', minOut], ['u8', flags]);

export const recoverOrphan = c => instruction(c, block(c), ['u8', 15]);

/**
 * What a portfolio holds in one market, checked beside a trade. Of `c` it needs `wrapper` and `market` alone. `mask`
 * takes the bits of `CONDITION` in portfolio-assert.mjs, whose `holding` gives the values: `quantity` is in Core's raw
 * units, `effective` in contracts. A `backing` beyond 64 bits is refused if the mask selects it, and sent as zero if not.
 */
export const assertPortfolio = (c, {portfolio, mask, marketId, side, quantity, pendingProfit, freeCapital, backing,
  effective}) => instruction(c, [readonly(portfolio), readonly(c.market)], ['u8', 17], ['u8', mask],
  ['u64', marketId], ['u8', side], ...[quantity, pendingProfit, freeCapital,
    mask & CONDITION.backing || backing < 1n << 64n ? backing : 0n, effective].map(value => ['u64', value]));
