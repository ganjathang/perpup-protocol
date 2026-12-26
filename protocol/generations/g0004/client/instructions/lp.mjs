// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The depositor's instructions of the Wrapper, and `assertPortfolio`, which is for every trader. `c` names
// what every instruction on a pool shares: wrapper, pool, shareMint, market, portfolio, price, mintRef,
// rewardRecipient, feeEscrow, releaseEscrow, depositEscrow, shareEscrow, dex, vault, quoteMint, tokenProgram,
// core. A lot is named only where the request has one.
import {SYSTEM_PROGRAM} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {CONDITION} from '../portfolio-assert.mjs';
import {REQUEST_KIND, epochEndAddress, lotAddress, requestAddress} from '../pool-accounts.mjs';
import {REDEEM_FLAGS} from '../pool-values.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

const instruction = (c, keys, ...fields) => ({programId: c.wrapper, keys, data: pack(...fields)});
const ifAny = key => (key ? [writable(key)] : []);

/** The thirteen accounts that every instruction valuing the pool begins with. */
const block = c => [writable(c.pool), writable(c.shareMint), writable(c.market), writable(c.portfolio), readonly(c.price), readonly(c.rewardRecipient), writable(c.feeEscrow),
  readonly(c.dex), writable(c.vault), readonly(c.quoteMint), readonly(c.tokenProgram), readonly(c.core), readonly(c.mintRef)];

export const requestDeposit = (c, {user, userQuote, userShares, amount, minOut, nonce, fund}) => instruction(c, [
  paying(user), writable(c.pool), readonly(c.market), writable(c.depositEscrow), writable(requestAddress(c.wrapper, c.pool, user, nonce)), writable(userQuote),
  ...[userShares, c.shareMint, c.quoteMint, c.tokenProgram, SYSTEM_PROGRAM].map(readonly),
], ['u8', 12], ['u64', amount], ['u64', minOut], ['u32', nonce], ['u64', fund]);

/** `lot` is a number that no lot of this user in this pool has. */
export const requestRedeem = (c, {user, userQuote, userShares, shares, minOut, flags, lot, nonce, maxForfeit, rentBase, rentPerByte}) => instruction(c, [
  paying(user), writable(c.pool), readonly(c.market), writable(c.shareEscrow), writable(requestAddress(c.wrapper, c.pool, user, nonce)), writable(userShares),
  ...[userQuote, c.shareMint, c.tokenProgram, SYSTEM_PROGRAM].map(readonly),
  ...ifAny(flags & REDEEM_FLAGS.noLock ? null : lotAddress(c.wrapper, c.pool, user, lot)),
], ['u8', 16], ['u64', shares], ['u64', minOut], ['u8', flags], ['u32', lot], ['u32', nonce], ['u64', maxForfeit], ['u64', rentBase], ['u64', rentPerByte]);

/** The reserved lot of a decoded request, which its execution and its return name, or null. */
export const reservedLot = (c, record) => (record.kind === REQUEST_KIND.redemption && (record.flags & REDEEM_FLAGS.noLock) === 0
  ? lotAddress(c.wrapper, c.pool, record.user, record.lot) : null);

export const executeRequest = (c, {payer, request, record}) => instruction(c, [
  paying(payer), ...block(c), writable(request), writable(record.user), writable(record.quoteAccount), writable(record.shareAccount), writable(c.depositEscrow),
  writable(c.shareEscrow), ...ifAny(reservedLot(c, record)),
], ['u8', 21]);

/** `destination` is the account of the request, unless its owner names another. */
export function cancelRequest(c, {caller, request, record, destination}) {
  const [escrow, recorded, mint] = record.kind === REQUEST_KIND.deposit
    ? [c.depositEscrow, record.quoteAccount, c.quoteMint] : [c.shareEscrow, record.shareAccount, c.shareMint];
  return instruction(c, [
    signer(caller), writable(c.pool), readonly(c.market), readonly(c.price), readonly(c.mintRef), writable(request), writable(record.user), writable(escrow),
    writable(destination ?? recorded), readonly(mint), readonly(c.tokenProgram), ...ifAny(reservedLot(c, record)),
  ], ['u8', 22]);
}

/** An account of the owner for each part that is owed; without one the mint stands in its place. */
export const collectRequest = (c, {owner, request, quoteAccount, shareAccount}) => instruction(c, [
  paying(owner), writable(c.pool), writable(request), writable(c.depositEscrow), writable(c.shareEscrow), quoteAccount ? writable(quoteAccount) : readonly(c.quoteMint),
  shareAccount ? writable(shareAccount) : readonly(c.shareMint), ...[c.quoteMint, c.shareMint, c.tokenProgram].map(readonly),
], ['u8', 23]);

export const settleLocked = (c, {payer, lockEpoch, fund}) => instruction(c,
  [paying(payer), ...block(c), writable(c.releaseEscrow), writable(epochEndAddress(c.wrapper, c.pool, lockEpoch)), readonly(SYSTEM_PROGRAM)], ['u8', 13], ['u64', fund]);

export const collectLocked = (c, {holder, holderQuote, epoch, lot}) => instruction(c, [
  paying(holder), writable(c.pool), writable(lotAddress(c.wrapper, c.pool, holder, lot)), readonly(epochEndAddress(c.wrapper, c.pool, epoch)),
  writable(c.releaseEscrow), writable(holderQuote), readonly(c.quoteMint), readonly(c.tokenProgram),
], ['u8', 14]);

export const settleFees = c => instruction(c, [
  writable(c.pool), writable(c.market), writable(c.portfolio), readonly(c.rewardRecipient), writable(c.feeEscrow), readonly(c.dex), writable(c.vault),
  ...[c.quoteMint, c.tokenProgram, c.core].map(readonly),
], ['u8', 9]);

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
