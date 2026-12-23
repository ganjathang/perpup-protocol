// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The LP instructions of the Wrapper, section 11.1 of the contract. `c` is the `poolContext` of the
// pool. A lot is named only where the request has one; there is no placeholder for it.
import {SYSTEM_PROGRAM, epochEndAddress, lotAddress, lpRequestAddress, matcherContextAddress} from '../addresses.mjs';
import {REQUEST_KIND} from '../accounts.mjs';
import {pack} from '../bytes.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

/** Flags of a redemption: a payment of zero is accepted; no part of it may be locked. */
export const REDEEM_FLAGS = {acceptZero: 1, noLock: 4};

const instruction = (c, keys, ...fields) => ({programId: c.wrapper, keys, data: pack(...fields)});
const ifAny = key => (key ? [writable(key)] : []);

/** The thirteen accounts of the contract's block `P`. */
const block = c => [writable(c.pool), writable(c.shareMint), writable(c.market), writable(c.portfolio), readonly(c.price), readonly(c.rewardRecipient), writable(c.feeEscrow),
  writable(c.dex), writable(c.vault), readonly(c.quoteMint), readonly(c.tokenProgram), readonly(c.core), readonly(c.mintRef)];

export const requestDeposit = (c, {user, userQuote, userShares, amount, minOut, nonce, fund}) => instruction(c, [
  paying(user), writable(c.pool), readonly(c.market), writable(c.depositEscrow), writable(lpRequestAddress(c.wrapper, c.pool, user, nonce)), writable(userQuote),
  ...[userShares, c.shareMint, c.quoteMint, c.tokenProgram, SYSTEM_PROGRAM].map(readonly),
], ['u8', 12], ['u64', amount], ['u64', minOut], ['u32', nonce], ['u64', fund]);

/** `lot` is a number no lot of this user in this pool has: `freeLot` of `lots.mjs`. A taken one is refused with 1436. */
export const requestRedeem = (c, {user, userQuote, userShares, shares, minOut, flags, lot, nonce, maxForfeit, rentBase, rentPerByte}) => instruction(c, [
  paying(user), writable(c.pool), readonly(c.market), writable(c.shareEscrow), writable(lpRequestAddress(c.wrapper, c.pool, user, nonce)), writable(userShares),
  ...[userQuote, c.shareMint, c.tokenProgram, SYSTEM_PROGRAM].map(readonly),
  ...ifAny(flags & REDEEM_FLAGS.noLock ? null : lotAddress(c.wrapper, c.pool, user, lot)),
], ['u8', 16], ['u64', shares], ['u64', minOut], ['u8', flags], ['u32', lot], ['u32', nonce], ['u64', maxForfeit], ['u64', rentBase], ['u64', rentPerByte]);

/** Whether a decoded request has a reserved lot, which its execution and its return have to name. */
export const reservesLot = ({kind, flags}) => kind === REQUEST_KIND.redemption && (flags & REDEEM_FLAGS.noLock) === 0;

/** `record` is the decoded request; `lot` is the address of its reserved lot. */
function lotOf(record, lot) {
  if (reservesLot(record) !== Boolean(lot)) throw new Error(lot ? 'this request has no reserved lot' : 'the reserved lot of this request has to be named');
  return ifAny(lot);
}

export const executeLpRequest = (c, {payer, request, record, lot}) => instruction(c, [
  paying(payer), ...block(c), writable(request), writable(record.user), writable(record.quoteAccount), writable(record.shareAccount), writable(c.depositEscrow),
  writable(c.shareEscrow), ...lotOf(record, lot),
], ['u8', 21]);

/** `destination` is the account of the request, unless its owner names another. */
export function cancelLpRequest(c, {caller, request, record, lot, destination}) {
  const [escrow, recorded, mint] = record.kind === REQUEST_KIND.deposit
    ? [c.depositEscrow, record.quoteAccount, c.quoteMint] : [c.shareEscrow, record.shareAccount, c.shareMint];
  return instruction(c, [
    signer(caller), writable(c.pool), readonly(c.market), readonly(c.price), readonly(c.mintRef), writable(request), writable(record.user), writable(escrow),
    writable(destination ?? recorded), readonly(mint), readonly(c.tokenProgram), ...lotOf(record, lot),
  ], ['u8', 22]);
}

/** An account of the owner for each part that is owed; without one the mint stands in its place. */
export const collectRequest = (c, {owner, request, quoteAccount, shareAccount}) => instruction(c, [
  paying(owner), writable(c.pool), writable(request), writable(c.depositEscrow), writable(c.shareEscrow), quoteAccount ? writable(quoteAccount) : readonly(c.quoteMint),
  shareAccount ? writable(shareAccount) : readonly(c.shareMint), ...[c.quoteMint, c.shareMint, c.tokenProgram].map(readonly),
], ['u8', 23]);

export const settleLocked = (c, {payer, fund}) => instruction(c,
  [paying(payer), ...block(c), writable(c.releaseEscrow), writable(epochEndAddress(c.wrapper, c.pool, c.lockEpoch)), readonly(SYSTEM_PROGRAM)], ['u8', 13], ['u64', fund]);

export const collectLocked = (c, {holder, holderQuote, epoch, lot}) => instruction(c, [
  paying(holder), writable(c.pool), writable(lotAddress(c.wrapper, c.pool, holder, lot)), readonly(epochEndAddress(c.wrapper, c.pool, epoch)),
  writable(c.releaseEscrow), writable(holderQuote), readonly(c.quoteMint), readonly(c.tokenProgram),
], ['u8', 14]);

export const settleFees = c => instruction(c, [
  writable(c.pool), writable(c.market), writable(c.portfolio), readonly(c.rewardRecipient), writable(c.feeEscrow), writable(c.dex), writable(c.vault),
  ...[c.quoteMint, c.tokenProgram, c.core].map(readonly),
], ['u8', 9]);

export const claimFees = (c, {treasury}) => instruction(c,
  [writable(c.pool), writable(c.feeEscrow), readonly(c.quoteMint), writable(treasury), readonly(c.tokenProgram)], ['u8', 10]);

export const redeemResolved = (c, {holder, holderShares, holderQuote, shares, minOut, flags}) => instruction(c,
  [paying(holder), ...block(c), writable(holderShares), writable(holderQuote)], ['u8', 7], ['u64', shares], ['u64', minOut], ['u8', flags]);

export const recoverOrphan = c => instruction(c, block(c), ['u8', 15]);

export const refreshCapacity = (c, {payer, fund}) => instruction(c, [
  paying(payer), writable(c.pool), readonly(c.market), writable(c.portfolio), readonly(c.adapter), readonly(c.price), readonly(c.mintRef),
  writable(matcherContextAddress(c.wrapper, c.pool, c.matcherVersion + 1)), ...[c.core, c.matcherProgram, SYSTEM_PROGRAM].map(readonly),
], ['u8', 19], ['u64', fund]);

/** Section 11.7. `side` is 0 for none, 1 for long, 2 for short; `mask` selects the conditions. */
export const assertPortfolio = (c, {portfolio, mask, marketId, side, quantity, pendingProfit, freeCapital, backing, effective}) => instruction(c,
  [readonly(portfolio), readonly(c.market)], ['u8', 17], ['u8', mask], ['u64', marketId], ['u8', side],
  ...[quantity, pendingProfit, freeCapital, backing, effective].map(value => ['u64', value]));
