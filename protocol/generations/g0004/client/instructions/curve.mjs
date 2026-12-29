// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {SYSTEM_PROGRAM, configAddress, curveAddresses, shareMintAddress, slotAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {offerKey, termsOf} from '../offer.mjs';
import {purchaseData} from '../purchase.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

const instruction = (platform, keys, ...fields) => ({programId: platform.curve, keys, data: pack(...fields)});
function accountsOf(platform, {offer, epoch}) {
  const own = curveAddresses(platform.curve, offer, epoch);
  return {...own, shareMint: shareMintAddress(platform.curve, own.curve, 0)};
}

const trade = (platform, a, {user, userShares, userQuote}) => [
  signer(user), writable(a.curve), writable(a.shareMint), writable(userShares), readonly(platform.quoteMint), writable(a.escrow),
  writable(userQuote), writable(a.feeEscrow), readonly(platform.tokenProgram)];

/**
 * Opens the curve of `coin` with `{target, curveFee, tradingFee, leverage, priceAccount}`, which the opener chose. They are signed here, the Curve makes
 * the address from them, and nothing can change them later.
 */
export function open(platform, {coin, epoch, payer, rentBase, rentPerByte, slotFund, lastInstance, holder, ...rest}) {
  const terms = termsOf(rest);
  const offer = offerKey({coin, ...terms});
  const a = accountsOf(platform, {offer, epoch});
  return instruction(platform, [
    paying(payer), writable(a.curve), writable(a.shareMint), writable(a.escrow), writable(a.feeEscrow), readonly(platform.quoteMint),
    readonly(platform.tokenProgram), readonly(SYSTEM_PROGRAM), readonly(configAddress(platform.register)), writable(slotAddress(platform.register, offer)),
    readonly(platform.register), readonly(coin), holder ? writable(holder) : readonly(lastInstance ?? SYSTEM_PROGRAM),
  ], ['u8', 0], ['key', coin], ['u16', epoch], ['u64', rentBase], ['u64', rentPerByte], ['u64', slotFund],
  ['u64', terms.target], ['u16', terms.curveFee], ['u16', terms.tradingFee],
  ['u8', terms.leverage], ['key', terms.priceAccount]);
}

/**
 * A purchase of `net`, of which the curve takes what it still needs, for at most `maxSpend` in all and at least `minShares`.
 * `release` is the version that the buyer saw, as `quotePurchase` names it.
 */
export function buy(platform, {offer, epoch}, {user, userShares, userQuote, net, maxSpend, minShares, release}) {
  const keys = [...trade(platform, accountsOf(platform, {offer, epoch}), {user, userShares, userQuote}), readonly(configAddress(platform.register))];
  return {programId: platform.curve, keys, data: purchaseData({net, maxSpend, minShares, epoch, release})};
}

/** `curve` is `{offer, epoch}` in all of these. */
export const sell = (platform, curve, {user, userShares, userQuote, shares, minOut, acceptZero}) => instruction(platform,
  trade(platform, accountsOf(platform, curve), {user, userShares, userQuote}), ['u8', 3], ['u64', shares], ['u64', minOut], ['u8', acceptZero ? 1 : 0]);

export const reopen = (platform, curve) => instruction(platform, [writable(accountsOf(platform, curve).curve)], ['u8', 5]);

export function sweep(platform, curve, {treasury, creationPayer}) {
  const a = accountsOf(platform, curve);
  return instruction(platform, [writable(a.curve), writable(a.escrow), writable(a.feeEscrow), readonly(platform.quoteMint), writable(treasury),
    readonly(platform.tokenProgram), writable(creationPayer)], ['u8', 12]);
}

export function recoveryReset(platform, curve) {
  const a = accountsOf(platform, curve);
  return instruction(platform, [writable(a.curve), readonly(a.shareMint), writable(a.escrow), writable(a.feeEscrow), readonly(platform.quoteMint),
    readonly(platform.tokenProgram)], ['u8', 13]);
}
