// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Curve instructions. The released builders derive a curve from the key that they call mint; here that key is the offer.
import * as released from '../../../g0003/client/instructions/curve.mjs';
import {pack} from '../bytes.mjs';
import {offerKey, termsOf} from '../offer.mjs';
import {purchaseData} from '../purchase.mjs';
import {readonly} from './metas.mjs';

const COIN = 11;
const seat = ({offer, epoch}) => ({mint: offer, epoch});

/**
 * Opens the curve of `coin` with `{target, curveFee, tradingFee, leverage, priceAccount}`, which the opener chose. They are signed here, the Curve makes
 * the address from them, and nothing can change them later.
 */
export function open(platform, {coin, epoch, payer, rentBase, rentPerByte, slotFund, lastInstance, holder, ...rest}) {
  const terms = termsOf(rest);
  const offer = offerKey({coin, ...terms});
  const ix = released.open(platform, {mint: offer, epoch, payer, rentBase, rentPerByte, slotFund, lastInstance, holder});
  return {...ix, keys: ix.keys.with(COIN, readonly(coin)), data: pack(['u8', 0], ['key', coin], ['u16', epoch], ['u64', rentBase],
    ['u64', rentPerByte], ['u64', slotFund], ['u64', terms.target], ['u16', terms.curveFee], ['u16', terms.tradingFee],
    ['u8', terms.leverage], ['key', terms.priceAccount])};
}

/**
 * A purchase of `net`, of which the curve takes what it still needs, for at most `maxSpend` in all and at least `minShares`.
 * `release` is the version that the buyer saw, as `quotePurchase` names it.
 */
export function buy(platform, {offer, epoch}, {user, userShares, userQuote, net, maxSpend, minShares, release}) {
  // The accounts are those of the released purchase; its data are replaced.
  const {programId, keys} = released.buy(platform, seat({offer, epoch}), {user, userShares, userQuote, maxSpend: 0n, minShares: 0n, termsVersion: 0n,
    headVersion: 0n});
  return {programId, keys, data: purchaseData({net, maxSpend, minShares, epoch, release})};
}

/** `curve` is `{offer, epoch}` in all of these. */
export const sell = (platform, curve, sale) => released.sell(platform, seat(curve), sale);
export const reopen = (platform, curve) => released.reopen(platform, seat(curve));
export const sweep = (platform, curve, receivers) => released.sweep(platform, seat(curve), receivers);
export const recoveryReset = (platform, curve) => released.recoveryReset(platform, seat(curve));
