// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {SYSTEM_PROGRAM, configAddress, curveAddresses, shareMintAddress, slotAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {keyBytes} from '../../../../../client/lib/solana.mjs';
import {offerKey, termsOf} from '../offer.mjs';
import {purchaseData} from '../purchase.mjs';
import {policyConstants} from '../../sources/policy/commitment.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

const instruction = (platform, keys, ...fields) => ({programId: platform.curve, keys, data: pack(...fields)});
function accountsOf(platform, {offer, epoch}) {
  const own = curveAddresses(platform.curve, offer, epoch);
  return {...own, shareMint: shareMintAddress(platform.curve, own.curve, 0)};
}

const trade = (platform, a, {user, userShares, userQuote}) => [
  signer(user), writable(a.curve), writable(a.shareMint), writable(userShares), readonly(platform.quoteMint), writable(a.escrow),
  writable(userQuote), writable(a.feeEscrow), readonly(platform.tokenProgram)];

/** The sampling parameters that the Curve asks of a record of pools, and the age and confidence of one of Pyth
 * (`Policy.recordDiff`): `restSlots`, `restSeconds`, `gapSlots`, `capBps`, then `nMin`, `nInit` and the floor and cap of the
 * confidence, four numbers of 16 bits in each word; the age in seconds and the cap in basis points. */
const POOL_RECORD = [14_074_393_080_889_360n, 140_737_509_836_062_724n];
const PYTH_RECORD = [120n, 500n];
/** The range of prices at which a market reserves and starts. */
const [PRICE_MIN, PRICE_MAX] = ['PRICE_MIN', 'PRICE_MAX'].map(name => BigInt(new Map(policyConstants()).get(name)));

/**
 * Why no curve of `coin` opens with the price account `priceAccount`, or `null` if one does: the account has to be a
 * finished record of the price program `priceProgram` for this coin, with the parameters that the market reads and, once it
 * keeps a price, one that a market can start with. `source` is
 * what was read at that address, `{address, owner, data}`, or nothing where there is no account. It may still be warming
 * up: how many prices it has taken is not looked at.
 */
export function sourceProblem(source, {priceProgram, priceAccount, coin}) {
  if (!source || source.data.length === 0) return 'the price account does not exist yet: create and start it first';
  const {address, owner, data} = source;
  if (address !== priceAccount) return 'the account that was read is not the price account of these terms';
  if (owner !== priceProgram || data.length !== 304) return 'the price account is not one of the price program';
  if (data.readBigUInt64LE(0) !== 0xcdf47e9d6323f122n) return 'the price account is not finished: start it first';
  const [timing, counts] = data[8] < 2 ? POOL_RECORD : PYTH_RECORD;
  if (data.readUInt16LE(288) !== 3 || data[40] !== 1 || data.readUInt32LE(89) !== 0xfffffffa
    || data.readBigUInt64LE(109) !== timing || data.readBigUInt64LE(117) !== counts) {
    return 'the price account has another layout or other parameters than this market reads';
  }
  if (!data.subarray(41, 73).equals(keyBytes(coin))) return 'the price account prices another coin';
  // The unit of a record is fixed with it. A market reserves and starts only while the number lies in the policy's
  // range, so one outside it serves no market. A record keeps no price before its first look.
  const price = data.readBigUInt64LE(73);
  return !price || price >= PRICE_MIN && price <= PRICE_MAX ? null :
    'a market cannot start with the price this account keeps: use one with another unit';
}

/**
 * Opens the curve of `coin` with `{target, curveFee, tradingFee, leverage, priceAccount, kind}`, which the opener chose. They are signed here, the Curve makes
 * the address from them, and nothing can change them later. `source` is the price account as it was read, or as the
 * transaction before this one leaves it: the Curve opens only on a finished one of this coin (`sourceProblem`), and this
 * throws with the reason otherwise. `platform.priceProgram` is the price program.
 */
export function open(platform, {coin, epoch, payer, rentBase, rentPerByte, slotFund, lastInstance, holder, source, ...rest}) {
  const terms = termsOf(rest);
  const problem = sourceProblem(source, {priceProgram: platform.priceProgram, priceAccount: terms.priceAccount, coin});
  if (problem) throw new Error(problem);
  const offer = offerKey({coin, ...terms});
  const a = accountsOf(platform, {offer, epoch});
  return instruction(platform, [
    paying(payer), writable(a.curve), writable(a.shareMint), writable(a.escrow), writable(a.feeEscrow), readonly(platform.quoteMint),
    readonly(platform.tokenProgram), readonly(SYSTEM_PROGRAM), readonly(configAddress(platform.register)), writable(slotAddress(platform.register, offer)),
    readonly(platform.register), readonly(coin), holder ? writable(holder) : readonly(lastInstance ?? SYSTEM_PROGRAM),
    readonly(terms.priceAccount),
  ], ['u8', 0], ['key', coin], ['u16', epoch], ['u64', rentBase], ['u64', rentPerByte], ['u64', slotFund],
  ['u64', terms.target], ['u16', terms.curveFee], ['u16', terms.tradingFee],
  ['u8', terms.leverage], ['key', terms.priceAccount], ['u8', terms.kind]);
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
