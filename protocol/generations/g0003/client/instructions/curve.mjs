// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Curve instructions, section 7 of the contract. `curve` names one curve of a manifest's platform:
// `{mint, epoch}`. HandoverV1 (30) is signed by a pool address and sent by the Wrapper;
// FinalizeHandoverV1 (31) is in graduation.mjs.
import {SYSTEM_PROGRAM, configAddress, curveAddresses, mintSlotAddress, shareMintAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

const instruction = (platform, keys, ...fields) => ({programId: platform.curve, keys, data: pack(...fields)});

/** Always zero in this release (section 5.2); the share mint seed and BuyV1 keep the field. */
const RESET_NONCE = 0;

function accountsOf(platform, {mint, epoch}) {
  const own = curveAddresses(platform.curve, mint, epoch);
  return {...own, shareMint: shareMintAddress(platform.curve, own.curve, RESET_NONCE)};
}

/**
 * `holder` is the funding curve that still has the mint's slot, which this opening overtakes; without one,
 * `lastInstance` is the mint's last market record, or null for a mint without one.
 */
export function open(platform, {mint, epoch, payer, rentBase, rentPerByte, slotFund, lastInstance, holder = null}) {
  const a = accountsOf(platform, {mint, epoch});
  return instruction(platform, [
    paying(payer), writable(a.curve), writable(a.shareMint), writable(a.escrow), writable(a.feeEscrow), readonly(platform.quoteMint), readonly(platform.tokenProgram),
    readonly(SYSTEM_PROGRAM), readonly(configAddress(platform.register)), writable(mintSlotAddress(platform.register, mint)), readonly(platform.register),
    readonly(mint), holder ? writable(holder) : readonly(lastInstance ?? SYSTEM_PROGRAM),
  ], ['u8', 0], ['key', mint], ['u16', epoch], ['u64', rentBase], ['u64', rentPerByte], ['u64', slotFund]);
}

const trade = (platform, a, {user, userShares, userQuote}) => [
  signer(user), writable(a.curve), writable(a.shareMint), writable(userShares), readonly(platform.quoteMint), writable(a.escrow), writable(userQuote),
  writable(a.feeEscrow), readonly(platform.tokenProgram)];

/**
 * Bound to epoch, issuance, terms and release: a purchase never lands on terms the buyer did not see.
 * `headVersion` is the version of the curve's release, or of the head while the curve has no holders.
 */
export function buy(platform, curve, {user, userShares, userQuote, maxSpend, minShares, termsVersion, headVersion}) {
  return instruction(platform, [...trade(platform, accountsOf(platform, curve), {user, userShares, userQuote}), readonly(configAddress(platform.register))],
    ['u8', 1], ['u64', maxSpend], ['u64', minShares], ['u16', curve.epoch], ['u16', RESET_NONCE], ['u64', termsVersion], ['u64', headVersion]);
}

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
