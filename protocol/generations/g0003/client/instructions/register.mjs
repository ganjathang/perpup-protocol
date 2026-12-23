// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Register instructions that a transaction can send itself, sections 6 and 14.2 of the contract.
// ReserveCurve (8) and CommitGraduation (9) are signed by a curve address and sent by the Curve.
import {SYSTEM_PROGRAM, configAddress, marketInstanceAddress, mintSlotAddress, programDataAddress, releaseAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {payer as paying, readonly, signer, writable} from './metas.mjs';

const instruction = (register, keys, ...fields) => ({programId: register, keys, data: pack(...fields)});

export const initialize = (register, {bootstrap, operator, curveTarget, curveFeeBps, noticeSeconds, fund}) => instruction(register,
  [paying(bootstrap), writable(configAddress(register)), readonly(SYSTEM_PROGRAM)],
  ['u8', 0], ['key', operator], ['u64', curveTarget], ['u64', curveFeeBps], ['u64', noticeSeconds], ['u64', fund]);

export const setParams = (register, {operator, expectedParamsVersion, curveTarget, curveFeeBps}) => instruction(register,
  [signer(operator), writable(configAddress(register))], ['u8', 1], ['u64', expectedParamsVersion], ['u64', curveTarget], ['u64', curveFeeBps]);

export const proposeOperator = (register, {operator, newOperator, expiry}) => instruction(register,
  [signer(operator), writable(configAddress(register))], ['u8', 2], ['key', newOperator], ['i64', expiry]);

/** `pendingRelease` is the release that the acceptance cancels, or null when none is pending. */
export const acceptOperator = (register, {newOperator, pendingRelease}) => instruction(register,
  [signer(newOperator), writable(configAddress(register)), pendingRelease ? writable(pendingRelease) : readonly(SYSTEM_PROGRAM)], ['u8', 3]);

export const cancelOperator = (register, {operator}) => instruction(register, [signer(operator), writable(configAddress(register))], ['u8', 4]);

/** Proposes the bundle of a manifest as the release `sequence`. */
export function proposeRelease({platform, release}, {operator, payer, expectedHeadVersion, sequence, fund}) {
  const programs = keys => keys.flatMap(key => [readonly(key), readonly(programDataAddress(key))]);
  return instruction(platform.register, [
    signer(operator), paying(payer), writable(configAddress(platform.register)), writable(releaseAddress(platform.register, sequence)), readonly(SYSTEM_PROGRAM),
    ...programs([release.wrapper, release.verifier, release.feedProgram]),
    ...[platform.quoteMint, platform.tokenProgram, release.vault, release.preState].map(readonly), ...programs(release.components),
  ],
  ['u8', 5], ['u64', expectedHeadVersion], ['u16', release.handoverIface], ['u16', release.verifierIface], ['u16', release.evidenceTimeOffset],
  ['u16', release.evidenceSlotOffset], ['u32', release.evidenceMinSize], ['u8', release.components.length], ['u64', BigInt(release.schemaId)],
  ['bytes:32', Buffer.from(release.policy, 'hex')], ['bytes:32', Buffer.from(release.qualification, 'hex')], ['u64', fund]);
}

const onRelease = opcode => (register, {operator, release}) => instruction(register,
  [signer(operator), writable(configAddress(register)), writable(release)], ['u8', opcode]);
export const activateRelease = onRelease(6);
export const cancelRelease = onRelease(7);

const market = (register, {mint, epoch}) => [writable(mintSlotAddress(register, mint)), marketInstanceAddress(register, mint, epoch)];

export function markResolved(register, {mint, epoch, verifier, release, market: marketKey, pool}) {
  const [slot, instance] = market(register, {mint, epoch});
  return instruction(register, [slot, writable(instance), ...[verifier, release, marketKey, pool].map(readonly)], ['u8', 10]);
}

export function recommendMarket(register, {operator, mint, epoch, verifier, release, market: marketKey, portfolio, matcherContext, adapterState, price, mintRef, pool}) {
  const [slot, instance] = market(register, {mint, epoch});
  return instruction(register, [signer(operator), readonly(configAddress(register)), slot,
    ...[instance, verifier, release, marketKey, portfolio, matcherContext, adapterState, price, mintRef, pool].map(readonly)], ['u8', 11]);
}

export const clearRecommendation = (register, {operator, mint}) => instruction(register,
  [signer(operator), readonly(configAddress(register)), writable(mintSlotAddress(register, mint))], ['u8', 12]);
