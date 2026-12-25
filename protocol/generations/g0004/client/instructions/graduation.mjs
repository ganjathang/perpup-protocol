// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The two instructions of the Wrapper. The graduation transaction ends with the released Curve's
// `FinalizeHandover`, which `finalizeHandover` of the released client builds from the same addresses.
import {configAddress, curveAddresses, marketInstanceAddress, mintRefAddress, mintSlotAddress, priceAddress, releaseAddress} from '../../../g0003/client/addresses.mjs';
import {finalizeHandover as releasedFinalize} from '../../../g0003/client/instructions/graduation.mjs';
import {INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {poolAddresses} from '../graduation.mjs';
import {payer as paying, readonly, writable} from './metas.mjs';

export const OP = {identity: 1, graduate: 6, reserveMarket: 24};
export const finalizeHandover = releasedFinalize;

/** Every address of the graduation of `{mint, epoch}` in `unit` with the reservation `number`. */
export function graduationAddresses({platform, release}, {mint, epoch, unit, shareMint, number}) {
  const [core, adapterProgram, matcherProgram] = release.components;
  return {
    core, adapterProgram, matcherProgram, shareMint, curve: curveAddresses(platform.curve, mint, epoch),
    pool: poolAddresses(release.wrapper, adapterProgram, mint, epoch, number),
    config: configAddress(platform.register), release: releaseAddress(platform.register, BigInt(release.sequence)), mintSlot: mintSlotAddress(platform.register, mint),
    instance: marketInstanceAddress(platform.register, mint, epoch), price: priceAddress(release.feedProgram, mint, unit), mintRef: mintRefAddress(release.feedProgram, mint),
  };
}

/** Creates the empty market of a reservation. No token moves. */
export function reserveMarket({platform, release}, a, {payer, rentBase, rentPerByte}) {
  const p = a.pool;
  return {
    programId: release.wrapper,
    keys: [
      paying(payer), writable(p.market), writable(release.preState), readonly(platform.quoteMint), readonly(p.oracleAuthority), readonly(a.curve.curve),
      readonly(a.release), readonly(a.price), readonly(a.core), readonly(SYSTEM_PROGRAM),
    ],
    data: pack(['u8', OP.reserveMarket], ['u64', p.number], ['u64', rentBase], ['u64', rentPerByte]),
  };
}

export function graduate({platform, release}, a, {payer, expectedHeadVersion, rentBase, rentPerByte}) {
  const p = a.pool;
  return {
    programId: release.wrapper,
    keys: [
      paying(payer), writable(p.pool), readonly(SYSTEM_PROGRAM), readonly(platform.tokenProgram), readonly(a.core), readonly(a.adapterProgram),
      readonly(a.matcherProgram), readonly(platform.quoteMint), writable(p.reserveReceiver), writable(a.shareMint), readonly(release.preState),
      writable(release.vault), writable(p.market), readonly(p.oracleAuthority), writable(p.adapterState), writable(p.portfolio), writable(p.matcherContext),
      writable(p.releaseEscrow), readonly(a.price), writable(p.feeEscrow), readonly(a.config), writable(p.depositEscrow), writable(p.shareEscrow),
      readonly(platform.curve), writable(a.curve.curve), writable(a.curve.escrow), writable(a.curve.feeEscrow), readonly(a.release), readonly(INSTRUCTIONS_SYSVAR),
      readonly(a.mintRef),
    ],
    data: pack(['u8', OP.graduate], ['u64', expectedHeadVersion], ['u64', rentBase], ['u64', rentPerByte], ['u64', p.number], ['bytes:12', p.bumps]),
  };
}
