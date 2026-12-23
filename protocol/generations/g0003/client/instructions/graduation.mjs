// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The two instructions that graduate a curve, sections 7.9 and 10.2 of the contract.
import {INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, configAddress, curveAddresses, marketInstanceAddress, mintRefAddress, mintSlotAddress, poolAddresses, priceAddress,
  releaseAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {payer as paying, readonly, writable} from './metas.mjs';

const POOL_AND_RESERVE_BUMPS = 2;

/** Every address of the graduation of `{mint, epoch}` in `unit` under the release of the manifest. */
export function graduationAddresses({platform, release}, {mint, epoch, unit, shareMint}) {
  const [core, adapterProgram, matcherProgram] = release.components;
  return {
    core, adapterProgram, matcherProgram, shareMint, curve: curveAddresses(platform.curve, mint, epoch), pool: poolAddresses(release.wrapper, adapterProgram, mint, epoch),
    config: configAddress(platform.register), release: releaseAddress(platform.register, BigInt(release.sequence)), mintSlot: mintSlotAddress(platform.register, mint),
    instance: marketInstanceAddress(platform.register, mint, epoch), price: priceAddress(release.feedProgram, mint, unit), mintRef: mintRefAddress(release.feedProgram, mint),
  };
}

export function graduate({platform, release}, a, {payer, expectedHeadVersion, rentBase, rentPerByte}) {
  const p = a.pool;
  return {
    programId: release.wrapper,
    keys: [
      paying(payer), writable(p.pool), readonly(SYSTEM_PROGRAM), readonly(platform.tokenProgram), readonly(a.core), readonly(a.adapterProgram),
      readonly(a.matcherProgram), readonly(platform.quoteMint), writable(p.reserveReceiver), writable(a.shareMint), writable(release.preState),
      writable(release.vault), writable(p.market), readonly(p.oracleAuthority), writable(p.adapterState), writable(p.portfolio), writable(p.matcherContext),
      writable(p.releaseEscrow), readonly(a.price), writable(p.feeEscrow), readonly(a.config), writable(p.depositEscrow), writable(p.shareEscrow),
      readonly(platform.curve), writable(a.curve.curve), writable(a.curve.escrow), writable(a.curve.feeEscrow), readonly(a.release), readonly(INSTRUCTIONS_SYSVAR),
      readonly(a.mintRef),
    ],
    data: pack(['u8', 6], ['u64', expectedHeadVersion], ['u64', rentBase], ['u64', rentPerByte], ['bytes:12', p.bumps]),
  };
}

/** The unit travels as its byte, extended with zeros: unit -1 is 255. */
export function finalizeHandover({platform, release}, a, {payer, unit, instanceFund}) {
  const p = a.pool;
  const tail = p.bumps.slice(POOL_AND_RESERVE_BUMPS);
  return {
    programId: platform.curve,
    keys: [
      writable(a.curve.curve), readonly(a.config), readonly(a.release), readonly(a.price), readonly(a.shareMint), readonly(a.curve.escrow), readonly(release.vault),
      readonly(p.reserveReceiver), readonly(INSTRUCTIONS_SYSVAR), readonly(release.verifier), readonly(platform.register), writable(a.mintSlot), writable(a.instance),
      paying(payer), readonly(SYSTEM_PROGRAM), readonly(p.pool), readonly(release.preState), readonly(p.market), readonly(p.portfolio), readonly(p.matcherContext),
      readonly(p.adapterState), readonly(a.mintRef), readonly(p.depositEscrow), readonly(p.shareEscrow), readonly(p.releaseEscrow), readonly(p.feeEscrow),
    ],
    data: pack(['u8', 31], ['u64', instanceFund], ['u64', BigInt.asUintN(8, BigInt(unit))], ['u8', tail.length], [`bytes:${tail.length}`, tail]),
  };
}
