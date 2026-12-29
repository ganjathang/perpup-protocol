// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The two instructions of the Wrapper. The graduation transaction ends with the released Curve's
// `FinalizeHandover`, which `finalizeHandover` of the released client builds from the same addresses.
import {finalizeHandover as releasedFinalize} from '../../../g0003/client/instructions/graduation.mjs';
import {INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, configAddress, curveAddresses, marketRecordAddress, poolAddresses,
  releaseAddress, slotAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {offerKey, termsOf} from '../offer.mjs';
import {payer as paying, readonly, writable} from './metas.mjs';

export const OP = {identity: 1, graduate: 6, reserveMarket: 24};
/** The released Curve's instruction, without the mint's reference account: this line's Wrapper takes none. */
export function finalizeHandover(manifest, a, terms) {
  const built = releasedFinalize(manifest, {...a, mintRef: null}, terms);
  return {...built, keys: built.keys.filter(meta => meta.pubkey !== null)};
}

/**
 * Every address of the graduation of the coin `mint` with its terms and epoch, with its price account `price` and the
 * reservation `number`. The price account is a keypair account of the price program, the one that the terms name;
 * `reservationNumber` gives the numbers under which the client looks for the reservations made with it.
 */
export function graduationAddresses({platform, release}, {mint, terms, epoch, price, shareMint, number}) {
  const [core, adapterProgram, matcherProgram] = release.components;
  const chosen = termsOf(terms);
  if (price !== chosen.priceAccount) throw new Error(`the price account of these terms is ${chosen.priceAccount}, not ${price}`);
  const offer = offerKey({coin: mint, ...chosen});
  const curve = curveAddresses(platform.curve, offer, epoch);
  return {
    core, adapterProgram, matcherProgram, shareMint, curve,
    pool: poolAddresses(release.wrapper, adapterProgram, curve.curve, epoch, number),
    config: configAddress(platform.register), release: releaseAddress(platform.register, BigInt(release.sequence)), mintSlot: slotAddress(platform.register, offer),
    instance: marketRecordAddress(platform.register, offer, epoch), price,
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

/**
 * The transactions that start the market of a full curve that was opened again, where `purchase` is what brings it back
 * to its target and `start` the instructions of the graduation. One wallet that pays both gets one transaction, so that
 * no sale comes between them; otherwise the purchase is its own. The compute budget is the caller's.
 */
export function startAfterPurchase(purchase, start) {
  const buyer = purchase.keys[0].pubkey;
  const payer = start.graduate.keys[0].pubkey;
  const market = [start.publish, start.graduate, start.finalize].filter(Boolean);
  return buyer === payer ? [[...market.slice(0, -2), purchase, ...market.slice(-2)]] : [[purchase], market];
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
    ],
    data: pack(['u8', OP.graduate], ['u64', expectedHeadVersion], ['u64', rentBase], ['u64', rentPerByte], ['u64', p.number], ['bytes:12', p.bumps]),
  };
}
