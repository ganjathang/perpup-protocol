// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// FEED instructions and the signed observation, section 8 of the contract.
import {createHash} from 'node:crypto';
import {ED25519_PROGRAM, INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, mintRefAddress, observationAddress, priceAddress} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {payer as paying, readonly, writable} from './metas.mjs';

export const WSOL_MINT = 'So11111111111111111111111111111111111111112';
const TWO_HOP = 1;
const MESSAGE_SIZE = 256;

const instruction = (feed, keys, ...fields) => ({programId: feed, keys, data: pack(...fields)});

export const initMintRef = (feed, {payer, mint, fund}) => instruction(feed,
  [paying(payer), writable(mintRefAddress(feed, mint)), readonly(SYSTEM_PROGRAM)], ['u8', 3], ['key', mint], ['u64', fund]);

export const initPrice = (feed, {payer, mint, unit, fund}) => instruction(feed,
  [paying(payer), writable(priceAddress(feed, mint, unit)), readonly(mintRefAddress(feed, mint)), readonly(SYSTEM_PROGRAM)], ['u8', 4], ['i8', unit], ['u64', fund]);

export const publish = (feed, {mint, unit}) => instruction(feed, [writable(priceAddress(feed, mint, unit)), readonly(mintRefAddress(feed, mint))], ['u8', 5]);

/** The instruction directly before it has to be the Ed25519 verification of the leg's message. */
export const observe = (feed, {payer, mint, venue, pool, fund, signerMask}) => instruction(feed,
  [paying(payer), writable(observationAddress(feed, venue, mint, pool, signerMask)), readonly(INSTRUCTIONS_SYSVAR), readonly(SYSTEM_PROGRAM)], ['u8', 0], ['u64', fund]);

/** `predecessor` is used before this FEED has history. Pass [null] for the layout without a signer mask. */
export function aggregate(feed, {mint, flags, legs, predecessor, signerMasks = [1]}) {
  if (!Array.isArray(legs) || legs.length !== 2) throw new Error('aggregate needs two legs');
  if (!Array.isArray(signerMasks) || signerMasks.length < 1 || signerMasks.length > 2
      || !Array.from(signerMasks).every(mask => mask === null || Number.isInteger(mask))
      || (signerMasks.length === 2 && (signerMasks.includes(null) || signerMasks[0] === signerMasks[1]))) {
    throw new Error('aggregate needs one signer mask or two distinct signer masks');
  }
  const pair = mask => legs.map(({venue, pool}) => readonly(observationAddress(feed, venue, mint, pool, mask)));
  return instruction(feed, [
    writable(mintRefAddress(feed, mint)), ...pair(signerMasks[0]),
    readonly(flags & TWO_HOP ? mintRefAddress(feed, WSOL_MINT) : SYSTEM_PROGRAM), readonly(predecessor ? mintRefAddress(predecessor, mint) : SYSTEM_PROGRAM),
    ...signerMasks.slice(1).flatMap(pair),
  ], ['u8', 1]);
}

/** Identity of a round: both legs, sorted by their bytes, and the WSOL values they convert with. */
export function pairDigest({unit, flags, observedSlot, observedTime, wsolPrice, wsolConf, legs}) {
  const packed = legs.map(leg => pack(['u16', leg.venue], ['key', leg.pool], ['u8', flags], ['u64', leg.price], ['u64', leg.conf], ['u64', leg.depth],
    ['u64', wsolPrice], ['u64', wsolConf])).sort(Buffer.compare);
  return createHash('sha256').update('PERPUP_PAIR_V1').update(pack(['u64', observedSlot], ['i64', observedTime], ['i8', unit]))
    .update(Buffer.concat(packed)).digest().subarray(0, 24);
}

/** The 256 bytes the publisher signs for leg 0 or 1 of a round. */
export function observationMessage({feed, genesisHash}, round, index) {
  const [own, peer] = [round.legs[index], round.legs[1 - index]];
  return pack(['bytes:16', 'PERPUP_FEED_OBS4'], ['bytes:32', genesisHash], ['key', feed], ['key', round.mint], ['key', own.pool], ['key', peer.pool],
    ['u16', own.venue], ['u16', peer.venue], ['u8', round.baseDecimals], ['u8', round.quoteDecimals], ['i8', round.unit], ['u8', round.flags],
    ['u64', own.price], ['u64', own.conf], ['u64', own.depth], ['u64', round.observedSlot], ['i64', round.observedTime], ['u64', own.signedSlot],
    ['bytes:24', pairDigest(round)]);
}

/** The only form of the Ed25519 instruction the FEED accepts: one signature, all parts inside. */
export function verifyObservation({publisher, signature, message}) {
  const [key, signatureAt, messageAt, here] = [16, 48, 112, 0xffff];
  const header = [signatureAt, here, key, here, messageAt, MESSAGE_SIZE, here].map(value => ['u16', value]);
  return {programId: ED25519_PROGRAM, keys: [],
    data: pack(['u8', 1], ['u8', 0], ...header, ['key', publisher], ['bytes:64', signature], [`bytes:${MESSAGE_SIZE}`, message])};
}
