// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// An offer is a coin with the terms its opener chose. Its hash names every account of the offer.
import {createHash} from 'node:crypto';
import {encodeBase58} from '../../../../client/lib/solana.mjs';
import {isKey, pack} from './bytes.mjs';

export const USDC = 1_000_000n;
/** The least target is what a pool needs to hold Core's least margin with the fee of taking a position over. */
export const TERM_RANGES = {target: [2n * USDC, 1_000_000n * USDC], curveFee: [80n, 9_999n], tradingFee: [10n, 1_000n], leverage: [2n, 3n],
  kind: [0n, 1n]};
/** How the pool fills, chosen by the opener: a bonding curve along its price path, or a fair launch at one price. */
export const KINDS = {curve: 0n, fair: 1n};
/** The names of the terms: the numbers, each inside its range, and the price account of the market. */
export const TERM_NAMES = [...Object.keys(TERM_RANGES), 'priceAccount'];

/** Throws unless the term is inside its range; a target is also a whole number of USDC. */
export function checkTerm(name, value) {
  if (name === 'priceAccount') {
    if (!isKey(value)) throw new RangeError(`priceAccount: ${value} is not an address`);
    return value;
  }
  const [least, most] = TERM_RANGES[name];
  if (typeof value !== 'bigint' || value < least || value > most || (name === 'target' && value % USDC !== 0n)) {
    throw new RangeError(`${name}: ${value} is out of range`);
  }
  return value;
}

/** The terms of `source`, each checked, and nothing else of it. */
export const termsOf = source => Object.fromEntries(TERM_NAMES.map(name => [name, checkTerm(name, source?.[name])]));

export function offerId({coin, ...source}) {
  const {target, curveFee, tradingFee, leverage, priceAccount, kind} = termsOf(source);
  return createHash('sha256').update('PUOFFER2').update(pack(['key', coin], ['u64', target], ['u16', curveFee], ['u16', tradingFee],
    ['u8', leverage], ['key', priceAccount], ['u8', kind])).digest();
}

/** The offer as the records and the addresses of `addresses.mjs` name it. */
export const offerKey = offer => encodeBase58(offerId(offer));

const seeds = (tag, ...rest) => [Buffer.from(tag), ...rest];
const index = epoch => pack(['u16', epoch]);

export const curveSeeds = (offer, epoch) => seeds('curv', offer, index(epoch));
export const slotSeeds = offer => seeds('mnts', offer);
export const marketSeeds = (offer, epoch) => seeds('mkti', offer, index(epoch));
/** The pool's record holds the curve's address and has no room for the offer, so its seeds name the curve. */
export const poolSeeds = (curve, epoch) => seeds('curv', pack(['key', curve]), index(epoch));
