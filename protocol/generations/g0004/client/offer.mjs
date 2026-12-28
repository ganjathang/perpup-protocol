// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// An offer is a coin with the terms its opener chose. Its hash names every account of the offer.
import {createHash} from 'node:crypto';
import {encodeBase58} from '../../../../client/lib/solana.mjs';
import {pack} from './bytes.mjs';

export const USDC = 1_000_000n;
export const TERM_RANGES = {target: [USDC, 1_000_000n * USDC], curveFee: [80n, 9_999n], tradingFee: [10n, 1_000n]};

/** Throws unless the term is inside its range; a target is also a whole number of USDC. */
export function checkTerm(name, value) {
  const [least, most] = TERM_RANGES[name];
  if (typeof value !== 'bigint' || value < least || value > most || (name === 'target' && value % USDC !== 0n)) {
    throw new RangeError(`${name}: ${value} is out of range`);
  }
  return value;
}

/** The three terms of `source`, each inside its range, and nothing else of it. */
export const termsOf = source => Object.fromEntries(Object.keys(TERM_RANGES).map(name => [name, checkTerm(name, source?.[name])]));

export function offerId({coin, target, curveFee, tradingFee}) {
  checkTerm('target', target);
  checkTerm('curveFee', curveFee);
  checkTerm('tradingFee', tradingFee);
  return createHash('sha256').update('PUOFFER1')
    .update(pack(['key', coin], ['u64', target], ['u16', curveFee], ['u16', tradingFee])).digest();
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
