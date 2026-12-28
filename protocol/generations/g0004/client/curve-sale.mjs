// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a curve pays for shares now, after its fee. A curve of this line also pays the seller's part of the pot; the
// released Curve's arithmetic is in its `Curve/Trade.lean`.
import {quoteSale} from './curve-quote.mjs';

const BPS = 10_000n;

/** Of an open curve, for at most its supply. */
export function sale(curve, supply, shares) {
  if (curve.offer === undefined) return released(curve, supply, shares);
  const quoted = quoteSale(curve, supply, shares);
  if (!quoted.ok) throw new Error(`the curve takes no such sale: ${quoted.refusal}`);
  return quoted.total;
}

function released({reserve, virtualQuote, virtualShares, feeBps}, supply, shares) {
  const out = shares === supply ? reserve : shares * virtualQuote / (virtualShares + shares);
  if (out === 0n) return 0n;
  const fee = (out * feeBps + BPS - 1n) / BPS;
  return out - (fee < out - 1n ? fee : out - 1n);
}
