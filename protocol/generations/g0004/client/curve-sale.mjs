// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the released Curve pays for shares now, after its fee: its arithmetic in `Curve/Trade.lean`.
const BPS = 10_000n;

export function sale({reserve, virtualQuote, virtualShares, feeBps}, supply, shares) {
  const out = shares === supply ? reserve : shares * virtualQuote / (virtualShares + shares);
  if (out === 0n) return 0n;
  const fee = (out * feeBps + BPS - 1n) / BPS;
  return out - (fee < out - 1n ? fee : out - 1n);
}
