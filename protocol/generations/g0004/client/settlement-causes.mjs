// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Why `SettleLocked` of the released line is refused: the codes of its Wrapper's `Layout.lean`, and Core's 107 where
// the Wrapper itself has the pool refreshed.

/** The pool cannot pay its loss (107, and so its portfolio is not current: 1417) or has too little free money (1443). */
const NO_FREE_MONEY = [107, 1417, 1443];
/** The mark has not taken the price (1418), there is no usable one (1433), or the market's is too old (1471). */
const PRICE = [1418, 1433, 1471];

export function settlementCause(code) {
  if (NO_FREE_MONEY.includes(code)) {
    return 'the pool has no free money for it: it waits for a smaller position of the pool, a deposit into the pool, '
      + 'or the end of the market';
  }
  if (PRICE.includes(code)) return 'the settlement needs a newer published price than the market can take now';
  return `the settlement is refused (${code})`;
}
