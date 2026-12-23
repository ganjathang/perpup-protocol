// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

const [SCALE, BPS] = [1_000_000n, 10_000n];
export const quotientUp = (a, b, divisor) => (a * b + divisor - 1n) / divisor;
export const quoteNotional = (quantity, mark) => quotientUp(quantity, mark, SCALE);

/** Core computeMarginReq uses two upward divisions, for both margin and opening fees. */
export const marginCharge = (quantity, mark, bps) => quotientUp(quoteNotional(quantity, mark), bps, BPS);

/** Core charges only the part that opens for this trader, including a hand-over received. */
export function traderFee({quantity, closing, market}) {
  return closing ? 0n : marginCharge(quantity, market.mark, market.tradeFeeBps);
}

/** Free collateral at the adverse price limit, using the reviewed mark and exact change in locked margin. */
export function worstPriceBalance({settled, lockedAfter, market, quantity, limit, isBuy, closing}) {
  const againstMark = isBuy ? limit - market.mark : market.mark - limit;
  const spread = againstMark > 0n ? quoteNotional(quantity, againstMark) : 0n;
  const free = settled.capital + settled.lockedMargin - lockedAfter - spread - traderFee({quantity, closing, market});
  return free > 0n ? free : 0n;
}
