// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Meteora DLMM (`venue: 3`) off-chain price, depth and LbPair header decoder
 * for Generation 2 (`g0002`) oracle qualification. Zero external dependencies.
 */
import { encodeBase58 } from '../../../../client/lib/solana.mjs';

export const METEORA_DLMM_PROGRAM = 'LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo';
export const METEORA_VENUE_ID = 3;
export const DLMM_BPS_DEN = 10_000n;
const PRICE_Q = 10n ** 18n;
const LB_PAIR_LEN = 904;
const LB_PAIR_OFF = {
  activeId: 76,
  binStep: 80,
  tokenXMint: 88,
  tokenYMint: 120,
  reserveX: 152,
  reserveY: 184,
};

function powRatioScaled(num, den, exp) {
  let result = PRICE_Q;
  let baseNum = BigInt(num);
  let baseDen = BigInt(den);
  let e = BigInt(exp);
  if (e < 0n) {
    e = -e;
    [baseNum, baseDen] = [baseDen, baseNum];
  }
  let base = (baseNum * PRICE_Q) / baseDen;
  while (e > 0n) {
    if (e & 1n) result = (result * base) / PRICE_Q;
    e >>= 1n;
    if (e > 0n) base = (base * base) / PRICE_Q;
  }
  return result;
}

/**
 * Exact BigInt computation of a Meteora DLMM bin price in quote E6 per lot of `10^lotExp` whole base tokens:
 *   priceE6 = floor((1 + binStep / 10000)^activeId * 10^(baseDecimals + lotExp - quoteDecimals + 6))
 */
export function dlmmBinPriceE6(activeId, binStep, baseDecimals, quoteDecimals, lotExp = 0) {
  if (!Number.isInteger(activeId) || Math.abs(activeId) > 500_000) {
    throw new Error('activeId out of bounds');
  }
  if (!Number.isInteger(binStep) || binStep <= 0 || binStep > 10_000) {
    throw new Error('binStep must be in 1..10000');
  }
  const ratio = powRatioScaled(DLMM_BPS_DEN + BigInt(binStep), DLMM_BPS_DEN, activeId);
  const exp10 = Number(baseDecimals) + Number(lotExp) - Number(quoteDecimals) + 6;
  if (exp10 >= 0) {
    return (ratio * 10n ** BigInt(exp10)) / PRICE_Q;
  }
  return ratio / (PRICE_Q * 10n ** BigInt(-exp10));
}

/**
 * Aggregates quote-denominated bid and ask liquidity across DLMM bins within `±bandBps` of `activeId`.
 * Each bin is `{ binId, amountX, amountY }` in base/quote atoms.
 */
export function estimateDlmmDepthWithinBps({
  activeId,
  binStep,
  bins = [],
  bandBps = 200,
  baseDecimals,
  quoteDecimals,
  lotExp = 0,
}) {
  const priceE6 = dlmmBinPriceE6(activeId, binStep, baseDecimals, quoteDecimals, lotExp);
  const maxStepDelta = Math.floor(bandBps / binStep);
  const lotPow = Number(baseDecimals) + Number(lotExp);
  const qDec = Number(quoteDecimals);
  const yToE6 = yAtoms =>
    qDec >= 6 ? yAtoms / (10n ** BigInt(qDec - 6)) : yAtoms * (10n ** BigInt(6 - qDec));
  let bidDepthE6 = 0n;
  let askDepthE6 = 0n;
  let activeBins = 0;

  for (const bin of bins) {
    if (Math.abs(bin.binId - activeId) > maxStepDelta) continue;
    const xAtoms = BigInt(bin.amountX ?? 0n);
    const yAtoms = BigInt(bin.amountY ?? 0n);
    if (xAtoms === 0n && yAtoms === 0n) continue;
    activeBins += 1;
    const binPrice = dlmmBinPriceE6(bin.binId, binStep, baseDecimals, quoteDecimals, lotExp);
    if (binPrice === 0n) throw new Error(`bin price underflowed to 0 at binId ${bin.binId}`);
    const xInQuoteE6 = lotPow >= 0
      ? (xAtoms * binPrice) / (10n ** BigInt(lotPow))
      : xAtoms * binPrice * (10n ** BigInt(-lotPow));
    const yInQuoteE6 = yToE6(yAtoms);
    if (bin.binId < activeId) bidDepthE6 += yInQuoteE6;
    else if (bin.binId > activeId) askDepthE6 += xInQuoteE6;
    else {
      bidDepthE6 += yInQuoteE6;
      askDepthE6 += xInQuoteE6;
    }
  }
  return {
    priceE6,
    depthE6: bidDepthE6 + askDepthE6,
    depthQuoteAtoms: bidDepthE6 + askDepthE6,
    bidDepthE6,
    askDepthE6,
    bidDepthAtoms: bidDepthE6,
    askDepthAtoms: askDepthE6,
    activeBins,
  };
}

/** Minimal decoder for Meteora DLMM `LbPair` account headers (`activeId`, `binStep`, mints, reserves). */
export function decodeLbPairHeader(raw) {
  const buf = Buffer.from(raw);
  if (buf.length !== LB_PAIR_LEN) {
    throw new Error(`LbPair invalid length: expected ${LB_PAIR_LEN} bytes, got ${buf.length}`);
  }
  return {
    activeId: buf.readInt32LE(LB_PAIR_OFF.activeId),
    binStep: buf.readUInt16LE(LB_PAIR_OFF.binStep),
    tokenXMint: encodeBase58(buf.subarray(LB_PAIR_OFF.tokenXMint, LB_PAIR_OFF.tokenXMint + 32)),
    tokenYMint: encodeBase58(buf.subarray(LB_PAIR_OFF.tokenYMint, LB_PAIR_OFF.tokenYMint + 32)),
    reserveX: encodeBase58(buf.subarray(LB_PAIR_OFF.reserveX, LB_PAIR_OFF.reserveX + 32)),
    reserveY: encodeBase58(buf.subarray(LB_PAIR_OFF.reserveY, LB_PAIR_OFF.reserveY + 32)),
  };
}
