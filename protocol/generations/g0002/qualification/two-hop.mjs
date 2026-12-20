// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Generation 2 two-hop WSOL-to-USDC conversion, canonical 24-byte `pairDigest`,
 * route selection and `PERPUP_FEED_OBS3` 256-byte Ed25519 encoding/signing.
 * Matches `sources/feed/Feed.lean` bit-for-bit. Zero external dependencies.
 */
import { createHash, createPublicKey, sign as edSign, verify as edVerify } from 'node:crypto';
import { decodeBase58 } from '../../../../client/lib/solana.mjs';

export const FEED_DOMAIN_V3 = 'PERPUP_FEED_OBS3';
export const PAIR_DIGEST_DOMAIN_V1 = 'PERPUP_PAIR_V1';
export const FEED_MSG_LEN = 256;
export const OBS_FLAG_TWO_HOP_WSOL = 1;
export const PRICE_AGREEMENT_BPS = 100n;
export const MAX_REF_SLOT_DELTA = 2n;
const BPS = 10_000n;
const SCALE_E6 = 1_000_000n;
const SPKI_ED25519_PREFIX = Buffer.from('302a300506032b6570032100', 'hex');
const satSub = (a, b) => (a > b ? a - b : 0n);
const mulDivFloor = (a, b, d) => (a * b) / d;
const mulDivCeil = (a, b, d) => (a * b + d - 1n) / d;

const toKey32 = value => {
  if (typeof value === 'string') return decodeBase58(value, 32);
  const b = Buffer.from(value);
  if (b.length !== 32) throw new Error(`expected 32-byte key, got ${b.length}`);
  return b;
};

function encodePairLeg(venue, pool, flags, price, conf, depth, refPrice, refConf) {
  const b = Buffer.alloc(75);
  b.writeUInt16LE(Number(venue), 0);
  toKey32(pool).copy(b, 2);
  b[34] = Number(flags ?? 0) & 0xff;
  b.writeBigUInt64LE(BigInt(price ?? 0n), 35);
  b.writeBigUInt64LE(BigInt(conf ?? 0n), 43);
  b.writeBigUInt64LE(BigInt(depth ?? 0n), 51);
  b.writeBigUInt64LE(BigInt(refPrice ?? 0n), 59);
  b.writeBigUInt64LE(BigInt(refConf ?? 0n), 67);
  return b;
}

/**
 * Deterministic 24-byte `pairDigest` matching DESIGN.md:
 *   SHA-256("PERPUP_PAIR_V1" || obsSlot_le || obsTime_le || lotExp_i8 || canonical_sort(legA, legB))
 * Invariant under swapping leg A and leg B.
 */
export function computePairDigest({
  obsSlot = 0n,
  obsTime = 0n,
  lotExp = 0,
  flags = 0,
  venueA,
  poolA,
  flagsA = flags,
  priceA = 0n,
  confA = 0n,
  depthA = 0n,
  refPriceA = 0n,
  refConfA = 0n,
  venueB,
  poolB,
  flagsB = flags,
  priceB = 0n,
  confB = 0n,
  depthB = 0n,
  refPriceB = 0n,
  refConfB = 0n,
}) {
  const header = Buffer.alloc(17);
  header.writeBigUInt64LE(BigInt(obsSlot), 0);
  header.writeBigInt64LE(BigInt(obsTime), 8);
  header.writeInt8(Number(lotExp), 16);
  const legA = encodePairLeg(venueA, poolA, flagsA, priceA, confA, depthA, refPriceA, refConfA);
  const legB = encodePairLeg(venueB, poolB, flagsB, priceB, confB, depthB, refPriceB, refConfB);
  const [first, second] = Buffer.compare(legA, legB) <= 0 ? [legA, legB] : [legB, legA];
  return createHash('sha256')
    .update(PAIR_DIGEST_DOMAIN_V1)
    .update(header)
    .update(first)
    .update(second)
    .digest()
    .subarray(0, 24);
}

/**
 * Exact mirror of `Feed.lean:twoHopConvert`: outward-rounded two-hop WSOL-to-USDC conversion.
 */
export function computeTwoHopUsdc({ priceWsolE6, confWsolE6, depthWsolE6, solPriceE6, solConfE6 }) {
  const pT = BigInt(priceWsolE6);
  const cT = BigInt(confWsolE6);
  const dWsol = BigInt(depthWsolE6);
  const r = BigInt(solPriceE6);
  const dR = BigInt(solConfE6);
  const pUsdc = mulDivFloor(pT, r, SCALE_E6);
  const hiProd = mulDivCeil(pT + cT, r + dR, SCALE_E6);
  const loProd = mulDivFloor(satSub(pT, cT), satSub(r, dR), SCALE_E6);
  const cUpper = hiProd - pUsdc;
  const cLower = pUsdc - loProd;
  const confUsdc = cUpper > cLower ? cUpper : cLower;
  const depthUsdc = mulDivFloor(dWsol, satSub(r, dR), SCALE_E6);
  return { priceUsdcE6: pUsdc, confUsdcE6: confUsdc, depthUsdcAtoms: depthUsdc };
}

function pricesAgree(a, b) {
  if (a.price === undefined || b.price === undefined) return true;
  const pa = BigInt(a.price);
  const pb = BigInt(b.price);
  if (pa <= 0n || pb <= 0n) return false;
  const lo = pa < pb ? pa : pb;
  const hi = pa > pb ? pa : pb;
  return hi - lo <= (lo * PRICE_AGREEMENT_BPS) / BPS;
}

function bestDistinctPair(quotes) {
  const eligible = quotes.filter(q => BigInt(q.depth ?? 0n) > 0n);
  const sorted = [...eligible].sort((a, b) => (BigInt(b.depth) > BigInt(a.depth) ? 1 : BigInt(b.depth) < BigInt(a.depth) ? -1 : 0));
  for (let i = 0; i < sorted.length; i += 1) {
    for (let j = i + 1; j < sorted.length; j += 1) {
      if (sorted[i].venue === sorted[j].venue) continue;
      if (sorted[i].pool !== undefined && sorted[j].pool !== undefined && sorted[i].pool === sorted[j].pool) continue;
      if (!pricesAgree(sorted[i], sorted[j])) continue;
      return [sorted[i], sorted[j]];
    }
  }
  return null;
}

/**
 * Selects the best direct USDC pair across >= 2 distinct venues/pools with positive depth
 * and <= 1% agreement; falls back to two-hop WSOL (`flags = 1`) when `solRef` is fresh,
 * `lotExp === 0`, `mint !== wsolMint`, and `|solRef.obsSlot - obsSlot| <= 2`.
 */
export function selectBestRoute({ directQuotes = [], wsolQuotes = [], solRef = null, mint = null, wsolMint = null, obsSlot = null }) {
  const direct = bestDistinctPair(directQuotes);
  if (direct) return { mode: 'direct-usdc', flags: 0, pair: direct };
  const refOk =
    solRef &&
    solRef.fresh &&
    Number(solRef.lotExp ?? 0) === 0 &&
    (mint === null || wsolMint === null || mint !== wsolMint) &&
    (obsSlot === null ||
      solRef.obsSlot === undefined ||
      (BigInt(solRef.obsSlot) >= BigInt(obsSlot)
        ? BigInt(solRef.obsSlot) - BigInt(obsSlot)
        : BigInt(obsSlot) - BigInt(solRef.obsSlot)) <= MAX_REF_SLOT_DELTA);
  if (refOk) {
    const wsol = bestDistinctPair(wsolQuotes);
    if (wsol) return { mode: 'two-hop-wsol', flags: OBS_FLAG_TWO_HOP_WSOL, pair: wsol, solRef };
  }
  return null;
}

/** Encodes a 256-byte `PERPUP_FEED_OBS3` message matching `Feed.lean` `MsgOff`. */
export function encodeObservationV3(obs) {
  const msg = Buffer.alloc(FEED_MSG_LEN);
  msg.write(FEED_DOMAIN_V3, 0, 16, 'ascii');
  toKey32(obs.genesis).copy(msg, 16);
  toKey32(obs.program).copy(msg, 48);
  toKey32(obs.mint).copy(msg, 80);
  toKey32(obs.pool).copy(msg, 112);
  toKey32(obs.peerPool).copy(msg, 144);
  msg.writeUInt16LE(Number(obs.venue), 176);
  msg.writeUInt16LE(Number(obs.peerVenue), 178);
  msg[180] = Number(obs.baseDecimals ?? 6);
  msg[181] = Number(obs.quoteDecimals ?? 6);
  msg.writeInt8(Number(obs.lotExp ?? 0), 182);
  msg[183] = Number(obs.flags ?? 0);
  msg.writeBigUInt64LE(BigInt(obs.price), 184);
  msg.writeBigUInt64LE(BigInt(obs.conf), 192);
  msg.writeBigUInt64LE(BigInt(obs.depth), 200);
  msg.writeBigUInt64LE(BigInt(obs.obsSlot), 208);
  msg.writeBigInt64LE(BigInt(obs.obsTime), 216);
  msg.writeBigUInt64LE(BigInt(obs.signedSlot), 224);
  const digest = Buffer.from(obs.pairDigest);
  if (digest.length !== 24) throw new Error(`pairDigest must be 24 bytes, got ${digest.length}`);
  digest.copy(msg, 232);
  return msg;
}

/** Signs an observation with a Node `KeyObject` or `Keypair` (`client/lib/solana.mjs`). */
export function signObservationV3(obs, signer) {
  const message = encodeObservationV3(obs);
  const signature = typeof signer?.sign === 'function'
    ? Buffer.from(signer.sign(message))
    : edSign(null, message, signer);
  return { message, signature };
}

/** Verifies a 256-byte `PERPUP_FEED_OBS3` signature against a 32-byte or base58 Ed25519 public key. */
export function verifyObservationV3(message, signature, publicKey) {
  const pub = createPublicKey({
    key: Buffer.concat([SPKI_ED25519_PREFIX, toKey32(publicKey)]),
    format: 'der',
    type: 'spki',
  });
  return edVerify(null, Buffer.from(message), pub, Buffer.from(signature));
}
