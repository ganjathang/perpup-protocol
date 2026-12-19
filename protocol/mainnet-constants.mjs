// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Mainnet constants and small helpers the publisher's policy modules use.
 *
 * In the operator's repository these values come from the shared Mainnet qualification and cluster modules,
 * which also hold the network readers, providers and operator infrastructure that are not part of this release.
 * The values here are copies of those definitions; the exporting repository checks them against the originals
 * in a test, so they cannot drift silently. Only what the publisher reads is kept: of each pool layout the program
 * that owns the pool, its account size and the offsets of its two mints (the first-observation gate and the venue
 * registry lookup); the operator's reader also knows vault, liquidity and price offsets and further venues that the
 * publisher never uses.
 */
import {createPrivateKey} from 'node:crypto';

/** Genesis hash of Solana Mainnet; the publisher reads pool accounts only from a cluster with this genesis. */
export const MAINNET_GENESIS = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
/** Mainnet USDC mint (classic SPL Token, 6 decimals): the quote every observation is priced in. */
export const MAINNET_USDC_MINT = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v';
/** Wrapped SOL mint. */
export const WRAPPED_SOL = 'So11111111111111111111111111111111111111112';
/** Snapshot freshness limit of the pool reader, in seconds. */
export const maxAgeSeconds = 30;

/**
 * Account layouts of the Mainnet pool programs the publisher can read: owner program, account size and the byte
 * offsets of the two mints. Raydium AMM v4 is listed so that a registry entry for its program resolves; the
 * generation registers no venue for it.
 */
export const pairLayouts = Object.freeze({
  orca: {owner: 'whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc', size: 653, mints: [101, 181]},
  raydium: {owner: 'CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK', size: 1544, mints: [73, 105]},
  'raydium-v4': {owner: '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8', size: 752, mints: [400, 432]},
  meteora: {owner: 'LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo', size: 904, mints: [88, 120]},
});

const ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';

/** Base58 text of a byte buffer (Solana address encoding). */
export function encodeAddress(bytes) {
  let value = BigInt('0x' + (bytes.toString('hex') || '0'));
  let encoded = '';
  while (value > 0n) {
    encoded = ALPHABET[Number(value % 58n)] + encoded;
    value /= 58n;
  }
  for (const byte of bytes) {
    if (byte !== 0) break;
    encoded = '1' + encoded;
  }
  return encoded;
}

const PKCS8_ED25519_PREFIX = Buffer.from('302e020100300506032b657004220420', 'hex');
const ED25519_SEED_BYTES = 32;

/** A Node KeyObject from a 32-byte Ed25519 seed; the temporary DER copy of the seed is zeroed on every path. */
export function ed25519PrivateKeyFromSeed(seed) {
  if (!Buffer.isBuffer(seed) && !(seed instanceof Uint8Array)) throw new Error('ED25519_SEED_LENGTH');
  if (seed.length !== ED25519_SEED_BYTES) throw new Error('ED25519_SEED_LENGTH');
  const der = Buffer.concat([PKCS8_ED25519_PREFIX, seed]);
  try {
    return createPrivateKey({key: der, format: 'der', type: 'pkcs8'});
  } finally {
    der.fill(0);
  }
}
