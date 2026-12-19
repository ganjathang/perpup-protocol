// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The FEED wire formats (Feed.lean is the reference): the 256-byte signed observation, the Ed25519 precompile
// instruction FEED accepts, the record and market-feed PDAs and the account layouts the publisher reads back.
import {createHash} from 'node:crypto';
import {decodeBase58} from '../../sources/feed/feed-constants.mjs';
import {encodeAddress} from '../../../../mainnet-constants.mjs';

export {decodeBase58, encodeAddress};

export const DOMAIN_TAG = Buffer.from('PERPUP_FEED_OBS1', 'ascii');
export const MSG_LEN = 256;
export const MSG_OFFSETS = Object.freeze({
  genesis: 16, program: 48, mint: 80, quoteMint: 112, venue: 144, baseDecimals: 146, quoteDecimals: 147,
  reserved: 148, dex: 152, pool: 184, price: 216, conf: 224, obsSlot: 232, obsTime: 240, signedSlot: 248,
});
// One signature, every offset inside the instruction itself (index u16::MAX): Feed.lean ED_HEADER_0/1.
export const ED_OFFSETS = Object.freeze({publicKey: 16, signature: 48, message: 112});
export const ED_DATA_LEN = ED_OFFSETS.message + MSG_LEN;

export const RECORD = Object.freeze({
  size: 224, magic: Buffer.from('PUEVID02', 'ascii'), mint: 8, venue: 40, dex: 48, pool: 80, price: 112, conf: 120,
  obsSlot: 128, obsTime: 136, signedSlot: 144, publisher: 152, quoteMint: 184, baseDecimals: 216, quoteDecimals: 217, bump: 218,
});
// Pythv2 layout in bytes 0 to 134 plus the FEED extension binding the feed to the two records it came from.
export const MARKET_FEED = Object.freeze({
  size: 216, discriminator: Buffer.from('22f123639d7ef4cd', 'hex'), price: 73, conf: 81, publishTime: 93, postedSlot: 125,
  recordA: 136, recordB: 168, obsTimeA: 200, obsTimeB: 208,
});

export const ERRORS = Object.freeze({
  1000: 'badInstruction', 1001: 'badAccounts', 1002: 'badSysvar', 1003: 'noSignature', 1004: 'badPublisher',
  1005: 'badDomain', 1006: 'badPair', 1007: 'badVenue', 1008: 'badRecord', 1009: 'badPrice', 1010: 'stale',
  1011: 'replayed', 1012: 'sameVenue', 1013: 'disagree', 1014: 'samePool', 1015: 'wideConfidence',
});

export const ED25519_PROGRAM = 'Ed25519SigVerify111111111111111111111111111';
export const INSTRUCTIONS_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';
export const SYSTEM_PROGRAM = '11111111111111111111111111111111';
export const RENT_SYSVAR = 'SysvarRent111111111111111111111111111111111';

const U64_MAX = (1n << 64n) - 1n;
const I64_MAX = (1n << 63n) - 1n;

export function key32(value, name) {
  const bytes = Buffer.isBuffer(value) ? value : typeof value === 'string' ? decodeBase58(value) : null;
  if (!bytes || bytes.length !== 32) throw new Error(`${name} must be a 32-byte key`);
  return bytes;
}

function u64(value, name, max = U64_MAX) {
  if (typeof value !== 'bigint' || value < 0n || value > max) throw new Error(`${name} must be a u64 bigint`);
  return value;
}

/** The exact bytes the publisher signs (Feed.lean MsgOff). Every field is validated for its width. */
export function encodeObservation(o) {
  const m = Buffer.alloc(MSG_LEN);
  DOMAIN_TAG.copy(m, 0);
  key32(o.genesis, 'genesis').copy(m, MSG_OFFSETS.genesis);
  key32(o.program, 'program').copy(m, MSG_OFFSETS.program);
  key32(o.mint, 'mint').copy(m, MSG_OFFSETS.mint);
  key32(o.quoteMint, 'quoteMint').copy(m, MSG_OFFSETS.quoteMint);
  if (!Number.isInteger(o.venue) || o.venue < 1 || o.venue > 0xffff) throw new Error('venue must be a u16 id');
  m.writeUInt16LE(o.venue, MSG_OFFSETS.venue);
  for (const k of ['baseDecimals', 'quoteDecimals']) {
    if (!Number.isInteger(o[k]) || o[k] < 0 || o[k] > 255) throw new Error(`${k} must be a u8`);
    m.writeUInt8(o[k], MSG_OFFSETS[k]);
  }
  m.writeUInt32LE(0, MSG_OFFSETS.reserved);
  key32(o.dex, 'dex').copy(m, MSG_OFFSETS.dex);
  key32(o.pool, 'pool').copy(m, MSG_OFFSETS.pool);
  m.writeBigUInt64LE(u64(o.price, 'price'), MSG_OFFSETS.price);
  m.writeBigUInt64LE(u64(o.conf, 'conf'), MSG_OFFSETS.conf);
  m.writeBigUInt64LE(u64(o.obsSlot, 'obsSlot'), MSG_OFFSETS.obsSlot);
  m.writeBigInt64LE(u64(o.obsTime, 'obsTime', I64_MAX), MSG_OFFSETS.obsTime);
  m.writeBigUInt64LE(u64(o.signedSlot, 'signedSlot'), MSG_OFFSETS.signedSlot);
  return m;
}

export function decodeObservation(m) {
  if (!Buffer.isBuffer(m) || m.length !== MSG_LEN || !m.subarray(0, 16).equals(DOMAIN_TAG)) throw new Error('not a FEED observation');
  const key = k => Buffer.from(m.subarray(MSG_OFFSETS[k], MSG_OFFSETS[k] + 32));
  return {
    genesis: key('genesis'), program: key('program'), mint: key('mint'), quoteMint: key('quoteMint'),
    venue: m.readUInt16LE(MSG_OFFSETS.venue), baseDecimals: m[MSG_OFFSETS.baseDecimals],
    quoteDecimals: m[MSG_OFFSETS.quoteDecimals], reserved: m.readUInt32LE(MSG_OFFSETS.reserved),
    dex: key('dex'), pool: key('pool'), price: m.readBigUInt64LE(MSG_OFFSETS.price),
    conf: m.readBigUInt64LE(MSG_OFFSETS.conf), obsSlot: m.readBigUInt64LE(MSG_OFFSETS.obsSlot),
    obsTime: m.readBigInt64LE(MSG_OFFSETS.obsTime), signedSlot: m.readBigUInt64LE(MSG_OFFSETS.signedSlot),
  };
}

/** Ed25519 precompile instruction data for one signature, as solana-ed25519-program builds it. */
export function ed25519InstructionData(publicKey, signature, message) {
  if (publicKey.length !== 32 || signature.length !== 64 || message.length !== MSG_LEN) throw new Error('bad Ed25519 input');
  const header = Buffer.alloc(16);
  header.writeUInt8(1, 0);
  header.writeUInt8(0, 1);
  [ED_OFFSETS.signature, 0xffff, ED_OFFSETS.publicKey, 0xffff, ED_OFFSETS.message, MSG_LEN, 0xffff]
    .forEach((v, i) => header.writeUInt16LE(v, 2 + 2 * i));
  return Buffer.concat([header, publicKey, signature, message]);
}

// Ed25519 point decompression test (RFC 8032 5.1.3): a PDA must not be a curve point.
const P = (1n << 255n) - 19n;
const D = (-121665n * modPow(121666n, P - 2n, P)) % P;
function modPow(base, exp, mod) {
  let result = 1n;
  base = ((base % mod) + mod) % mod;
  for (; exp > 0n; exp >>= 1n, base = (base * base) % mod) if (exp & 1n) result = (result * base) % mod;
  return result;
}
export function isOnCurve(bytes) {
  const y = BigInt('0x' + Buffer.from(bytes).reverse().toString('hex')) & ((1n << 255n) - 1n);
  const y2 = (y * y) % P;
  const u = (y2 - 1n + P) % P;
  const v = (D * y2 + 1n) % P;
  const x2 = (u * modPow(v, P - 2n, P)) % P;
  return x2 === 0n || modPow(x2, (P - 1n) / 2n, P) === 1n;
}

export function findProgramAddress(seeds, programId) {
  const program = key32(programId, 'programId');
  for (let bump = 255; bump >= 0; bump--) {
    const hash = createHash('sha256');
    for (const seed of seeds) hash.update(seed);
    hash.update(Buffer.from([bump])).update(program).update('ProgramDerivedAddress');
    const address = hash.digest();
    if (!isOnCurve(address)) return {address, bump};
  }
  throw new Error('no program address');
}

export function recordAddress(programId, mint, venue) {
  const tag = Buffer.from([0x65, 0x76, venue & 0xff, venue >> 8]);
  return findProgramAddress([tag, key32(mint, 'mint')], programId).address;
}

export function marketFeedAddress(programId, mint) {
  return findProgramAddress([Buffer.from('mfed'), key32(mint, 'mint')], programId).address;
}

/** The fields of a FEED record that decide whether a new observation is a valid successor. */
export function readRecord(data) {
  if (!Buffer.isBuffer(data) || data.length !== RECORD.size || !data.subarray(0, 8).equals(RECORD.magic)) return null;
  const key = off => Buffer.from(data.subarray(off, off + 32));
  return {
    mint: key(RECORD.mint), venue: Number(data.readBigUInt64LE(RECORD.venue)), dex: key(RECORD.dex), pool: key(RECORD.pool),
    price: data.readBigUInt64LE(RECORD.price), conf: data.readBigUInt64LE(RECORD.conf),
    obsSlot: data.readBigUInt64LE(RECORD.obsSlot), obsTime: data.readBigUInt64LE(RECORD.obsTime),
    signedSlot: data.readBigUInt64LE(RECORD.signedSlot), baseDecimals: data[RECORD.baseDecimals],
    quoteMint: key(RECORD.quoteMint), quoteDecimals: data[RECORD.quoteDecimals],
  };
}

/** The market feed as FEED's requireFeed accepts it: its size and the PriceUpdateV2 discriminator FEED writes. */
export function readMarketFeed(data) {
  if (!Buffer.isBuffer(data) || data.length !== MARKET_FEED.size || !data.subarray(0, 8).equals(MARKET_FEED.discriminator)) return null;
  return {
    price: data.readBigUInt64LE(MARKET_FEED.price), conf: data.readBigUInt64LE(MARKET_FEED.conf),
    publishTime: data.readBigUInt64LE(MARKET_FEED.publishTime), postedSlot: data.readBigUInt64LE(MARKET_FEED.postedSlot),
    recordA: Buffer.from(data.subarray(MARKET_FEED.recordA, MARKET_FEED.recordA + 32)),
    recordB: Buffer.from(data.subarray(MARKET_FEED.recordB, MARKET_FEED.recordB + 32)),
    obsTimeA: data.readBigUInt64LE(MARKET_FEED.obsTimeA), obsTimeB: data.readBigUInt64LE(MARKET_FEED.obsTimeB),
  };
}
