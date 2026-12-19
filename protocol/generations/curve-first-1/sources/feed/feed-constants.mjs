// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// FEED's compile-time constants, rendered by the one identity source sources/launch/gen-terms.mjs into
//   <out>/PerpUpCurveFirst/FeedConfig.lean   imported by Feed.lean
//   <out>/perpup_feed_terms.rs               included by the LiteSVM tests
// FEED has no runtime configuration and no admin instruction: the publisher key, the quote token, the Devnet
// genesis hash, the venue registry and the evidence terms below are the whole of its authority, fixed in the ELF.
//
// Identity profiles (the same two as the Launch and the fee splitter):
//   draft    the publisher is the labelled fixture key derived from identities.json testLabelPrefix + "publisher";
//            its secret is a public test value, so a draft build must never be deployed
//   release  the publisher from generation.json terms.feed.publishers; refused by value when it is a listed
//            placeholder key or the draft fixture key, and when its status annotation marks a placeholder
// Usage: node feed-constants.mjs --profile draft|release <out-dir>   (configuration files: ../launch/config-paths.mjs;
//        CURVE_FIRST_GENERATION_JSON is used by the release-refusal checks)   |   node feed-constants.mjs --fixture-publisher
import {createHash, createPrivateKey, createPublicKey} from 'node:crypto';
import {mkdirSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {PLACEHOLDER_KEYS, isPlaceholder} from '../../../validate.mjs';
import {configPaths} from '../launch/config-paths.mjs';

const ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';

export function decodeBase58(text) {
  if (typeof text !== 'string' || text.length === 0) throw new Error('not a base58 string');
  let value = 0n;
  for (const char of text) {
    const digit = ALPHABET.indexOf(char);
    if (digit < 0) throw new Error(`invalid base58 character ${JSON.stringify(char)} in ${text}`);
    value = value * 58n + BigInt(digit);
  }
  const bytes = [];
  while (value > 0n) { bytes.unshift(Number(value & 0xffn)); value >>= 8n; }
  for (const char of text) { if (char !== '1') break; bytes.unshift(0); }
  return Buffer.from(bytes);
}

export function encodeBase58(bytes) {
  let value = BigInt(`0x${Buffer.from(bytes).toString('hex') || '0'}`);
  let text = '';
  while (value > 0n) { text = ALPHABET[Number(value % 58n)] + text; value /= 58n; }
  for (const b of bytes) { if (b !== 0) break; text = `1${text}`; }
  return text;
}

function key32(text, path) {
  const bytes = decodeBase58(text);
  if (bytes.length !== 32) throw new Error(`${path} decodes to ${bytes.length} bytes, not 32`);
  if (bytes.every(b => b === 0)) throw new Error(`${path} is the zero key`);
  return bytes;
}

const u64 = (v, path) => {
  if (!Number.isSafeInteger(v) || v < 0) throw new Error(`${path} must be a non-negative integer`);
  return BigInt(v);
};

// Ed25519 public key of a 32-byte seed (RFC 8032), through node's PKCS#8 encoding.
const PKCS8_ED25519_PREFIX = Buffer.from('302e020100300506032b657004220420', 'hex');
export function ed25519Public(seed) {
  const privateKey = createPrivateKey({key: Buffer.concat([PKCS8_ED25519_PREFIX, seed]), format: 'der', type: 'pkcs8'});
  return createPublicKey(privateKey).export({format: 'der', type: 'spki'}).subarray(-32);
}

export function fixturePublisherSeed() {
  const identities = JSON.parse(readFileSync(configPaths().identities, 'utf8'));
  return createHash('sha256').update(identities.testLabelPrefix + 'publisher').digest();
}

/** The draft publisher's public key in base58. Its secret is public: never a release publisher. */
export const fixturePublisher = () => encodeBase58(ed25519Public(fixturePublisherSeed()));

export function feedConstants(generation, profile) {
  if (profile !== 'draft' && profile !== 'release') throw new Error(`unknown identity profile ${profile}`);
  const f = generation?.terms?.feed;
  const l = generation?.terms?.launch;
  const ev = l?.evidence;
  if (f === null || typeof f !== 'object') throw new Error('$.terms.feed is missing');
  if (ev === null || typeof ev !== 'object') throw new Error('$.terms.launch.evidence is missing');
  if (!Array.isArray(f.publishers) || f.publishers.length !== 1) {
    throw new Error('$.terms.feed.publishers must hold exactly one key: this FEED build verifies one publisher');
  }
  let publisher;
  if (profile === 'draft') {
    publisher = ed25519Public(fixturePublisherSeed());
  } else {
    const text = f.publishers[0];
    if (text === fixturePublisher()) {
      throw new Error('$.terms.feed.publishers[0] is the draft fixture publisher, whose secret is public; a release FEED needs the real publisher key');
    }
    if (PLACEHOLDER_KEYS.has(text) || isPlaceholder(f.publishersStatus)) {
      throw new Error('$.terms.feed.publishers[0] is a placeholder; a release FEED needs the real publisher key');
    }
    publisher = key32(text, '$.terms.feed.publishers[0]');
  }
  const quoteDecimals = u64(f.quoteDecimals, '$.terms.feed.quoteDecimals');
  if (quoteDecimals > 255n) throw new Error('$.terms.feed.quoteDecimals must fit a byte');
  const maxConfBps = u64(ev.maxConfBps, '$.terms.launch.evidence.maxConfBps');
  for (const who of ['adapter', 'matcher']) {
    const upstream = l?.[who]?.maxConfBps;
    if (!Number.isSafeInteger(upstream) || maxConfBps > BigInt(upstream)) {
      throw new Error(`$.terms.launch.evidence.maxConfBps must not exceed $.terms.launch.${who}.maxConfBps`);
    }
  }
  if (maxConfBps === 0n) throw new Error('$.terms.launch.evidence.maxConfBps must be positive');
  if (!Array.isArray(f.venues) || f.venues.length < 2) throw new Error('$.terms.feed.venues must list at least two venues');
  const ids = new Set();
  const dexes = new Set();
  const venues = f.venues.map((v, i) => {
    const path = `$.terms.feed.venues[${i}]`;
    const id = u64(v?.id, `${path}.id`);
    if (id < 1n || id > 0xffffn) throw new Error(`${path}.id must be 1 to 65535`);
    if (ids.has(id)) throw new Error(`${path}.id ${id} is listed twice`);
    const dex = key32(v?.dexProgram, `${path}.dexProgram`);
    if (dexes.has(dex.toString('hex'))) throw new Error(`${path}.dexProgram is listed twice: venues must be distinct DEX programs`);
    ids.add(id);
    dexes.add(dex.toString('hex'));
    return {id, dex, name: String(v.name ?? '')};
  });
  return {
    publisher,
    quoteMint: key32(f.quoteMint, '$.terms.feed.quoteMint'),
    quoteDecimals,
    genesis: key32(f.genesisHash, '$.terms.feed.genesisHash'),
    maxAgeSlots: u64(ev.maxAgeSlots, '$.terms.launch.evidence.maxAgeSlots'),
    maxObservationAgeSeconds: u64(ev.maxObservationAgeSeconds, '$.terms.launch.evidence.maxObservationAgeSeconds'),
    maxClockSkewSeconds: u64(ev.maxClockSkewSeconds, '$.terms.launch.evidence.maxClockSkewSeconds'),
    priceAgreementBps: u64(ev.priceAgreementBps, '$.terms.launch.evidence.priceAgreementBps'),
    maxConfBps,
    venues,
  };
}

const hex = n => `0x${n.toString(16).padStart(16, '0')}`;
const words = bytes => [0, 8, 16, 24].map(o => hex(bytes.readBigUInt64LE(o)));

export function renderFeed(generation, profile) {
  const c = feedConstants(generation, profile);
  const lean = [
    `-- Generated by sources/launch/gen-terms.mjs through sources/feed/feed-constants.mjs (profile ${profile}). Do not edit.`,
    'import LeanSVM',
    'open LeanSVM',
    'namespace PerpUpCurveFirst.Feed',
    ...words(c.publisher).map((w, i) => `abbrev PUBLISHER_W${i} : UInt64 := ${w}`),
    ...words(c.quoteMint).map((w, i) => `abbrev QUOTE_MINT_W${i} : UInt64 := ${w}`),
    ...words(c.genesis).map((w, i) => `abbrev GENESIS_W${i} : UInt64 := ${w}`),
    `abbrev QUOTE_DECIMALS : UInt8 := ${c.quoteDecimals}`,
    `abbrev MAX_AGE_SLOTS : UInt64 := ${c.maxAgeSlots}`,
    `abbrev MAX_OBSERVATION_AGE_SECONDS : UInt64 := ${c.maxObservationAgeSeconds}`,
    `abbrev MAX_CLOCK_SKEW_SECONDS : UInt64 := ${c.maxClockSkewSeconds}`,
    `abbrev PRICE_AGREEMENT_BPS : UInt64 := ${c.priceAgreementBps}`,
    `abbrev MAX_CONF_BPS : UInt64 := ${c.maxConfBps}`,
    '/-- The venue registry (generation.json terms.feed.venues): `venue` is registered and `dex` holds its DEX',
    '    program. Straight-line: every word is loaded once and compared against every entry. -/',
    '@[noinline] def venueDexIs (venue : UInt64) (dex : Ptr) : SolanaM Bool := do',
    '  let a ← loadU64 dex 0',
    '  let b ← loadU64 dex 8',
    '  let c ← loadU64 dex 16',
    '  let d ← loadU64 dex 24',
    '  return ' + c.venues.map(v => {
      const [w0, w1, w2, w3] = words(v.dex);
      return `(venue == ${v.id} && a == ${w0} && b == ${w1} && c == ${w2} && d == ${w3})`;
    }).join(' ||\n    '),
    'end PerpUpCurveFirst.Feed',
    '',
  ];
  const bytes = b => `[${[...b].join(', ')}]`;
  const rust = [
    `// Generated by sources/launch/gen-terms.mjs through sources/feed/feed-constants.mjs (profile ${profile}). Do not edit.`,
    `#[allow(dead_code)] pub(crate) const FEED_PUBLISHER: [u8; 32] = ${bytes(c.publisher)};`,
    `#[allow(dead_code)] pub(crate) const FEED_QUOTE_MINT: [u8; 32] = ${bytes(c.quoteMint)};`,
    `#[allow(dead_code)] pub(crate) const FEED_GENESIS: [u8; 32] = ${bytes(c.genesis)};`,
    `#[allow(dead_code)] pub(crate) const FEED_QUOTE_DECIMALS: u8 = ${c.quoteDecimals};`,
    `#[allow(dead_code)] pub(crate) const FEED_MAX_AGE_SLOTS: u64 = ${c.maxAgeSlots};`,
    `#[allow(dead_code)] pub(crate) const FEED_MAX_OBSERVATION_AGE_SECONDS: u64 = ${c.maxObservationAgeSeconds};`,
    `#[allow(dead_code)] pub(crate) const FEED_MAX_CLOCK_SKEW_SECONDS: u64 = ${c.maxClockSkewSeconds};`,
    `#[allow(dead_code)] pub(crate) const FEED_PRICE_AGREEMENT_BPS: u64 = ${c.priceAgreementBps};`,
    `#[allow(dead_code)] pub(crate) const FEED_MAX_CONF_BPS: u64 = ${c.maxConfBps};`,
    `#[allow(dead_code)] pub(crate) const FEED_VENUES: [(u16, [u8; 32]); ${c.venues.length}] = [${c.venues.map(v => `(${v.id}, ${bytes(v.dex)})`).join(', ')}];`,
    '',
  ];
  return {lean: lean.join('\n'), rust: rust.join('\n'), publisher: encodeBase58(c.publisher)};
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const args = process.argv.slice(2);
  try {
    if (args[0] === '--fixture-publisher') {
      process.stdout.write(fixturePublisher());
    } else {
      const at = args.indexOf('--profile');
      const profile = at === -1 ? undefined : args[at + 1];
      const out = args.filter((_, i) => i !== at && i !== at + 1)[0];
      if (!profile || !out) throw new Error('usage: --profile draft|release <out-dir>');
      const manifest = configPaths().generation;
      const {lean, rust} = renderFeed(JSON.parse(readFileSync(manifest, 'utf8')), profile);
      mkdirSync(join(out, 'PerpUpCurveFirst'), {recursive: true});
      writeFileSync(join(out, 'PerpUpCurveFirst/FeedConfig.lean'), lean);
      writeFileSync(join(out, 'perpup_feed_terms.rs'), rust);
    }
  } catch (error) {
    console.error(`FEED constants: ${error.message}`);
    process.exit(1);
  }
}
