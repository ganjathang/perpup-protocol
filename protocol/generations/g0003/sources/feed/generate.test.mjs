// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { test } from 'node:test';
import { DEVNET_GENESIS, identities, layout, MAINNET_GENESIS, renderLean, renderRust } from './generate.mjs';

const ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const encode = (bytes) => {
  let n = BigInt(`0x${Buffer.from(bytes).toString('hex')}`);
  let text = '';
  for (; n > 0n; n /= 58n) text = ALPHABET[Number(n % 58n)] + text;
  return '1'.repeat(Buffer.from(bytes).findIndex((b) => b !== 0)) + text;
};
const key = (fill) => encode(Buffer.alloc(32, fill));
const release = { publishers: [key(1)], genesisHash: DEVNET_GENESIS, quoteMint: key(2), predecessorFeed: null, sourceIsLocal: false };

test('a release build refuses missing, unknown, zero, repeated and test identities', () => {
  assert.deepEqual(identities('release', release).keys.PREDECESSOR_FEED, Buffer.alloc(32));
  assert.deepEqual(identities('release', { ...release, predecessorFeed: key(3) }).keys.PREDECESSOR_FEED, Buffer.alloc(32, 3));
  const draft = identities('draft').keys;
  const { quoteMint, ...missing } = release;
  for (const bad of [undefined, missing, { ...release, extra: key(4) }, { ...release, quoteMint: '1'.repeat(32) }, { ...release, quoteMint: key(1) },
    { ...release, predecessorFeed: '1'.repeat(32) }, { ...release, predecessorFeed: undefined }, { ...release, publishers: [encode(draft.PUBLISHER_1)] }, { ...release, publishers: [] }, { ...release, publishers: [key(1), key(3), key(4)] }, { ...release, publishers: key(1) },
    { ...release, quoteMint: encode(draft.QUOTE_MINT) }, { ...release, predecessorFeed: encode(identities('draft-successor').keys.PREDECESSOR_FEED) }]) {
    assert.throws(() => identities('release', bad));
  }
  assert.throws(() => identities('draft', release));
  assert.throws(() => identities('other', release));
});

const mainnet = { ...release, publishers: [key(1), key(3), key(4)], genesisHash: MAINNET_GENESIS, sourceIsLocal: true, quoteMint: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v' };

test('a Mainnet release uses the quote mint of the source', () => {
  assert.deepEqual(identities('release', mainnet).keys.QUOTE_MINT, identities('release', mainnet).keys.SOURCE_QUOTE_MINT);
  assert.throws(() => identities('release', { ...mainnet, quoteMint: release.quoteMint }), /SOURCE_QUOTE_MINT/);
});

test('Mainnet demands two of three publishers, every other cluster its only one', () => {
  const quorumOf = ({ count, threshold }) => [count, threshold];
  assert.deepEqual([identities('release', mainnet), identities('draft-threshold')].map(quorumOf), [[3, 2], [3, 2]]);
  assert.deepEqual([identities('release', release), identities('draft'), identities('draft-local'), identities('draft-successor')].map(quorumOf), Array(4).fill([1, 1]));
  assert.deepEqual([2, 3].map((i) => identities('release', release).keys[`PUBLISHER_${i}`]), [Buffer.alloc(32), Buffer.alloc(32)]);
  assert.match(renderLean(identities('release', mainnet)), /PUBLISHER_COUNT : UInt64 := 3\nabbrev THRESHOLD : UInt64 := 2\n/);
  for (const publishers of [[key(1)], [key(1), key(3)], [key(1), key(3), key(3)], [key(1), key(3), '1'.repeat(32)], [key(1), key(3), encode(identities('draft-threshold').keys.PUBLISHER_3)]]) {
    assert.throws(() => identities('release', { ...mainnet, publishers }));
  }
});

test('the Mainnet identities hold placeholders and refuse to build', () => {
  const file = JSON.parse(readFileSync(new URL('identities.mainnet.json', import.meta.url), 'utf8'));
  assert.throws(() => identities('release', file), /placeholder/);
  assert.throws(() => identities('release', { ...file, publishers: [key(1), key(3), file.publishers[2]] }), /placeholder/);
  assert.equal(identities('release', { ...file, publishers: mainnet.publishers }).threshold, 2);
});

test('sourceIsLocal follows the cluster', () => {
  assert.equal(identities('release', mainnet).sourceIsLocal, true);
  for (const bad of [{ ...release, sourceIsLocal: true }, { ...mainnet, sourceIsLocal: false }, { ...release, sourceIsLocal: 0 }]) assert.throws(() => identities('release', bad));
  assert.match(renderLean(identities('draft')), /SOURCE_IS_LOCAL : UInt64 := 0\n/);
  assert.match(renderLean(identities('draft-local')), /SOURCE_IS_LOCAL : UInt64 := 1\n/);
});

test('a build refuses a threshold other than one or two', () => {
  const built = identities('draft');
  for (const threshold of [0, 3, undefined]) assert.throws(() => renderLean({ ...built, threshold }), /1 or 2/);
});

test('the words in the Lean source rebuild the keys', () => {
  const built = identities('release', mainnet);
  const { keys } = built;
  const words = [...renderLean(built).matchAll(/abbrev (\w+)_(\d) : UInt64 := 0x([0-9a-f]+)/g)];
  assert.equal(words.length, 4 * Object.keys(keys).length);
  for (const [, name, index, word] of words) assert.equal(keys[name].readBigUInt64LE(8 * Number(index)), BigInt(`0x${word}`));
});

// Offsets copied from the tables in INTERFACE.md, sections 5.3 and 8.2.
const SPECIFIED = {
  Msg: { genesis: 16, program: 48, mint: 80, pool: 112, peerPool: 144, venue: 176, peerVenue: 178, baseDecimals: 180, quoteDecimals: 181, unit: 182,
    flags: 183, price: 184, conf: 192, depth: 200, obsSlot: 208, obsTime: 216, signedSlot: 224, pairDigest: 232 },
  Rec: { mint: 8, pool: 40, peerPool: 72, venue: 104, peerVenue: 106, baseDecimals: 108, quoteDecimals: 109, unit: 110, bump: 111, price: 112, conf: 120,
    depth: 128, obsSlot: 136, obsTime: 144, signedSlot: 152, signerMask: 160, flags: 161, pairDigest: 168 },
  Ref: { bump: 8, hasHistory: 9, refUnit: 10, selValid: 11, selUnit: 12, armed: 13, candUnit: 14, flags: 15, mint: 16, refPrice: 48, refConf: 56, refTime: 64,
    refPostedSlot: 72, refObsSlot: 80, refSignedSlot: 88, depthA: 96, depthB: 104, refDigest: 112, armedAt: 136, candPrice: 144, candTime: 152, candDigest: 160,
    venueA: 184, venueB: 186, candSignedSlot: 188, armedRefTime: 196, candPostedSlot: 204, reserved: 212 },
  Price: { authority: 8, verification: 40, feedId: 41, price: 73, conf: 81, exponent: 89, publishTime: 93, previousPublishTime: 101, emaPrice: 109, emaConf: 117,
    postedSlot: 125, mintRef: 136, reservedA: 168, obsSlot: 200, signedSlot: 208, depthA: 216, depthB: 224, unit: 232, bump: 233, venueA: 234, venueB: 236,
    flags: 238, reservedB: 239, digest: 264, layoutVersion: 288, reservedC: 290 },
};

test('the layout equals the specified one', () => {
  const { sizes, magics, ...offsets } = layout();
  assert.deepEqual(offsets, SPECIFIED);
  assert.deepEqual(sizes, { recordSize: 192, mintRefSize: 224, priceSize: 304 });
  const text = (value) => Buffer.from(BigInt(value).toString(16), 'hex').reverse().toString();
  assert.deepEqual([text(magics.recordMagic), text(magics.mintRefMagic)], ['PUEVID06', 'PUMREF02']);
});

test('the identities of the harness are current', () => {
  assert.equal(readFileSync(new URL('../../harness/fixtures/feed/feed_ids.rs', import.meta.url), 'utf8'), renderRust());
});

test('no program source reads the rent sysvar or imports Batteries', () => {
  const dir = new URL('PerpUpG0003/Feed/', import.meta.url);
  for (const file of readdirSync(dir)) assert.doesNotMatch(readFileSync(new URL(file, dir), 'utf8'), /sysGetRent|rentExempt|SysvarRent|import (Batteries|Mathlib|Percolator)|open private/);
});
