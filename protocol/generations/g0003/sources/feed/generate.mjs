// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Writes the identities compiled into the FEED (INTERFACE.md sections 2.1 and 8) and exports its
// account layout. Usage: node generate.mjs draft|draft-local|draft-successor|draft-threshold|release <out dir>
// [identities.json]. A draft uses fixed test identities derived from public labels; `draft-local` treats the source
// cluster as the local one, `draft-successor` follows the draft FEED, `draft-threshold` demands two
// of three publishers as a Mainnet release does. `release` takes { publishers, genesisHash, quoteMint, predecessorFeed, sourceIsLocal } with keys as base58 and
// null for a FEED without predecessor, and refuses every test identity and every placeholder. The
// cluster decides how many publishers there are and how many have to sign. On Mainnet the quote mint is
// that of the source.
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { decodeKey, testKey, testSeed } from '../register/generate.mjs';

export const MAINNET_GENESIS = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
export const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
export const VENUES = [1, 2, 3]; // Orca Whirlpools, Raydium CLMM, Meteora DLMM
const FIXED = {
  SOURCE_QUOTE_MINT: decodeKey('EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v'),
  WSOL_MINT: decodeKey('So11111111111111111111111111111111111111112'),
  INSTRUCTIONS_SYSVAR: decodeKey('Sysvar1nstructions1111111111111111111111111'),
  ED25519_PROGRAM: decodeKey('Ed25519SigVerify111111111111111111111111111'),
};
/** Publishers compiled in and how many of them have to sign one round. */
export const quorum = (genesisHash) => (genesisHash === MAINNET_GENESIS ? { count: 3, threshold: 2 } : { count: 1, threshold: 1 });
export const PUBLISHER_SLOTS = 3;
const PLACEHOLDER = /^PLACEHOLDER_/;
const TEST_PUBLISHERS = ['publisher', 'publisher 2', 'publisher 3'];
const FIELDS = ['publishers', 'genesisHash', 'quoteMint', 'predecessorFeed', 'sourceIsLocal'];
const ZERO = Buffer.alloc(32);

export const testPrograms = {
  FEED: testSeed('feed program'), LOCAL_FEED: testSeed('local source feed program'), SUCCESSOR_FEED: testSeed('successor feed program'),
  THRESHOLD_FEED: testSeed('threshold feed program'),
};

/** The publisher slots of a build; the ones without a key are zero and the program never matches them. */
function publisherKeys(keys) {
  return Object.fromEntries(Array.from({ length: PUBLISHER_SLOTS }, (_, i) => [`PUBLISHER_${i + 1}`, keys[i] ?? ZERO]));
}

export function identities(profile, input) {
  if (['draft', 'draft-local', 'draft-successor', 'draft-threshold'].includes(profile)) {
    if (input !== undefined) throw new Error('a draft takes no identities');
    const { count, threshold } = quorum(profile === 'draft-threshold' ? MAINNET_GENESIS : DEVNET_GENESIS);
    return {
      keys: {
        ...publisherKeys(TEST_PUBLISHERS.slice(0, count).map(testKey)), GENESIS_HASH: decodeKey(DEVNET_GENESIS), QUOTE_MINT: testKey('quote'),
        PREDECESSOR_FEED: profile === 'draft-successor' ? testPrograms.FEED : ZERO, ...FIXED,
      },
      sourceIsLocal: profile === 'draft-local', count, threshold,
    };
  }
  if (profile !== 'release') throw new Error('unknown profile');
  const given = Object.keys(input ?? {});
  const wrong = [...FIELDS.filter((f) => !given.includes(f)), ...given.filter((f) => !FIELDS.includes(f))];
  if (wrong.length) throw new Error(`missing or unknown: ${wrong.join(', ')}`);
  if (typeof input.sourceIsLocal !== 'boolean') throw new Error('sourceIsLocal must be true or false');
  if (input.sourceIsLocal !== (input.genesisHash === MAINNET_GENESIS)) throw new Error('the source cluster is Mainnet: sourceIsLocal and genesisHash disagree');
  if (input.genesisHash === MAINNET_GENESIS && !decodeKey(input.quoteMint).equals(FIXED.SOURCE_QUOTE_MINT)) throw new Error('on Mainnet the quote mint is SOURCE_QUOTE_MINT');
  const { count, threshold } = quorum(input.genesisHash);
  if (!Array.isArray(input.publishers) || input.publishers.length !== count) throw new Error(`this cluster needs ${count} publisher(s)`);
  if (input.publishers.some((key) => PLACEHOLDER.test(key))) throw new Error('a publisher is still a placeholder: no release build without the real keys');
  const publishers = input.publishers.map(decodeKey);
  const keys = {
    ...Object.fromEntries(publishers.map((key, i) => [`PUBLISHER_${i + 1}`, key])), GENESIS_HASH: decodeKey(input.genesisHash), QUOTE_MINT: decodeKey(input.quoteMint),
    PREDECESSOR_FEED: input.predecessorFeed === null ? ZERO : decodeKey(input.predecessorFeed),
  };
  const test = [...TEST_PUBLISHERS.map(testKey), testKey('quote'), ...Object.values(testPrograms)];
  for (const [name, key] of Object.entries(keys)) {
    if (key.equals(ZERO) && !(name === 'PREDECESSOR_FEED' && input.predecessorFeed === null)) throw new Error(`${name} is zero`);
    if (test.some((t) => t.equals(key))) throw new Error(`${name} is a test identity`);
  }
  const all = [...Object.values(keys), FIXED.WSOL_MINT].map((k) => k.toString('hex'));
  if (new Set(all).size !== all.length) throw new Error('identities must differ');
  return { keys: { ...keys, ...publisherKeys(publishers), ...FIXED }, sourceIsLocal: input.sourceIsLocal, count, threshold };
}

export function renderLean({ keys, sourceIsLocal, count, threshold }) {
  // The program treats every threshold but 2 as one signature.
  if (threshold !== 1 && threshold !== 2) throw new Error('the threshold is 1 or 2');
  const words = Object.entries(keys).flatMap(([name, key]) => [0, 8, 16, 24].map(
    (offset, i) => `abbrev ${name}_${i} : UInt64 := 0x${key.readBigUInt64LE(offset).toString(16)}`,
  ));
  return ['/-', '  SPDX-License-Identifier: Apache-2.0', '  SPDX-FileCopyrightText: 2026 The PerpUp Authors',
    '  Generated by generate.mjs.', '-/', 'namespace PerpUpG0003.Feed', '', ...words,
    `abbrev PUBLISHER_COUNT : UInt64 := ${count}`, `abbrev THRESHOLD : UInt64 := ${threshold}`,
    `abbrev SOURCE_IS_LOCAL : UInt64 := ${sourceIsLocal ? 1 : 0}`,
    `@[inline] def venueRegistered (venue : UInt16) : Bool := ${VENUES.map((id) => `venue == ${id}`).join(' || ')}`, '',
    'end PerpUpG0003.Feed', ''].join('\n');
}

/** Sizes, magics and offsets of Layout.lean by group: { Msg, Rec, Ref, Price, sizes, magics }. */
export function layout(source = readFileSync(new URL('PerpUpG0003/Feed/Layout.lean', import.meta.url), 'utf8')) {
  const groups = { sizes: {}, magics: {} };
  let group = null;
  for (const line of source.split('\n')) {
    const open = line.match(/^namespace (Msg|Rec|Ref|Price)$/);
    if (open) { groups[open[1]] = {}; group = open[1]; }
    if (/^end (Msg|Rec|Ref|Price)$/.test(line)) group = null;
    const value = line.match(/^\s*abbrev (\w+) : UInt\d+ := (0x[0-9a-f]+|\d+)/);
    if (!value) continue;
    if (group) groups[group][value[1]] = Number(value[2]);
    else if (value[1].endsWith('Size')) groups.sizes[value[1]] = Number(value[2]);
    else if (/Magic$|Discriminator$/.test(value[1])) groups.magics[value[1]] = value[2];
  }
  return groups;
}

export function renderRust() {
  const { keys } = identities('draft');
  const all = {
    PUBLISHER: keys.PUBLISHER_1, PUBLISHER_SEED: testSeed('publisher'), PUBLISHER_2_SEED: testSeed('publisher 2'), PUBLISHER_3_SEED: testSeed('publisher 3'),
    GENESIS_HASH: keys.GENESIS_HASH, QUOTE_MINT: keys.QUOTE_MINT,
    SOURCE_QUOTE_MINT: keys.SOURCE_QUOTE_MINT, WSOL_MINT: keys.WSOL_MINT, ...testPrograms,
  };
  return ['// SPDX-License-Identifier: Apache-2.0', '// SPDX-FileCopyrightText: 2026 The PerpUp Authors',
    '// Generated by sources/feed/generate.mjs. Test identities from public labels.',
    ...Object.entries(all).map(([name, key]) => `pub const ${name}: [u8; 32] = [${Array.from(key).join(', ')}];`),
    ''].join('\n');
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [profile, out, file] = process.argv.slice(2);
  if (!profile || !out) throw new Error('usage: generate.mjs draft|draft-local|draft-successor|draft-threshold|release <out dir> [identities.json]');
  const lean = renderLean(identities(profile, file === undefined ? undefined : JSON.parse(readFileSync(file, 'utf8'))));
  mkdirSync(out, { recursive: true });
  writeFileSync(join(out, 'Ids.lean'), lean);
  if (profile === 'draft') writeFileSync(join(out, 'feed_ids.rs'), renderRust());
}
