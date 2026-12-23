// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { test } from 'node:test';
import { encodeKey, testKey, testSeed } from '../register/generate.mjs';
import { draft, identities, renderLean } from './generate.mjs';
import { render } from './testing/generate.mjs';

const key = (fill) => encodeKey(Buffer.alloc(32, fill));
const release = { genesisHash: key(9), registerProgram: key(1), quoteMint: key(2), sourceQuoteMint: key(3), treasuryOwner: key(4) };

test('a release build refuses missing, unknown, zero, repeated and test identities', () => {
  assert.deepEqual(identities('release', release).TREASURY_OWNER, Buffer.alloc(32, 4));
  for (const bad of [undefined, { ...release, quoteMint: undefined }, { ...release, extra: key(5) }, { ...release, genesisHash: undefined }, { ...release, treasuryOwner: '1'.repeat(32) },
    { ...release, treasuryOwner: release.quoteMint }, { ...release, registerProgram: release.sourceQuoteMint },
    { ...release, treasuryOwner: encodeKey(testKey('treasury')) }, { ...release, registerProgram: encodeKey(testSeed('register program')) }]) {
    assert.throws(() => identities('release', bad));
  }
  assert.throws(() => identities('draft', release));
  assert.throws(() => identities('other', release));
});

test('a Mainnet release uses the quote mint of the source', () => {
  const usdc = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v';
  const mainnet = { ...release, genesisHash: '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', quoteMint: usdc, sourceQuoteMint: usdc };
  const keys = identities('release', mainnet);
  assert.deepEqual(keys.SOURCE_QUOTE_MINT, keys.QUOTE_MINT);
  for (const wrong of [{ quoteMint: key(2) }, { sourceQuoteMint: key(3) }, { quoteMint: key(2), sourceQuoteMint: key(2) }]) {
    assert.throws(() => identities('release', { ...mainnet, ...wrong }), /on Mainnet/);
  }
});

test('the words in the Lean source rebuild the keys', () => {
  const keys = identities('draft');
  const words = [...renderLean(keys).matchAll(/abbrev (\w+)_(\d) : UInt64 := 0x([0-9a-f]+)/g)];
  assert.equal(words.length, 4 * Object.keys(keys).length);
  for (const [, name, index, word] of words) assert.equal(keys[name].readBigUInt64LE(8 * Number(index)), BigInt(`0x${word}`));
});

test('the identities in the harness are current and match the draft build', () => {
  const stored = readFileSync(new URL('../../harness/fixtures/curve/curve_ids.rs', import.meta.url), 'utf8');
  assert.equal(stored, render());
  for (const [name, value] of Object.entries({ REGISTER: draft().REGISTER_PROGRAM, QUOTE_MINT: draft().QUOTE_MINT })) {
    assert.ok(stored.includes(`pub const ${name}: [u8; 32] = [${Array.from(value).join(', ')}];`));
  }
});

test('the program knows no market economics and no format of another program', () => {
  const folder = new URL('PerpUpG0003/Curve/', import.meta.url);
  const files = readdirSync(folder).filter((name) => name.endsWith('.lean'));
  assert.ok(files.length >= 10);
  const forbidden = /confidence|depth|venue|leverage|margin|exponent|oracle|pyth|observation|portfolio|matcher|adapter|funding rate|rent sysvar|SysvarRent|\bunit\b/i;
  for (const name of files) {
    const text = readFileSync(new URL(name, folder), 'utf8').replaceAll('SolanaM Unit', '');
    assert.equal(text.match(forbidden)?.[0], undefined, name);
  }
});
