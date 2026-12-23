// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { decodeKey, encodeKey as encode, identities, noticeMinimum, renderLean, testKey } from './generate.mjs';
import { vector } from './testing/manifest-vector.mjs';

const key = (fill) => encode(Buffer.alloc(32, fill));
const DEVNET = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const MAINNET = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
const release = { genesisHash: DEVNET, noticeMinSeconds: 0, bootstrapKey: key(1), curveProgram: key(2), quoteMint: key(3) };

test('keys decode to exactly 32 bytes', () => {
  const leading = Buffer.concat([Buffer.alloc(2), Buffer.alloc(30, 9)]);
  assert.deepEqual(decodeKey(encode(leading)), leading);
  assert.deepEqual(decodeKey('1'.repeat(32)), Buffer.alloc(32));
  for (const bad of [undefined, '', 'abc', '0'.repeat(32), '1'.repeat(33), `1${key(1)}`, 'z'.repeat(44)]) assert.throws(() => decodeKey(bad));
});

test('a release build refuses missing, unknown, zero, repeated and test identities', () => {
  assert.deepEqual(identities('release', release).CURVE_PROGRAM, Buffer.alloc(32, 2));
  for (const bad of [undefined, { ...release, quoteMint: undefined }, { ...release, extra: key(4) }, { ...release, quoteMint: '1'.repeat(32) },
    { ...release, quoteMint: release.curveProgram }, { ...release, quoteMint: encode(testKey('quote')) }, { ...release, quoteMint: encode(testKey('curve')) }]) {
    assert.throws(() => identities('release', bad));
  }
  assert.throws(() => identities('draft', release));
  assert.throws(() => identities('other', release));
});

test('the words in the Lean source rebuild the keys', () => {
  const keys = identities('release', release);
  const words = [...renderLean(keys, 0).matchAll(/abbrev (\w+)_(\d) : UInt64 := 0x([0-9a-f]+)/g)];
  assert.equal(words.length, 4 * Object.keys(keys).length);
  for (const [, name, index, word] of words) assert.equal(keys[name].readBigUInt64LE(8 * Number(index)), BigInt(`0x${word}`));
});

test('a Mainnet build refuses a minimum notice of zero', () => {
  assert.equal(noticeMinimum('draft'), 0);
  assert.equal(noticeMinimum('release', release), 0);
  assert.equal(noticeMinimum('release', { ...release, genesisHash: MAINNET, noticeMinSeconds: 3_600 }), 3_600);
  assert.throws(() => noticeMinimum('release', { ...release, genesisHash: MAINNET }), /above zero/);
  for (const bad of [undefined, -1, 1.5, '60', 2_592_001]) assert.throws(() => noticeMinimum('release', { ...release, noticeMinSeconds: bad }));
  assert.throws(() => noticeMinimum('release', { ...release, genesisHash: undefined }));
  assert.match(renderLean(identities('release', release), 7), /abbrev NOTICE_MIN_SECONDS : UInt64 := 7\n/);
});

test('the manifest vector in the harness is current and consistent', () => {
  const stored = JSON.parse(readFileSync(new URL('../../harness/fixtures/register/manifest_vector.json', import.meta.url), 'utf8'));
  assert.deepEqual(stored, vector());
  const sha = (hex) => createHash('sha256').update(Buffer.from(hex, 'hex')).digest('hex');
  for (const p of stored.programs) {
    const [from, to] = p.executableRange;
    assert.ok(p.trailingPadding > 0 && p.programData.endsWith('00'.repeat(p.trailingPadding)));
    assert.equal(sha(p.programData.slice(2 * from, 2 * to)), p.executableDigest);
  }
  assert.equal(sha(stored.manifestInput), stored.manifest);
});
