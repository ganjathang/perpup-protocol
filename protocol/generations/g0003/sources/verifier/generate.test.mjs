// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { test } from 'node:test';
import { policyCommitment } from '../policy/commitment.mjs';
import { encodeKey, testSeed } from '../register/generate.mjs';
import { freezeSetting, identities, renderLean } from './generate.mjs';

const registerProgram = encodeKey(Buffer.alloc(32, 1));
const folder = new URL('PerpUpG0003/Verifier/', import.meta.url);
const sources = readdirSync(folder).filter((name) => name.endsWith('.lean')).map((name) => [name, readFileSync(new URL(name, folder), 'utf8')]);

test('a release build refuses missing, unknown, zero and test identities', () => {
  assert.deepEqual(identities('release', { registerProgram }, policyCommitment()).REGISTER_PROGRAM, Buffer.alloc(32, 1));
  for (const bad of [undefined, {}, { registerProgram, extra: registerProgram }, { registerProgram: '1'.repeat(32) },
    { registerProgram: 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA' }, { registerProgram: encodeKey(testSeed('register program')) }]) {
    assert.throws(() => identities('release', bad, policyCommitment()));
  }
  assert.throws(() => identities('draft', { registerProgram }));
  assert.throws(() => identities('other', { registerProgram }));
});

test('the words in the Lean source rebuild the keys', () => {
  const keys = identities('draft', undefined, policyCommitment());
  assert.deepEqual(keys.POLICY, policyCommitment());
  const words = [...renderLean(keys, 1).matchAll(/abbrev (\w+)_(\d) : UInt64 := 0x([0-9a-f]+)/g)];
  assert.equal(words.length, 4 * Object.keys(keys).length);
  for (const [, name, index, word] of words) assert.equal(keys[name].readBigUInt64LE(8 * Number(index)), BigInt(`0x${word}`));
});

test('a release names its freeze setting, 0 or 1; a draft expects that of USDC', () => {
  for (const allowFreeze of [0, 1]) {
    assert.equal(freezeSetting('release', { registerProgram, allowFreeze }), allowFreeze);
    assert.equal(freezeSetting('draft', { allowFreeze }), allowFreeze);
    assert.match(renderLean(identities('draft', undefined, policyCommitment()), allowFreeze), new RegExp(`^abbrev DEX_ALLOW_FREEZE : UInt8 := ${allowFreeze}$`, 'm'));
  }
  assert.equal(freezeSetting('draft'), 1);
  for (const allowFreeze of [undefined, null, 2, -1, true, false, '1', 0.5]) assert.throws(() => freezeSetting('release', { registerProgram, allowFreeze }));
});

test('the program writes no account and calls no program', () => {
  assert.ok(sources.length >= 10);
  for (const [name, text] of sources) assert.equal(text.match(/sysInvoke|systemTransfer|setLamports|tokenTransfer|createAccount/)?.[0], undefined, name);
});

test('every error code has one name and stands in the table of the README', () => {
  const layout = sources.find(([name]) => name === 'Layout.lean')[1];
  const codes = [...layout.matchAll(/abbrev err\w+ : UInt64 := (\d+)/g)].map(([, code]) => code);
  assert.equal(new Set(codes).size, codes.length);
  const readme = readFileSync(new URL('README.md', import.meta.url), 'utf8');
  for (const code of codes) assert.ok(readme.includes(`| ${code} |`), code);
  for (const code of codes) assert.ok((code >= 1300 && code < 1400) || (code >= 1500 && code < 1600), code);
});
