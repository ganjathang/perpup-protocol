// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { policyCommitment } from '../policy/commitment.mjs';
import { encodeKey } from '../register/generate.mjs';
import { bundleCommitment, draft, identities, renderLean } from './generate.mjs';
import { FAULTS, patch } from './testing/faults.mjs';
import { render } from './testing/generate.mjs';

const key = (fill) => encodeKey(Buffer.alloc(32, fill));
const fields = ['curveProgram', 'verifierProgram', 'feedProgram', 'quoteMint', 'vault', 'dex', 'coreProgram', 'adapterProgram', 'matcherProgram'];
const release = { ...Object.fromEntries(fields.map((name, i) => [name, key(i + 1)])), treasuryOwner: key(30) };

test('a release build refuses missing, unknown, zero, repeated and test identities', () => {
  assert.deepEqual(identities('release', release).VAULT, Buffer.alloc(32, 5));
  for (const field of fields) {
    assert.throws(() => identities('release', { ...release, [field]: undefined }), field);
    assert.throws(() => identities('release', { ...release, [field]: '1'.repeat(32) }), field);
    for (const known of Object.values(draft())) assert.throws(() => identities('release', { ...release, [field]: encodeKey(known) }), field);
  }
  for (const bad of [undefined, { ...release, extra: key(20) }, { ...release, vault: release.dex }, { ...release, treasuryOwner: undefined }, { ...release, treasuryOwner: release.vault }]) assert.throws(() => identities('release', bad));
  assert.throws(() => identities('draft', release));
  assert.throws(() => identities('other', release));
});

test('the commitment covers every identity and the policy in the order of section 11.1', () => {
  const keys = identities('release', release);
  const bytes = [Buffer.from('PUWRAP02'), ...[1, 2, 3, 4, 5, 6].map((i) => Buffer.alloc(32, i)), Buffer.from([3]), ...[7, 8, 9].map((i) => Buffer.alloc(32, i)), policyCommitment()];
  assert.deepEqual(bundleCommitment(keys), createHash('sha256').update(Buffer.concat(bytes)).digest());
  assert.notDeepEqual(bundleCommitment(keys, Buffer.alloc(32)), bundleCommitment(keys));
});

test('the words in the Lean source rebuild the keys', () => {
  const keys = identities('draft');
  const { VERIFIER_PROGRAM: _, ...compiled } = { ...keys, COMMITMENT: bundleCommitment(keys) };
  const words = [...renderLean(keys).matchAll(/abbrev (\w+)_(\d) : UInt64 := 0x([0-9a-f]+)/g)];
  assert.equal(words.length, 4 * Object.keys(compiled).length);
  for (const [, name, index, word] of words) assert.equal(compiled[name].readBigUInt64LE(8 * Number(index)), BigInt(`0x${word}`));
});

test('the identities in the harness are current', () => {
  assert.equal(readFileSync(new URL('../../harness/fixtures/graduation/graduation_ids.rs', import.meta.url), 'utf8'), render());
});

test('every faulty Wrapper differs from the production source', () => {
  const read = (module) => readFileSync(new URL(`PerpUpG0003/Wrapper/${module}.lean`, import.meta.url), 'utf8');
  for (const name of Object.keys(FAULTS)) {
    const changed = Object.entries(patch(name, read));
    assert.ok(changed.length >= 1, name);
    for (const [module, text] of changed) assert.notEqual(text, read(module), name);
  }
  assert.throws(() => patch('price', () => 'another source'));
});
