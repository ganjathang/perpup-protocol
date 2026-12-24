// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { test } from 'node:test';
import { policyCommitment } from '../../sources/policy/commitment.mjs';
import { draft } from '../../sources/wrapper/generate.mjs';
import { CONFIG, FIXTURE, moduleOrder, release, renderRust } from './second_release.mjs';

const config = () => JSON.parse(readFileSync(CONFIG, 'utf8'));

test('the committed identities of the x1 suite are those of the configuration', () => {
  assert.equal(readFileSync(FIXTURE, 'utf8'), renderRust());
});

test('the second release has its own programs, DEX, vault, FEED and policy', () => {
  const first = draft(), second = release().wrapper;
  for (const name of ['VERIFIER_PROGRAM', 'FEED_PROGRAM', 'DEX', 'VAULT', 'CORE_PROGRAM', 'ADAPTER_PROGRAM', 'MATCHER_PROGRAM']) {
    assert.notDeepEqual(second[name], first[name], name);
  }
  for (const name of ['CURVE_PROGRAM', 'QUOTE_MINT']) assert.deepEqual(second[name], first[name], name);
  assert.notDeepEqual(release().policy, policyCommitment());
});

test('a value the policy does not have is refused', () => {
  assert.throws(() => release({ ...config(), policy: { NO_SUCH_VALUE: 1 } }), /no single constant/);
});

test('each module follows the ones it imports', () => {
  const stage = fileURLToPath(new URL('../../sources/verifier/', import.meta.url));
  const order = moduleOrder(stage, 'PerpUpG0003.Verifier.Program');
  assert.equal(order.at(-1), 'PerpUpG0003.Verifier.Program');
  assert.ok(order.indexOf('PerpUpG0003.Verifier.Layout') < order.indexOf('PerpUpG0003.Verifier.Support'));
});
