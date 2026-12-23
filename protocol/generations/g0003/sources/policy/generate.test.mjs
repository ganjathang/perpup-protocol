// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import * as curve from '../curve/generate.mjs';
import { encodeKey } from '../register/generate.mjs';
import { SOURCE, policyCommitment, values } from './commitment.mjs';
import { policy, readCurveIds, withTreasury } from './generate.mjs';

const owner = Buffer.from(Array.from({ length: 32 }, (_, i) => i + 1));
const curveWith = (key) => curve.renderLean({ ...curve.draft(), TREASURY_OWNER: key });

test('the source in the repository is the policy of a draft, with the treasury owner of the draft Curve', () => {
  const source = readFileSync(SOURCE, 'utf8');
  assert.equal(policy('draft').source, source);
  assert.deepEqual(policy('draft').commitment, policyCommitment());
  assert.equal(withTreasury(curve.draft().TREASURY_OWNER), source);
});

test('a release changes the four words of the treasury owner and nothing else', () => {
  const { source, commitment } = policy('release', encodeKey(owner), curveWith(owner));
  const [before, after] = [values(), values(source)];
  const first = before.findIndex(([name]) => name === 'LP_TREASURY_OWNER_0');
  const words = after.slice(first, first + 4);
  assert.deepEqual(after.toSpliced(first, 4), before.toSpliced(first, 4));
  assert.deepEqual(words.map(([name]) => name), [0, 1, 2, 3].map((i) => `LP_TREASURY_OWNER_${i}`));
  // Word k is bytes 8k to 8k + 7, little-endian.
  words.forEach(([, word], k) => assert.equal(word, owner.subarray(8 * k, 8 * k + 8).reduceRight((n, b) => n * 256n + BigInt(b), 0n)));
  assert.deepEqual(commitment, policyCommitment(after));
  assert.notDeepEqual(commitment, policyCommitment());
});

test('the commitment of a release with the owner 01 02 .. 20 matches a separate calculation', () => {
  // Calculated outside this code from the 60 constants, the qualification divisor included. A change of any value needs a new vector.
  const { source, commitment } = policy('release', encodeKey(owner), curveWith(owner));
  assert.equal(values(source).length, 60);
  assert.equal(commitment.toString('hex'), '9db7c9abaf25e19d2042f955516fda644162ea1d01eaf8af02ce5c769fba1b95');
});

test('a release is refused when the Curve is compiled with another treasury owner', () => {
  for (const at of [0, 8, 16, 31]) {
    const other = Buffer.from(owner);
    other[at] ^= 1;
    assert.throws(() => policy('release', encodeKey(owner), curveWith(other)), /another treasury owner/);
  }
  assert.throws(() => policy('release', encodeKey(owner)), /needs the Curve/);
  assert.throws(() => policy('release', encodeKey(owner), 'abbrev X : UInt64 := 0x1'), /names no treasury owner/);
});

test('missing, zero and test keys are refused, and a draft takes none', () => {
  for (const key of [Buffer.alloc(32), ...Object.values(curve.draft())]) assert.throws(() => policy('release', encodeKey(key), curveWith(key)), /zero or a test identity/);
  assert.throws(() => policy('release', undefined, curveWith(owner)));
  assert.throws(() => policy('draft', encodeKey(owner)));
  assert.throws(() => policy('draft', undefined, curveWith(owner)));
  assert.throws(() => policy('other'));
});

test('the identities of a Curve are taken from a release build only', () => {
  const folder = mkdtempSync(join(tmpdir(), 'curve-'));
  mkdirSync(join(folder, 'stage/PerpUpG0003/Curve'), { recursive: true });
  writeFileSync(join(folder, 'stage/PerpUpG0003/Curve/Ids.lean'), curveWith(owner));
  writeFileSync(join(folder, 'profile'), 'draft\n');
  assert.throws(() => readCurveIds(folder), /no release build/);
  writeFileSync(join(folder, 'profile'), 'release\n');
  assert.equal(readCurveIds(folder), curveWith(owner));
});

test('the LP block and the qualification divisor stand in the order of section 12.4, after the constants of the graduation', () => {
  const names = values().map(([name]) => name);
  const block = values().slice(names.indexOf('MATCHER_COOLDOWN_SLOTS') + 1);
  assert.deepEqual(block.slice(0, 8), [['LP_FORMULAS', 1n], ['LP_RESERVE_MULT', 5n], ['LP_FEE_SHARE_BPS', 8000n],
    ['LP_CANCEL_MIN_SLOTS', 286n], ['LP_RETURN_SLOTS', 3429n], ['ARMED_SECONDS', 1200n], ['LP_DEPOSIT_PENDING_BPS', 500n], ['LP_REFRESH_MIN_BPS', 1000n]]);
  assert.deepEqual(block.slice(8, 12).map(([name]) => name), [0, 1, 2, 3].map((i) => `LP_TREASURY_OWNER_${i}`));
  assert.deepEqual(block.slice(12), [['LP_OUTAGE_SLOTS', 3429n], ['LP_EXPIRY_SLOTS', 411429n], ['LP_SETTLE_MAX_AGE_SLOTS', 286n], ['QUALIFICATION_FILL_DIVISOR', 10n]]);
});
