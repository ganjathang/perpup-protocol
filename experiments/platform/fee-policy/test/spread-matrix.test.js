// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import { acceptsSpreadPolicy, matcherRejection, spreadMatrix } from '../src/spread-matrix.js';

test('every one of the 126 confirmed combinations passes the upstream scalar checks', () => {
  const { combinations, matcherDefaults } = spreadMatrix();
  const expected = [];
  for (let base = 5; base <= 25; base++) {
    for (let reduce = 0; reduce <= 5; reduce++) {
      expected.push([base, reduce, base + reduce < 18 ? base + reduce : 18, 0]);
    }
  }
  assert.deepEqual(combinations.map((row) =>
    [row.baseSpreadBps, row.reduceSpreadBps, row.maxSkewBps, row.crossBetaBps]), expected);
  for (const row of combinations) {
    assert.equal(acceptsSpreadPolicy(row), true);
    assert.equal(matcherRejection({ ...matcherDefaults, ...row }), null);
    assert.equal(row.matcherAccepts, true);
    assert.equal(row.matcherRejection, null);
  }
});

test('fixed skew 18 fails exactly where base plus reduce is below 18', () => {
  const { combinations, fixedSkewFailures, matcherDefaults } = spreadMatrix();
  const rejected = combinations.filter((row) => row.baseSpreadBps + row.reduceSpreadBps < 18);
  assert.equal(fixedSkewFailures.length, 63);
  assert.deepEqual(fixedSkewFailures.map((row) => [row.baseSpreadBps, row.reduceSpreadBps]),
    rejected.map((row) => [row.baseSpreadBps, row.reduceSpreadBps]));
  for (const row of combinations) {
    assert.equal(matcherRejection({ ...matcherDefaults, ...row, maxSkewBps: 18 }),
      row.baseSpreadBps + row.reduceSpreadBps < 18 ? 'skewPlusCross' : null);
  }
  for (const row of fixedSkewFailures) {
    assert.equal(row.maxSkewBps, 18);
    assert.equal(row.matcherRejection, 'skewPlusCross');
  }
});

test('boundary cases have separately declared spread policy and matcher outcomes', () => {
  const { boundaryBase, boundaryCases } = spreadMatrix();
  assert.equal(new Set(boundaryCases.map(({ id }) => id)).size, 38);
  for (const example of boundaryCases) {
    const params = { ...boundaryBase, ...example.overrides };
    const rejection = matcherRejection(params);
    assert.equal(rejection, example.matcherRejection, example.id);
    assert.equal(rejection === null, example.matcherAccepts, example.id);
    assert.equal(acceptsSpreadPolicy(params), example.spreadPolicyAccepts, example.id);
    assert.equal(acceptsSpreadPolicy(params) && rejection === null, example.accepted, example.id);
  }
});

test('matcher wire-width checks handle full u64 values exactly', () => {
  const { boundaryBase } = spreadMatrix();
  const maxU64 = 18_446_744_073_709_551_615n;
  assert.equal(matcherRejection({ ...boundaryBase, baseSpreadBps: maxU64 }), 'baseSpreadBps');
  assert.equal(matcherRejection({ ...boundaryBase, baseSpreadBps: maxU64 + 1n }), 'baseSpreadBps.encoding');
  assert.equal(matcherRejection({ ...boundaryBase, reduceSpreadBps: maxU64 }), 'reduceSpreadBps');
  assert.equal(matcherRejection({ ...boundaryBase, maxSkewBps: maxU64 }), 'maxSkewBps');
});
