// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import { buildFixtures, fixtureJson } from '../src/fixtures.js';

test('all 126 indicative costs include both opening fees and exclude dynamic parts', () => {
  const fixtures = buildFixtures();
  const matrix = fixtures['spread-matrix.json'];
  const { rows, scope } = fixtures['trader-cost.json'];
  assert.match(scope, /before dynamic parts/);
  assert.equal(rows.length, 126);
  assert.deepEqual(rows.map(({ baseSpreadBps, reduceSpreadBps, crossBetaBps, maxSkewBps }) =>
    [baseSpreadBps, reduceSpreadBps, crossBetaBps, maxSkewBps]), matrix.combinations.map(
    ({ baseSpreadBps, reduceSpreadBps, crossBetaBps, maxSkewBps }) =>
      [baseSpreadBps, reduceSpreadBps, crossBetaBps, maxSkewBps]));
  for (const row of rows) {
    assert.equal(row.matcherAddedTradeFeeBps, 10);
    assert.equal(row.traderOpeningFeeBps, 10);
    assert.equal(row.totalBeforeDynamicPartsBps, row.baseSpreadBps + 20);
  }
  assert.equal(rows[0].totalBeforeDynamicPartsBps, 25);
  assert.equal(rows.find((row) => row.baseSpreadBps === 15 && row.reduceSpreadBps === 3)
    .totalBeforeDynamicPartsBps, 35);
  assert.equal(rows.at(-1).totalBeforeDynamicPartsBps, 45);
});

test('100 rotations account for distinct versions, their data and their rent', () => {
  const rotation = buildFixtures()['rotation-accounting.json'];
  const { initialContext, rotations, totals, rentAssumption } = rotation;
  assert.equal(rentAssumption.verifiedOnChain, false);
  assert.equal(rentAssumption.retainsRetiredContexts, true);
  assert.equal(rentAssumption.storageOverheadBytes, 128);
  assert.equal(rentAssumption.lamportsPerByteYear, 3480n);
  assert.equal(rentAssumption.exemptionYears, 2);
  assert.deepEqual(initialContext, { version: 0, contextDataBytes: 1856, rentFundedLamports: 13_808_640n });
  assert.equal(rotations.length, 100);
  let rent = 0n;
  let bytes = 0;
  for (const [index, row] of rotations.entries()) {
    assert.equal(row.priorContextVersion, index);
    assert.equal(row.newContextVersion, index + 1);
    assert.equal(row.contextDataBytes, 1856);
    assert.equal(row.rentFundedLamports, 13_808_640n);
    assert.equal(row.modeledRentReclaimedLamports, 0n);
    rent += row.rentFundedLamports;
    bytes += row.contextDataBytes;
    assert.equal(row.cumulativeRotationRentLamports, rent);
    assert.equal(row.totalFundedContextRentLamports, rent + initialContext.rentFundedLamports);
  }
  assert.deepEqual(totals, {
    rotationContexts: 100,
    rotationDataBytes: bytes,
    rotationRentLamports: rent,
    contextsIncludingInitial: 101,
    dataBytesIncludingInitial: 187_456,
    rentLamportsIncludingInitial: 1_394_672_640n,
  });
  assert.equal(bytes, 185_600);
  assert.equal(rent, 1_380_864_000n);
});

test('fixture JSON is deterministic and encodes full-width amounts as decimal strings', () => {
  const first = buildFixtures();
  const second = buildFixtures();
  for (const [file, fixture] of Object.entries(first)) {
    const json = fixtureJson(fixture);
    assert.equal(json, fixtureJson(second[file]));
    assert.equal(JSON.parse(json).schemaVersion, 1);
    assert.ok(json.endsWith('\n'));
  }
  const fees = JSON.parse(fixtureJson(first['fee-split-vectors.json']));
  assert.equal(fees.u64Max, '18446744073709551615');
  const max = fees.vectors.find(({ input }) => input.feesIn === fees.u64Max);
  assert.equal(max.expected.lpPart, '18446744073709551615');
  assert.equal(max.expected.treasuryPart, '0');
  assert.equal(max.expected.carryOutBps, '0');
});
