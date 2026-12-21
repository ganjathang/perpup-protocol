// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import { feeSplitVectors } from './fee-split.js';
import { rotationAccounting } from './rotation-accounting.js';
import { generation2, spreadMatrix } from './spread-matrix.js';

export function traderCost(combinations) {
  const { tradeFeeBps: matcherAddedTradeFeeBps } = generation2;
  const traderOpeningFeeBps = generation2.tradeFeeBps;
  return {
    scope: 'Indicative inventory-increasing trade cost before dynamic parts, in basis points.',
    rows: combinations.map(({ baseSpreadBps, reduceSpreadBps, crossBetaBps, maxSkewBps }) => ({
      baseSpreadBps, reduceSpreadBps, crossBetaBps, maxSkewBps,
      matcherAddedTradeFeeBps, traderOpeningFeeBps,
      totalBeforeDynamicPartsBps: baseSpreadBps + matcherAddedTradeFeeBps + traderOpeningFeeBps,
    })),
  };
}

export function buildFixtures() {
  const matrix = spreadMatrix();
  return {
    'spread-matrix.json': matrix,
    'fee-split-vectors.json': feeSplitVectors(),
    'trader-cost.json': traderCost(matrix.combinations),
    'rotation-accounting.json': rotationAccounting(),
  };
}

export function fixtureJson(fixture) {
  return JSON.stringify({ schemaVersion: 1, ...fixture }, (_, value) =>
    typeof value === 'bigint' ? value.toString() : value, 2) + '\n';
}
