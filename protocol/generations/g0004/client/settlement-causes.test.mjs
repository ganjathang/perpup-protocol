// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {settlementCause} from './settlement-causes.mjs';

test('a settlement without free money waits for a smaller position, a deposit or the end of the market', () => {
  for (const code of [107, 1417, 1443]) assert.match(settlementCause(code), /smaller.*deposit.*end of the market/, `${code}`);
});

test('a settlement refused for its price waits for a newer published price', () => {
  for (const code of [1418, 1433, 1471]) {
    assert.match(settlementCause(code), /newer published price/, `${code}`);
    assert.doesNotMatch(settlementCause(code), /smaller|deposit/);
  }
});

test('every other refusal is told by its code, without advice', () => {
  for (const code of [1412, 1413, 1416, 1441, 1442, 1448, 1449, 9999]) {
    assert.equal(settlementCause(code), `the settlement is refused (${code})`);
  }
});
