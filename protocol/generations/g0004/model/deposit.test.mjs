// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {deposit, lossOfLeaving, rendered} from './deposit.mjs';
import {draws, worthAtLook} from './redeem.mjs';

const USDC = 1_000_000n;
const ANY = (1n << 64n) - 1n;

test('the written vectors are the model\'s', () => {
  assert.equal(readFileSync(new URL('deposit-vectors.json', import.meta.url), 'utf8'), rendered());
});

test('the measured cases cost what the formula says', () => {
  const lost = (equity, buffer, amount) => deposit({supply: equity, equity, buffer}, {amount, maxLoss: ANY}).loss;
  assert.equal(lost(20n * USDC, 100_000n * USDC, 1_000n * USDC) / 10_000n, 98_992n);
  assert.equal(lost(500n * USDC, 5_000n * USDC, 1_000n * USDC) / 10_000n, 76_969n);
  assert.equal(lost(20n * USDC, 900_000n * USDC, 100_000n * USDC) / USDC, 90_018n);
});

/** Deposits and leaving at once in any order: what a pool's cash is per share never falls, so nobody loses more. */
test('nobody who leaves loses more than what was signed for all deposits', () => {
  const below = draws(5);
  let left = 0;
  for (let run = 0; run < 20_000; run++) {
    let [supply, equity] = [1n + below(1_000n * USDC), 0n];
    equity = 1n + below(1_000n * USDC);
    const buffer = below(5_000n * USDC);
    let [minted, spent, signed] = [0n, 0n, 0n];
    for (let step = 0; step < 4; step++) {
      const amount = 1n + below(1_000n * USDC);
      const found = deposit({supply, equity, buffer}, {amount, maxLoss: ANY});
      if (found.returned !== null) continue;
      assert.ok(found.loss >= 1n && found.loss <= found.cost && found.cost <= amount);
      [supply, equity] = [supply + found.minted, equity + found.cost];
      [minted, spent, signed] = [minted + found.minted, spent + found.cost, signed + found.loss];
      // Others deposit and leave in between.
      const other = deposit({supply, equity, buffer}, {amount: 1n + below(500n * USDC), maxLoss: ANY});
      if (other.returned === null) [supply, equity] = [supply + other.minted, equity + other.cost];
    }
    if (!minted) continue;
    const loss = lossOfLeaving({supply: supply - minted, equity: equity - spent}, minted, spent);
    assert.ok(loss <= signed + 4n, `${loss} of ${signed}`);
    left++;
  }
  assert.ok(left > 15_000, `${left}`);
});

test('a joiner pays for a gain up to the look, and signs for a loss up to it', () => {
  const pool = {supply: 100n * USDC, equity: 100n * USDC, profit: 5n * USDC};
  const taken = moves => deposit({...pool, moves}, {amount: 50n * USDC, maxLoss: ANY});
  const [level, up, down, covered] = [0n, 20n * USDC, -20n * USDC, -5n * USDC].map(taken);
  assert.ok(up.minted < level.minted && up.loss > level.loss);
  assert.deepEqual([down.minted, down.cost, covered.loss], [level.minted, level.cost, level.loss]);
  assert.ok(down.loss > level.loss);
  assert.equal(deposit({...pool, moves: -20n * USDC}, {amount: 50n * USDC, maxLoss: down.loss - 1n}).returned, 'leaving at once costs more than signed');
  assert.equal(deposit({...pool, moves: ANY}, {amount: 50n * USDC, maxLoss: ANY}).returned, 'no price');
});

test('a deposit costs a share there nothing at the mark, at the look and at its price', () => {
  const below = draws(83);
  let taken = 0;
  for (let i = 0; i < 100_000; i++) {
    const state = {supply: 1n + below(1_000n * USDC), equity: 1n + below(1_000n * USDC), profit: below(50n * USDC), buffer: below(50n * USDC),
      moves: below(400n * USDC) - 200n * USDC};
    const found = deposit(state, {amount: 1n + below(1_000n * USDC), maxLoss: ANY});
    if (found.returned !== null) continue;
    taken++;
    const worth = added => worthAtLook({capital: state.equity + added, profit: state.profit, moves: state.moves});
    const dear = state.equity + state.profit + state.buffer + (state.moves > 0n ? state.moves : 0n);
    for (const [before, after] of [[state.equity, state.equity + found.cost], [worth(0n), worth(found.cost)], [dear, dear + found.cost]]) {
      assert.ok(after * state.supply >= before * (state.supply + found.minted));
    }
  }
  assert.ok(taken > 90_000, `${taken}`);
});
