// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {ACCEPT_ZERO, POLICY, RESERVES, TAKE_FREE, draws, figures, moved, quotable, redemption, rendered, reserve, worthAtLook, BOUNDARY} from './redeem.mjs';

const USDC = 1_000_000n;
const larger = (a, b) => (a > b ? a : b);

test('the written vectors are the model\'s', () => {
  assert.equal(readFileSync(new URL('redeem-vectors.json', import.meta.url), 'utf8'), rendered());
});

test('no redemption takes more than Q, breaks the reserve or costs a remaining share', () => {
  const below = draws(77);
  let paid = 0;
  for (let i = 0; i < 200_000; i++) {
    const policy = {...POLICY, reserveBps: RESERVES[i % RESERVES.length]};
    const capital = below(3_000n * USDC);
    const locked = below(2n) ? 0n : below(20n * USDC);
    const contracts = below(20_000_000n);
    const open = below(2n) ? {side: contracts + below(20_000_000n), ceiling: below(40_000_000n)} : {};
    const state = {capital, locked, margin: locked + below(2n) * below(50n * USDC), contracts, ...open, mark: 1n + below(100_000_000n),
      profit: below(2n) ? 0n : below(100n * USDC), supply: 1n + below(3_000n * USDC)};
    const shares = 1n + below(state.supply);
    const order = {shares, flags: Number(below(4n)), minOut: below(2n) ? 0n : below(capital + 1n), maxForfeit: below(2n) ? undefined : below(10n * USDC)};
    const result = redemption(state, order, policy);
    if (result.returned !== null || result.waits) continue;
    paid++;
    const equity = capital + locked;
    assert.ok(result.pay <= result.gross && result.gross <= result.free, 'within Q');
    assert.ok(result.pay <= capital && equity - result.pay >= (result.pay ? state.margin : 0n), 'what Core lets leave');
    assert.ok(result.pay === 0n || equity - result.pay >= reserve(state, policy.reserveBps), 'the reserve stays');
    assert.ok(result.burned > 0n && result.burned <= shares);
    const left = state.supply - result.burned;
    // Equity behind each remaining share does not fall.
    assert.ok(left === 0n || (equity - result.pay) * state.supply >= equity * left, 'a remaining share keeps its value');
    assert.ok(left !== 0n || result.fee === 0n, 'no fee without a share that keeps it');
    assert.ok(result.pay * shares >= order.minOut * result.burned);
    assert.ok(result.burned === shares || (order.flags & TAKE_FREE) !== 0);
    assert.ok(result.pay > 0n || (order.flags & ACCEPT_ZERO) !== 0);
  }
  assert.ok(paid > 20_000, `${paid} paid`);
});

test('what the position gains or loses up to the look', () => {
  const at = {contracts: 3n, mark: 50_000_000n};
  assert.equal(moved({...at, long: true, look: 50_100_001n}), 1n);
  assert.equal(moved({...at, long: true, look: 49_000_000n}), -3n);
  assert.equal(moved({...at, look: 49_000_000n}), 3n);
  assert.equal(moved({...at, look: 50_000_001n}), -1n);
  assert.equal(moved({...at, long: true}) + moved(at), 0n);
  // unpaid gain covers a loss first, and a gain up to the look is not paid out
  const worth = (moves, profit) => worthAtLook({capital: 90n, locked: 10n, profit, moves});
  assert.deepEqual([worth(-30n, 0n), worth(-30n, 20n), worth(-30n, 40n), worth(-101n, 0n), worth(-100n, 0n), worth(50n, 5n)], [70n, 90n, 100n, 0n, 0n, 100n]);
});

test('a redemption costs a remaining share nothing at the mark, at the look and at its worst price', () => {
  const below = draws(79);
  let lower = 0, returned = 0;
  for (let i = 0; i < 100_000; i++) {
    const mark = 1n + below(100_000_000n);
    const state = {capital: below(3_000n * USDC), locked: below(20n * USDC), contracts: below(20_000_000n), long: below(2n) === 0n, mark,
      look: 1n + below(2n * mark), profit: below(100n * USDC), supply: 1n + below(3_000n * USDC)};
    const order = {shares: 1n + below(state.supply), flags: ACCEPT_ZERO | TAKE_FREE, byOwner: true};
    const [found, plain] = [redemption(state, order), redemption({...state, look: mark}, order)];
    if (found.returned !== null) { returned++; continue; }
    const [equity, worth, left] = [state.capital + state.locked, worthAtLook(state), state.supply - found.burned];
    assert.ok(worth <= equity && found.pay <= plain.pay && found.burned === plain.burned && found.forfeit === plain.forfeit);
    lower += found.pay < plain.pay ? 1 : 0;
    for (const value of [equity, worth, equity + state.profit + larger(moved(state), 0n)]) {
      assert.ok(left === 0n || (value - found.pay) * state.supply >= value * left);
    }
  }
  assert.ok(lower > 10_000 && returned > 100, `${lower} ${returned}`);
});

test('anybody but the holder pays a redemption no more than the exit fee below what it pays at the mark', () => {
  const below = draws(80);
  let near = 0, far = 0;
  for (let i = 0; i < 100_000; i++) {
    const mark = 1n + below(100_000_000n);
    const way = 1n + mark / (1n + below(400n));
    const state = {capital: below(3_000n * USDC), locked: below(20n * USDC), contracts: below(20_000_000n), long: below(2n) === 0n, mark,
      look: larger(1n, mark + way - below(2n * way)), profit: below(2n) * below(20n * USDC), supply: 1n + below(3_000n * USDC)};
    const order = {shares: 1n + below(state.supply), flags: ACCEPT_ZERO | TAKE_FREE};
    const [other, own, plain] = [redemption(state, order), redemption(state, {...order, byOwner: true}), redemption({...state, look: mark}, order)];
    if (other.waits) { far += own.returned === null ? 1 : 0; continue; }
    near++;
    assert.deepEqual([other.pay, other.burned], [own.pay, own.burned]);
    assert.ok(other.pay * 10_000n + 20_000n >= plain.pay * 9_980n, `${other.pay} against ${plain.pay}`);
  }
  assert.ok(near > 10_000 && far > 1_000, `${near} ${far}`);
});

test('a smaller Q never burns more', () => {
  const state = {capital: 1_000n * USDC, supply: 1_000n * USDC, contracts: 0n, mark: 50_000_000n};
  let last = state.supply + 1n;
  for (let units = 0n; units <= 8_000_000n; units += 100_000n) {
    const {burned} = redemption({...state, contracts: units}, {shares: state.supply, flags: TAKE_FREE});
    assert.ok(burned <= last);
    last = burned;
  }
  assert.equal(last, 0n);
});

test('a dust position keeps back what Core does, not only the multiple', () => {
  const state = {capital: 100n * USDC, supply: 100n * USDC, contracts: 2n, mark: 50_000_000n, margin: 10_000n};
  assert.equal(reserve(state, POLICY.reserveBps), 333n);
  assert.equal(quotable(state), 100n * USDC - 10_000n);
});

test('a pool of 1,000 with positions of 33, 66 and 132', () => {
  const free = reserveBps => [33n, 66n, 132n].map(value => figures(value, reserveBps).free);
  // The pool's position is an open side of its own: up to a multiple of four of it, the four decides.
  for (const bps of [33_300n, 30_000n, 40_000n]) assert.deepEqual(free(bps), [868_000_000n, 736_000_000n, 472_000_000n]);
  assert.deepEqual(free(75_000n), [752_500_000n, 505_000_000n, 10_000_000n]);
});

test('a reserve that does not fit a 64-bit word is the largest one', () => {
  for (const {expected, ...state} of BOUNDARY) assert.equal(reserve(state, POLICY.reserveBps), expected, `${state.side} ${state.ceiling} ${state.mark}`);
});
