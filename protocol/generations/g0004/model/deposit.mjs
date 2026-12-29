// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A reference for a priced deposit, written from the rule and independent of the program and the client. All amounts
// are BigInt atoms. The loss on leaving at once is what `redeem.mjs` pays for the new shares out of the pool as the
// deposit leaves it, with everything free: a lack of free money delays a payment and takes nothing from it.
// `node deposit.mjs` rewrites deposit-vectors.json; with an argument it answers that one case.
import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {POLICY, TAKE_FREE, draws, redemption} from './redeem.mjs';

const U64 = (1n << 64n) - 1n;
const up = (a, b) => (a + b - 1n) / b;

/**
 * What leaving at once with `minted` shares, bought for `cost`, would lose. `supply` and `equity` are those before, and
 * `moves` is what the pool's position gains, or loses below zero, from the mark to the look (`moved` of `redeem.mjs`).
 */
export function lossOfLeaving({supply, equity, profit = 0n, moves = 0n}, minted, cost) {
  const after = {capital: equity + cost > U64 ? U64 : equity + cost, supply: supply + minted, contracts: 0n, mark: 0n, profit, moves};
  return cost - redemption(after, {shares: minted, flags: TAKE_FREE}, POLICY).pay;
}

/**
 * A deposit of `amount`. `profit` is the pool's unpaid gain and `buffer` the market's; a gain in `moves` is bought too. The answer's `returned` names
 * why the whole amount goes back, or is null: then `minted` shares are bought for `cost`, and `loss` is what leaving
 * at once would lose. `loss` is told as well where it is above the signed `maxLoss`.
 */
export function deposit({supply, equity, profit = 0n, buffer = 0n, moves = 0n}, {amount, minOut = 0n, maxLoss = 0n}) {
  const nothing = (returned, loss = 0n) => ({returned, minted: 0n, cost: 0n, loss});
  const base = equity + profit + buffer + (moves > 0n ? moves : 0n);
  if (supply === 0n || base === 0n || base > U64) return nothing('no price');
  const minted = amount * supply / base;
  if (minted === 0n || minted > U64 - supply) return nothing('no shares');
  if (minted < minOut) return nothing('fewer shares than the least');
  const cost = up(minted * base, supply);
  const loss = lossOfLeaving({supply, equity, profit, moves}, minted, cost);
  return loss > maxLoss ? nothing('leaving at once costs more than signed', loss) : {returned: null, minted, cost, loss};
}

/* The vectors: a pool without a position, so that nothing but the rule decides. */

const USDC = 1_000_000n;
const pool = (equity, buffer = 0n, supply = equity) => ({supply, equity, buffer});

/** Each with the largest loss signed at the figure and one atom below it. */
export const STATES = [
  ['a normal pool of 500 with a buffer of 4', pool(500n * USDC, 4n * USDC), 10n * USDC],
  ['the same, a deposit of 100', pool(500n * USDC, 4n * USDC), 100n * USDC],
  ['the same, a deposit of 1,000', pool(500n * USDC, 4n * USDC), 1_000n * USDC],
  ['a pool of 500 with a buffer of 5,000', pool(500n * USDC, 5_000n * USDC), 1_000n * USDC],
  ['a pool of 20 with a buffer of 100,000', pool(20n * USDC, 100_000n * USDC), 1_000n * USDC],
  ['a pool of 20 with a buffer of 900,000', pool(20n * USDC, 900_000n * USDC), 100_000n * USDC],
  ['a drained buffer', pool(500n * USDC, 0n), 1_000n * USDC],
  ['a price that does not divide', pool(997_654_321n, 12_345_678n, 1_234_567_891n), 1_000_000_007n],
  ['a share worth more than one atom', pool(1_000n * USDC, 0n, 3n), 700n * USDC],
  ['one atom', pool(500n * USDC, 4n * USDC), 1n],
  ['an amount that buys no share', pool(1_000n * USDC, 0n, 1n), 999n * USDC],
  ['no shares left', {supply: 0n, equity: 500n * USDC, buffer: 0n}, 10n * USDC],
];

export function vectors() {
  const below = draws(0x243f6a8885a308d3n);
  const drawn = Array.from({length: 40}, (_, i) => {
    const equity = 1n + below(2_000n * USDC);
    return [`drawn ${i}`, pool(equity, below([1n, 10n * USDC, 100_000n * USDC][Number(below(3n))]), 1n + below(2_000n * USDC)), 1n + below(2_000n * USDC)];
  });
  return [...STATES, ...drawn].flatMap(([name, state, amount]) => {
    const {loss} = deposit(state, {amount, maxLoss: U64});
    return [loss, loss === 0n ? 0n : loss - 1n, 0n].filter((limit, i, all) => all.indexOf(limit) === i).map(maxLoss =>
      ({name: `${name}, at most ${maxLoss}`, ...state, amount, maxLoss, expected: deposit(state, {amount, maxLoss})}));
  });
}
export const rendered = () => `${JSON.stringify(vectors(), (_, v) => (typeof v === 'bigint' ? Number(v) : v), 1)}\n`;

/** `node deposit.mjs '{"state":…,"order":…}'` answers one case, numbers as decimal strings. */
export function answer(text) {
  const big = found => Object.fromEntries(Object.entries(found).map(([name, value]) => [name, BigInt(value)]));
  const {state, order} = JSON.parse(text);
  return JSON.stringify(deposit(big(state), big(order)), (_, v) => (typeof v === 'bigint' ? v.toString() : v));
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  if (process.argv[2]) console.log(answer(process.argv[2]));
  else writeFileSync(new URL('deposit-vectors.json', import.meta.url), rendered());
}
