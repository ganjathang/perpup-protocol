// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Money that cannot be read is an error, never nothing, and only instructions that can be told are summed up.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {PORTFOLIO, SITE, address, portfolio} from './exit-fixtures.mjs';
import {refreshed} from './refreshed.mjs';
import {balance, createTokenAccount} from './site.mjs';
import {describe} from './summary.mjs';

test('a token account that cannot be read holds no figure', () => {
  assert.equal(balance(null), 0n);
  assert.throws(() => balance({data: Buffer.alloc(165)}), /cannot be read/);
  assert.throws(() => balance({owner: address(99), data: Buffer.alloc(165)}), /cannot be read/);
});

test('a simulation that returns no state is not read as no money', async () => {
  const node = {simulate: async () => ({code: null, accounts: [null]}), load: async () => [portfolio(address(5))]};
  const found = {address: PORTFOLIO, legs: [{side: 1, state: 'active', market: address(33)}]};
  await assert.rejects(refreshed(SITE, node, address(5), [found], [PORTFOLIO]), /cannot be read/);
});

test('only the creation that this client sends is told of the associated token program', async () => {
  const created = createTokenAccount(address(5), SITE.quoteMint);
  assert.equal((await describe(SITE, {}, [created])).summary.length, 1);
  await assert.rejects(describe(SITE, {}, [{...created, data: Buffer.from([99])}]), /cannot be told/);
  await assert.rejects(describe(SITE, {}, [{...created, data: Buffer.alloc(0)}]), /cannot be told/);
});
