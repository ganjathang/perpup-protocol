// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import {nodeOf} from './exit-cli.mjs';
import {address, connection} from './exit-fixtures.mjs';
import {behindPrices} from './refreshed.mjs';

const site = {adapterProgram: address(1), wrapper: address(2)};
const ix = (program, from, count) => ({programId: program, data: Buffer.from([1]),
  keys: Array.from({length: count}, (_, i) => ({pubkey: address(from + i), isSigner: false, isWritable: false}))});
const WALLET = address(200);

test('a form of the price steps that does not fit with all that is signed is left for a smaller one, and never sent to the node', async () => {
  const steps = [{price: address(9), slot: 0n, instruction: ix(address(3), 10, 2)}, {market: address(8), instruction: ix(site.adapterProgram, 20, 8)}];
  const sizes = [];
  const node = {simulate: async instructions => { sizes.push(instructions.length); return {code: null, accounts: []}; }};
  // The trade alone fits beside every step; with its assertions only beside the look.
  const tried = await behindPrices(site, node, WALLET, steps, [ix(address(4), 40, 4)], [], [ix(address(4), 40, 27)]);
  assert.deepEqual([tried.code, tried.prefix], [null, steps.slice(0, 1)]);
  assert.deepEqual(sizes, [2]);
});

test('a packet that is too large is told without asking the node', async () => {
  const rpc = connection(new Map());
  let asked = 0;
  rpc.simulate = async () => { asked += 1; return {err: null, logs: [], unitsConsumed: 1, accounts: []}; };
  const {code} = await nodeOf(rpc, {note: () => {}}).simulate([ix(address(4), 10, 40)], WALLET, []);
  assert.deepEqual([code, asked], ['too large', 0]);
});
