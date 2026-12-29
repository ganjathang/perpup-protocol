// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {test} from 'node:test';
import {Connection} from '../../../../client/lib/solana.mjs';
import {nodeOf} from './exit-cli.mjs';
import {address} from './exit-fixtures.mjs';
import {limitRpc, publicRpcBudget} from './public-rpc.mjs';

test('public RPC calls use a shared rolling budget across methods and endpoints', async () => {
  let time = 0;
  const waits = [];
  const sent = [];
  const budget = publicRpcBudget({now: () => time, wait: async delay => { waits.push(delay); time += delay; }});
  const connect = url => limitRpc(new Connection(url, {fetchImpl: async (target, {body}) => {
    sent.push([time, target, JSON.parse(body).method]);
    return {ok: true, json: async () => ({result: []})};
  }}), budget);
  const first = connect('https://primary.invalid');
  const second = connect('https://secondary.invalid');
  const each = (count, send) => Promise.all(Array.from({length: count}, send));
  await each(9, () => first.getProgramAccounts(address(4)));
  time = 4_000;
  await second.getProgramAccounts(address(4));
  await first.getProgramAccounts(address(4));
  assert.deepEqual(waits, [6_000]);
  assert.deepEqual(sent.slice(-2).map(([at]) => at), [4_000, 10_000]);
  await each(50, () => first.call('getMultipleAccounts'));
  await second.call('getMultipleAccounts');
  assert.equal(waits.at(-1), 10_000);
  assert.equal(sent.at(-1)[0], 20_000);
  await each(249, () => second.getGenesisHash());
  await first.getSlot();
  assert.equal(waits.at(-1), 10_000);
  assert.equal(sent.at(-1)[0], 30_000);
  for (const [at] of sent) {
    const window = sent.filter(([then]) => then > at - 10_000 && then <= at);
    assert.ok(window.length <= 250);
    assert.ok(window.filter(([, , method]) => method === 'getProgramAccounts').length <= 10);
    assert.ok(window.filter(([, , method]) => method === 'getMultipleAccounts').length <= 50);
  }
});

test('account reads keep order and nulls across batches of at most 50', async () => {
  const keys = Array.from({length: 121}, (_, i) => address(i + 1));
  const batches = [];
  const node = nodeOf({getMultipleAccounts: async asked => {
    batches.push(asked.length);
    return {value: asked.map(key => key === keys[50] ? null : {owner: key, data: Buffer.alloc(0)})};
  }});
  assert.deepEqual((await node.load(keys)).map(account => account?.owner ?? null), keys.with(50, null));
  assert.deepEqual(batches, [50, 50, 21]);
});
