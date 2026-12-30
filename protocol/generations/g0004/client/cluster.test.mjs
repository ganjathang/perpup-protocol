// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The one manifest of the addresses that the price program and its client compile in.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {CLIENT_FILE, clientConstants, cluster, leanIds} from '../sources/cluster.mjs';

const manifest = JSON.parse(readFileSync(new URL('../sources/clusters.json', import.meta.url), 'utf8'));
const changed = change => {
  const copy = structuredClone(manifest);
  change(copy.devnet);
  return copy;
};

test('the client of the repository is Mainnet\'s, as the generator writes it', () => {
  assert.equal(readFileSync(CLIENT_FILE, 'utf8'), clientConstants('mainnet'));
});

test('a cluster without every entry, or with another one, is refused', () => {
  assert.throws(() => cluster('testnet'), /no cluster testnet/);
  for (const change of [entry => delete entry.usdc, entry => delete entry.hop, entry => delete entry.hop.whirlpool,
    entry => delete entry.pyth.jup.feed, entry => { entry.lifinity = entry.usdc; }]) {
    assert.throws(() => leanIds('devnet', changed(change)), /missing/);
  }
  for (const change of [entry => { entry.usdc = null; }, entry => { entry.usdc = ''; },
    entry => { entry.raydiumV4 = 'abc'; }, entry => { entry.pyth.sol.feed = 'ef'; }]) {
    assert.throws(() => leanIds('devnet', changed(change)));
  }
});

test('Devnet has its own keys and lists no second pool of a hop', () => {
  assert.notEqual(leanIds('devnet'), leanIds('mainnet'));
  assert.deepEqual(Object.values(cluster('devnet').hop), [null, null, null]);
  assert.match(clientConstants('devnet'), /CLUSTER = 'devnet'/);
  assert.equal(leanIds('devnet').match(/no listed pool/g).length, 3);
});
