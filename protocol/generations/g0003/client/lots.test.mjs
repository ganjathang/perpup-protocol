// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {readAccount} from './accounts.mjs';
import {lotAddress} from './addresses.mjs';
import {loadSuite} from './fixtures/load.mjs';
import {LOT_TAKEN, freeLot} from './lots.mjs';
import {ERRORS} from './errors.mjs';
import {decodeBase58, findProgramAddress} from '../../../../client/lib/solana.mjs';

const {identities: ids, vectors} = loadSuite('lp');
/** Every lot the recorded runs left behind, as a list of the chain gives them. */
const recorded = vectors.flatMap(({after}) => [...after ?? []]).filter(([, account]) => account?.owner === ids.wrapper && account.data?.length === 104)
  .map(([, account]) => readAccount('lot', account, ids.wrapper)).filter(Boolean);

test('a lot stands at the address of its pool, its holder and its number, whatever the lock epoch', () => {
  const holder = recorded[0]?.holder ?? ids.pool;
  const u32 = Buffer.alloc(4);
  u32.writeUInt32LE(7);
  const {address: expected} = findProgramAddress([Buffer.from('lot_'), decodeBase58(ids.pool, 32), decodeBase58(holder, 32), u32], ids.wrapper);
  assert.equal(lotAddress(ids.wrapper, ids.pool, holder, 7), expected);
  assert.equal(lotAddress.length, 4, 'no epoch among the arguments: a fifth would be taken for nothing and hide a caller that still passes one');
});

test('a number is taken while its lot exists, in any epoch, reserved or locked', () => {
  const lots = [{number: 0, epoch: 0n, lock: 5n}, {number: 1, epoch: 3n, lock: 0n}, {number: 2, epoch: 1n, lock: 9n}];
  assert.equal(freeLot({lots, from: 0}), 3);
  assert.equal(freeLot({lots, from: 1}), 3);
  assert.equal(freeLot({lots, from: 40}), 40);
  // The lot of epoch 0 was collected and closed: its number is free again, the others are not.
  assert.equal(freeLot({lots: lots.slice(1), from: 0}), 0);
  assert.equal(freeLot({lots: [], from: 0}), 0);
});

test('a request that was read after the lots keeps its number too, and the search goes around the end', () => {
  assert.equal(freeLot({lots: [{number: 0}], requests: [{lot: 1}], from: 0}), 2);
  assert.equal(freeLot({lots: [{number: 2 ** 32 - 1}, {number: 0}], from: 2 ** 32 - 1}), 1);
  for (const from of [-1, 2 ** 32, 1.5]) assert.throws(() => freeLot({lots: [], from}), /whole number below 2\^32/);
});

test('two tabs that read the same state choose different numbers, and never one that is taken', () => {
  const lots = recorded.length ? recorded : [{number: 0}];
  const taken = new Set(lots.map(({number}) => number));
  const chosen = Array.from({length: 64}, () => freeLot({lots}));
  assert.ok(chosen.every(number => Number.isInteger(number) && number >= 0 && number < 2 ** 32 && !taken.has(number)));
  assert.ok(new Set(chosen).size >= 63, 'numbers from 2^32 hardly ever meet');
});

test('the refusal of a taken number is the one the Wrapper names', () => {
  assert.match(ERRORS.Wrapper[LOT_TAKEN], /lot already exists/i);
});
