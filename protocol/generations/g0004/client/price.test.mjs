// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The price program's instructions, from the Mainnet accounts that the program's tests read.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {COMPUTE_BUDGET_PROGRAM, TOKEN_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';
import {VENUE, filled, initPrice, openingAccount, poolAccounts, refreshPrice} from './instructions/price.mjs';
import {priceSource} from './price-steps.mjs';

const fixtures = JSON.parse(readFileSync(new URL('../harness/fixtures/price_accounts.json', import.meta.url)));
const pool = (name, venue) => ({address: fixtures[`pool.${name}`].address, venue,
  data: Buffer.from(fixtures[`pool.${name}`].data, 'hex')});
const vaults = name => ['vaultCoin', 'vaultPc', 'lpMint'].map(of => fixtures[`${name}.${of}`].address);
const solUsdc = pool('solusdc', VENUE.raydiumV4);
const near = pool('near', VENUE.raydiumCpmm);
const PROGRAM = fixtures['pool.fart'].address;
const PRICE = fixtures['pool.unburned'].address;
const keys = instruction => instruction.keys.map(meta => meta.pubkey);

test('a pool of either venue names the vaults and the LP mint that are its own', () => {
  for (const [name, of] of [['solusdc', solUsdc], ['near', near], ['useless', pool('useless', VENUE.raydiumCpmm)],
    ['t22', pool('t22', VENUE.raydiumCpmm)]]) assert.deepEqual(poolAccounts(of), [of.address, ...vaults(name)], name);
  assert.equal(poolAccounts({...near, venue: VENUE.raydiumV4}), null);
  assert.equal(poolAccounts({...solUsdc, venue: VENUE.raydiumCpmm}), null);
  assert.equal(poolAccounts({...near, venue: 2}), null);
});

test('Init takes the venues in bytes 2 and 3 and the pools in order', () => {
  const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5, confCapBps: 500};
  const base = fixtures['near.mintCoin'].address;
  const one = initPrice({priceProgram: PROGRAM, price: PRICE, pool: near, baseMint: base, unit: -1, sampling});
  // the shared place is filled with the price program, which the packet names anyway
  assert.deepEqual(keys(one), [PRICE, ...poolAccounts(near), PROGRAM, base]);
  assert.equal(one.data.toString('hex'), '00ff0100000000001000040096003200' + '04005a000500f401');
  assert.deepEqual([one.keys[0].isSigner, one.keys[0].isWritable], [true, true]);
  const two = initPrice({priceProgram: PROGRAM, price: PRICE, pool: near, hop: solUsdc, baseMint: base, unit: 0, sampling});
  assert.deepEqual(keys(two), [PRICE, ...poolAccounts(near), ...poolAccounts(solUsdc), PROGRAM, base]);
  assert.equal(two.data.subarray(0, 8).toString('hex'), '0100010000000000');
  assert.throws(() => initPrice({priceProgram: PROGRAM, price: PRICE, pool: {...near, venue: 0}, baseMint: base, unit: 0, sampling}),
    /is no pool of venue 0/);
});

test('unused places of two pools are filled with three programs in a fixed order', () => {
  assert.deepEqual(filled(PROGRAM, ['a', 'b', 'c', null, 'd', 'e', 'f', null, null]),
    ['a', 'b', 'c', PROGRAM, 'd', 'e', 'f', COMPUTE_BUDGET_PROGRAM, TOKEN_PROGRAM]);
  // one that the instruction already has is passed over
  assert.deepEqual(filled(PROGRAM, [TOKEN_PROGRAM, null, null]), [TOKEN_PROGRAM, PROGRAM, COMPUTE_BUDGET_PROGRAM]);
  assert.throws(() => filled(PROGRAM, [null, null, null, null]), /no program is left/);
});

test('a price record is looked at through the venues that it names', async () => {
  const record = Buffer.alloc(304);
  record.set(pack(['u8', 1]), 8);
  record.set(pack(['key', near.address], ['key', solUsdc.address]), 136);
  record.set([VENUE.raydiumCpmm, VENUE.raydiumV4], 233);
  const node = {load: async ([key]) => [key === PRICE ? {owner: PROGRAM, data: record}
    : {data: [near, solUsdc].find(of => of.address === key).data}]};
  const {instruction} = await priceSource(node, PRICE);
  assert.deepEqual(instruction, refreshPrice({priceProgram: PROGRAM, price: PRICE, pool: near, hop: solUsdc}));
  assert.equal(instruction.data.toString('hex'), '03');
  record[233] = VENUE.raydiumV4;
  assert.equal((await priceSource(node, PRICE)).instruction, null);
});

test('a Whirlpool takes its vaults, a filler in the fourth place, and at Init its Oracle there', () => {
  const pool = name => ({address: fixtures[`whirl.${name}`].address, venue: VENUE.whirlpool,
    data: Buffer.from(fixtures[`whirl.${name}`].data, 'hex')});
  const at = name => fixtures[`whirl.${name}`].address;
  const sol = pool('solusdc');
  assert.deepEqual(poolAccounts(sol), [sol.address, at('solusdc.vaultA'), at('solusdc.vaultB'), null]);
  assert.equal(openingAccount(sol), null);
  const trump = pool('trump');
  assert.equal(openingAccount(trump), at('trump.oracle'));
  assert.equal(poolAccounts(trump)[3], null);
  const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5,
    confCapBps: 500};
  const [price, priceProgram] = [PRICE, PROGRAM];
  const init = initPrice({priceProgram, price, pool: trump, baseMint: at('trump.mintA'), unit: 0, sampling});
  assert.equal(init.keys[4].pubkey, at('trump.oracle'));
  const refresh = refreshPrice({priceProgram, price, pool: trump, hop: sol});
  assert.equal(refresh.keys.length, 10);
  assert.equal(new Set(refresh.keys.map(meta => meta.pubkey)).size, 10);
  assert.ok(!refresh.keys.some(meta => meta.pubkey === at('trump.oracle')));
});
