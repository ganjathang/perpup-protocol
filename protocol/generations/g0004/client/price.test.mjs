// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The price program's instructions, from the Mainnet accounts that the program's tests read.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {COMPUTE_BUDGET_PROGRAM, TOKEN_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';
import {HOP_POOLS, QUOTE_MINTS, quoteAmount, rangeAmounts, rangeFigures, activeBin, binArrayAddress, PUMPSWAP_CONFIG, VENUE, filled, initPrice, openingAccount, poolAccounts, quoteDepth, swapFee,
  refreshPrice, STORED_ROOT} from './instructions/price.mjs';
import {poolPrice, routeAllowed} from './instructions/pool-price.mjs';
import {depthsOf, priceSource} from './price-steps.mjs';

const fixtures = JSON.parse(readFileSync(new URL('../harness/fixtures/price_accounts.json', import.meta.url)));
const pool = (name, venue) => ({address: fixtures[`pool.${name}`].address, venue,
  data: Buffer.from(fixtures[`pool.${name}`].data, 'hex')});
/** An account of the fixtures as a node gives it. */
const account = key => ({address: fixtures[key].address, owner: fixtures[key].owner,
  data: Buffer.from(fixtures[key].data, 'hex')});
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
  const useless = pool('useless', VENUE.raydiumCpmm);
  const two = initPrice({priceProgram: PROGRAM, price: PRICE, pool: useless, hop: solUsdc,
    baseMint: fixtures['useless.mintPc'].address, unit: 0, sampling});
  assert.deepEqual(keys(two), [PRICE, ...poolAccounts(useless), ...poolAccounts(solUsdc), PROGRAM,
    fixtures['useless.mintPc'].address]);
  assert.equal(two.data.subarray(0, 8).toString('hex'), '0100010000000000');
  assert.throws(() => initPrice({priceProgram: PROGRAM, price: PRICE, pool: {...near, venue: 0}, baseMint: base, unit: 0, sampling}),
    /is no pool of venue 0/);
});

test('Init is built only for a pool that holds the coin', () => {
  const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5, confCapBps: 500};
  const request = {priceProgram: PROGRAM, price: PRICE, pool: near, unit: 0, sampling};
  const other = fixtures['useless.mintCoin'].address;
  // another coin's mint, and the pool's own quote in the coin's place
  for (const baseMint of [other, QUOTE_MINTS.usdc]) {
    assert.throws(() => initPrice({...request, baseMint}), /not of the coin/);
  }
  assert.ok(initPrice({...request, baseMint: fixtures['near.mintCoin'].address}));
});

test('InitHop is built only for a listed wSOL / USDC pool', () => {
  const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5, confCapBps: 500};
  const request = {priceProgram: PROGRAM, price: PRICE, pool: near, baseMint: fixtures['near.mintCoin'].address, unit: 0, sampling};
  assert.deepEqual([solUsdc.address, HOP_POOLS[VENUE.whirlpool], HOP_POOLS[VENUE.raydiumClmm]],
    [HOP_POOLS[VENUE.raydiumV4], fixtures['whirl.solusdc'].address, fixtures['clmm.solusdc'].address]);
  // the same pool at another address, and a listed address under another exchange
  for (const hop of [{...solUsdc, address: near.address}, {...solUsdc, venue: VENUE.whirlpool}]) {
    assert.throws(() => initPrice({...request, hop}), /none of the listed wSOL \/ USDC pools|is no pool of venue 2/);
  }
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
  const node = {load: async keys => keys.map(key => (key === PRICE ? {owner: PROGRAM, data: record}
    : {data: [near, solUsdc].find(of => of.address === key).data}))};
  const {instruction} = await priceSource(node, PRICE);
  assert.deepEqual(instruction, refreshPrice({priceProgram: PROGRAM, price: PRICE, pool: near, hop: solUsdc}));
  assert.equal(instruction.data.toString('hex'), '03');
  record[233] = VENUE.raydiumV4;
  assert.equal((await priceSource(node, PRICE)).instruction, null);
});

test('the look of a Whirlpool or a CLMM pool names no account that depends on where its price stands', () => {
  for (const venue of [VENUE.whirlpool, VENUE.raydiumClmm]) {
    const data = Buffer.alloc(venue === VENUE.whirlpool ? 653 : 1544, 7);
    const pool = {address: near.address, venue, data};
    const look = () => refreshPrice({priceProgram: PROGRAM, price: PRICE, pool});
    const before = look();
    // the liquidity, the root and the current tick behind them
    const {liquidity, root} = STORED_ROOT[venue];
    data.fill(9, liquidity, root + 36);
    assert.deepEqual(look(), before);
  }
});

test('a Whirlpool takes its vaults, a filler in the fourth place, and at Init its Oracle there', () => {
  const pool = name => ({...account(`whirl.${name}`), venue: VENUE.whirlpool});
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

const SAMPLING = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5,
  confCapBps: 500};
const pumpAt = name => fixtures[`pump.${name}`].address;
const pumpData = name => Buffer.from(fixtures[`pump.${name}`].data, 'hex');
const pump = name => ({...account(`pump.${name}`), venue: VENUE.pumpSwap});
const pumpVaults = name => ['baseVault', 'quoteVault'].map(of => account(`pump.${name}.${of}`));

test('a PumpSwap pool names its vaults and LP mint, and the configuration stands in the shared place', () => {
  assert.equal(PUMPSWAP_CONFIG, fixtures['pump.config'].address);
  for (const name of ['pumpusdc', 'troll']) {
    assert.deepEqual(poolAccounts(pump(name)),
      [pumpAt(name), pumpAt(`${name}.baseVault`), pumpAt(`${name}.quoteVault`), pumpAt(`${name}.lpMint`)]);
  }
  assert.equal(poolAccounts({...pump('troll'), data: pumpData('troll').subarray(0, 286)}), null);
  const whirl = {address: fixtures['whirl.solusdc'].address, venue: VENUE.whirlpool,
    data: Buffer.from(fixtures['whirl.solusdc'].data, 'hex')};
  const refresh = refreshPrice({priceProgram: PROGRAM, price: PRICE, pool: pump('troll'), hop: whirl});
  assert.equal(keys(refresh).at(-1), PUMPSWAP_CONFIG);
  assert.equal(new Set(keys(refresh)).size, refresh.keys.length);
});

test('the depth is the quote at the price: what a reserve pool holds, or a Whirlpool\'s active liquidity', () => {
  const troll = pump('troll');
  const fees = troll.data.readBigUInt64LE(271) + troll.data.readBigUInt64LE(279);
  assert.equal(quoteDepth(troll, false, pumpVaults('troll')), pumpVaults('troll')[1].data.readBigUInt64LE(64) - fees);
  const whirl = Buffer.from(fixtures['whirl.solusdc'].data, 'hex');
  const wide = at => whirl.readBigUInt64LE(at) + (whirl.readBigUInt64LE(at + 8) << 64n);
  const sol = {...account('whirl.solusdc'), venue: VENUE.whirlpool};
  assert.equal(quoteDepth(sol, false, []), (wide(49) * wide(65)) >> 64n);
  assert.equal(quoteAmount(sol, true, []), (wide(49) << 64n) / wide(65));
  assert.equal(quoteDepth(sol, true, []), 1n << BigInt(((wide(49) << 64n) / wide(65)).toString(2).length - 1));
});

test('Init writes no least depth, behind the venues', () => {
  const whirl = name => ({...account(`whirl.${name}`), venue: VENUE.whirlpool});
  const request = {priceProgram: PROGRAM, price: PRICE, baseMint: pumpAt('troll.baseMint'), unit: 3, sampling: SAMPLING};
  const bytes = extra => [...initPrice({...request, ...extra}).data.subarray(0, 8)];
  assert.deepEqual(bytes({pool: pump('troll'), hop: whirl('solusdc')}), [1, 3, 3, 2, 0, 0, 0, 0]);
  assert.deepEqual(bytes({pool: pump('pumpusdc'), baseMint: pumpAt('pumpusdc.baseMint')}), [0, 3, 3, 0, 0, 0, 0, 0]);
  // a pool of one coin beside the mint of another is not built
  assert.throws(() => bytes({pool: pump('pumpusdc')}), /not of the coin/);
});

test('a price account\'s two minima stand beside the depth its pools have now', async () => {
  const record = Buffer.alloc(304);
  record.set(pack(['u8', 1]), 8);
  record.set(pack(['key', pumpAt('pumpusdc')]), 136);
  record.set(pack(['key', pumpAt('pumpusdc')]), 168);
  record.set([VENUE.pumpSwap, VENUE.pumpSwap, 20, 63], 233);
  const byKey = new Map([[PRICE, {owner: PROGRAM, data: record}], [pumpAt('pumpusdc'), pump('pumpusdc')],
    ...pumpVaults('pumpusdc').map(vault => [vault.address, vault])]);
  const found = await depthsOf({load: async keys => keys.map(key => byKey.get(key))}, PRICE);
  const depth = quoteDepth(pump('pumpusdc'), false, pumpVaults('pumpusdc'));
  assert.deepEqual(found.map(of => [of.depth, of.minimum]), [[depth, 1n << 20n], [depth, 1n << 63n]]);
  assert.deepEqual(found.map(of => of.amount), [depth, depth]);
});

test('a collection of fees between two reads changes no depth that is shown', async () => {
  const record = Buffer.alloc(304);
  record.set(pack(['u8', 0]), 8);
  record.set(pack(['key', pumpAt('pumpusdc')]), 136);
  record.set([VENUE.pumpSwap, 0, 20], 233);
  const fees = pump('pumpusdc').data.readBigUInt64LE(271);
  assert.ok(fees > 0n);
  // after the first answer the protocol collects its fees: the pool owes less and its vault holds less
  let collected = false;
  const answerTo = key => {
    if (key === PRICE) return {owner: PROGRAM, data: record};
    const name = key === pumpAt('pumpusdc') ? 'pumpusdc' : ['baseVault', 'quoteVault']
      .map(of => `pumpusdc.${of}`).find(of => pumpAt(of) === key);
    const data = pumpData(name);
    if (collected && name === 'pumpusdc') data.writeBigUInt64LE(0n, 271);
    if (collected && name === 'pumpusdc.quoteVault') data.writeBigUInt64LE(data.readBigUInt64LE(64) - fees, 64);
    return {owner: account(`pump.${name}`).owner, data};
  };
  const node = {load: async keys => {
    const answer = keys.map(answerTo);
    if (keys.includes(pumpAt('pumpusdc'))) collected = true;
    return answer;
  }};
  const found = await depthsOf(node, PRICE);
  assert.deepEqual(found.map(of => of.depth), [quoteDepth(pump('pumpusdc'), false, pumpVaults('pumpusdc'))]);
});

const dlmmAt = name => fixtures[`dlmm.${name}`].address;
const dlmm = name => ({...account(`dlmm.${name}`), venue: VENUE.meteoraDlmm, bins: account(`dlmm.${name}.bins`)});
/** The pool standing at bin `id`, with an array of that bin's index. */
const standing = (pool, id) => {
  const data = Buffer.from(pool.data);
  const bins = Buffer.from(pool.bins.data);
  data.writeInt32LE(id, 76);
  bins.writeBigInt64LE(BigInt(Math.floor(id / 70)), 8);
  return {...pool, data, bins: {...pool.bins, data: bins}};
};

test('a DLMM pool takes its reserves and the bin array of its active bin, which the client derives', () => {
  for (const name of ['trump', 'jupsol', 'solusdc']) {
    assert.deepEqual(poolAccounts(dlmm(name)),
      [dlmmAt(name), dlmmAt(`${name}.reserveX`), dlmmAt(`${name}.reserveY`), dlmmAt(`${name}.bins`)]);
  }
  // the array of index floor(id / 70), on both sides of zero
  const at = id => activeBin(standing(dlmm('trump'), id).data);
  assert.deepEqual([at(-71), at(-70), at(-1), at(0), at(69), at(70)].map(bin => [bin.index, bin.offset]),
    [[-2n, 69], [-1n, 0], [-1n, 69], [0n, 0], [0n, 69], [1n, 0]]);
});

test('the depth of a DLMM pool is the active bin and its neighbour on the quote side within the array', () => {
  const pool = dlmm('trump');
  const {offset} = activeBin(pool.data);
  const amount = (place, side) => pool.bins.data.readBigUInt64LE(56 + place * 144 + side);
  const depth = (of, first) => quoteDepth(of, first, [of.bins]);
  assert.ok(offset > 0 && offset < 69);
  assert.equal(depth(pool, false), amount(offset, 8) + amount(offset - 1, 8));
  assert.equal(depth(pool, true), amount(offset, 0) + amount(offset + 1, 0));
  // at an end of the array the neighbour is in another one and does not count
  assert.equal(depth(standing(pool, -4 * 70), false), amount(0, 8));
  const request = {priceProgram: PROGRAM, price: PRICE, baseMint: dlmmAt('trump.mintX'), unit: 3, sampling: SAMPLING};
  const written = initPrice({...request, pool});
  assert.equal(written.data[2], VENUE.meteoraDlmm);
  assert.equal(written.data[4], 0);
});

test('limit orders count on their own side, in a pool that takes them', () => {
  const pool = dlmm('trump');
  const {offset} = activeBin(pool.data);
  const plain = [false, true].map(first => quoteDepth(pool, first, [pool.bins]));
  const bins = Buffer.from(pool.bins.data);
  const place = 56 + offset * 144;
  bins.writeBigUInt64LE(5n, place + 112);
  bins.writeBigUInt64LE(7n, place + 128);
  bins[place + 140] = 0;
  const resting = (kind, reward) => {
    const data = Buffer.from(pool.data);
    data[35] = kind;
    data.fill(0, 264, 296);
    data.fill(0, 408, 440);
    data[408] = reward;
    return [false, true].map((first, at) => quoteDepth({...pool, data}, first, [{...pool.bins, data: bins}]) - plain[at]);
  };
  // bids hold the second token
  assert.deepEqual(resting(2, 1), [12n, 0n]);
  assert.deepEqual(resting(0, 0), [12n, 0n]);
  assert.deepEqual(resting(0, 1), [0n, 0n]);
  assert.deepEqual(resting(1, 0), [0n, 0n]);
  bins[place + 140] = 1;
  assert.deepEqual(resting(2, 0), [0n, 12n]);
});

test('no depth is computed from an account that is not the pool\'s', () => {
  const pool = dlmm('trump');
  const array = (change, owner = pool.bins.owner) => {
    const data = Buffer.from(pool.bins.data);
    change(data);
    return () => quoteDepth(pool, false, [{...pool.bins, owner, data}]);
  };
  assert.throws(array(() => {}, PROGRAM), /the bin array is not that of the pool/);
  assert.throws(array(data => { data[0] ^= 1; }), /the bin array/);
  assert.throws(array(data => { data[24] ^= 1; }), /the bin array/);
  assert.throws(array(data => { data[8] ^= 1; }), /not that of the active bin/);
  assert.throws(() => quoteDepth(pool, false, [{...pool.bins, data: pool.bins.data.subarray(1)}]), /the bin array/);
  assert.throws(() => quoteDepth({...pool, owner: PROGRAM}, false, [pool.bins]), /no pool of venue/);
  const usdc = pump('pumpusdc');
  const [base, quote] = pumpVaults('pumpusdc');
  assert.throws(() => quoteDepth(usdc, false, [base, base]), /the second vault/);
  assert.throws(() => quoteDepth(usdc, false, [base, {...quote, owner: PROGRAM}]), /the second vault/);
  // SPL Token knows no longer account, and a CPMM pool names the program of each side
  const extended = Buffer.concat([quote.data, Buffer.from([2])]);
  assert.throws(() => quoteDepth(usdc, false, [base, {...quote, data: extended}]), /the second vault/);
  const near = {...account('pool.near'), venue: VENUE.raydiumCpmm};
  const held = ['vaultCoin', 'vaultPc'].map(of => account(`near.${of}`));
  assert.ok(quoteDepth(near, false, held) > 0n);
  const other = 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb';
  assert.throws(() => quoteDepth(near, false, [held[0], {...held[1], owner: other}]), /the second vault/);
  for (const at of [0, 108]) {
    const data = Buffer.from(quote.data);
    data[at] ^= 1;
    assert.throws(() => quoteDepth(usdc, false, [base, {...quote, data}]), /the second vault/, `${at}`);
  }
});

test('a DLMM pool that moves into another array between two reads is found again, twice at most', async () => {
  const record = Buffer.alloc(304);
  record.set(pack(['u8', 0]), 8);
  record.set(pack(['key', dlmmAt('trump')]), 136);
  record.set([VENUE.meteoraDlmm, 0, 20], 233);
  const pool = dlmm('trump');
  const there = standing(pool, -4 * 70 - 1);
  const other = binArrayAddress(there);
  const run = async (moves, gone) => {
    let reads = 0;
    const node = {load: async keys => keys.map(key => {
      if (key === PRICE) return {owner: PROGRAM, data: record};
      // the pool moves between the discovery and the combined read, `moves` times
      const moved = Math.ceil(reads / 2) <= moves && reads % 2 === 1;
      if (key === dlmmAt('trump')) {
        reads++;
        return moved ? {owner: pool.owner, data: there.data} : {owner: pool.owner, data: pool.data};
      }
      assert.ok(key === pool.bins.address || key === other);
      // with `gone` the array asked for no longer exists once the pool has left it
      return gone && moved ? null : pool.bins;
    })};
    return depthsOf(node, PRICE);
  };
  assert.equal((await run(0)).length, 1);
  assert.equal((await run(2)).length, 1);
  assert.deepEqual(await run(3), []);
  assert.equal((await run(1, true)).length, 1);
});

test('a route is a pool against USDC, or one against wSOL with a wSOL / USDC pool', () => {
  const whirl = name => ({...account(`whirl.${name}`), venue: VENUE.whirlpool});
  const [troll, usdcPump, sol] = [pump('troll'), pump('pumpusdc'), whirl('solusdc')];
  assert.ok(routeAllowed(usdcPump));
  assert.ok(routeAllowed(sol));
  assert.ok(routeAllowed(troll, sol));
  // alone a pool against wSOL has no USDC price, and a hop needs both halves
  assert.ok(!routeAllowed(troll));
  assert.ok(!routeAllowed(usdcPump, sol));
  assert.ok(!routeAllowed(troll, usdcPump));
  // USDC is not priced by way of itself, and two PumpSwap pools have no room together
  assert.ok(!routeAllowed(sol, sol));
  assert.ok(!routeAllowed(troll, {...sol, venue: VENUE.raydiumCpmm, data: account('pool.near').data}));
  assert.ok(!routeAllowed(troll, troll));
});

test('a pool that gives no price says why', () => {
  // the LP mint of this pool is not recorded: one as the program asks it, at the key that the pool names
  const lpData = Buffer.alloc(82);
  lpData[45] = 1;
  const lpMint = {address: poolAccounts(pump('pumpusdc'))[3], owner: 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', data: lpData};
  const usdc = {...pump('pumpusdc'), vaults: pumpVaults('pumpusdc'), lpMint};
  const request = {baseMint: account('pump.pumpusdc.baseMint'), pool: usdc, config: account('pump.config'), unit: 3,
    time: 1_800_000_000, slot: 1};
  const reason = change => {
    const data = Buffer.from(usdc.data);
    change(data);
    return poolPrice({...request, pool: {...usdc, data}}).reason;
  };
  assert.equal(poolPrice(request).reason, null);
  assert.ok(poolPrice(request).price > 0n);
  assert.equal(poolPrice(request).depth, quoteDepth(usdc, false, usdc.vaults));
  assert.match(reason(data => { data.writeBigInt64LE(-(1n << 62n), 245); data.writeBigInt64LE(-1n, 253); }), /below 0/);
  assert.match(poolPrice({...request, pool: {...usdc, data: usdc.data.subarray(0, 286)}}).reason, /no pool of venue/);
  assert.match(poolPrice({...request, config: undefined}).reason, /configuration/);
  const stopped = Buffer.from(request.config.data);
  stopped[56] |= 8;
  assert.match(poolPrice({...request, config: {...request.config, data: stopped}}).reason, /stopped/);
  const delegated = Buffer.alloc(170);
  request.baseMint.data.copy(delegated, 0, 0, 82);
  delegated[165] = 1;
  delegated.writeUInt16LE(12, 166);
  const mint = {...request.baseMint, owner: 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', data: delegated};
  assert.match(poolPrice({...request, baseMint: mint}).reason, /permanent delegate/);
  assert.match(poolPrice({...request, unit: 19}).reason, /unit|range/);
  assert.match(poolPrice({...request, pool: {...usdc, lpMint: undefined}}).reason, /LP mint/);
});

test('a CLMM pool takes its vaults, is read from its own root and gives its depth from its active liquidity', () => {
  const pool = {...account('clmm.solusdc'), venue: VENUE.raydiumClmm};
  const at = name => fixtures[`clmm.solusdc${name}`].address;
  assert.deepEqual(poolAccounts(pool), [at(''), at('.vault0'), at('.vault1'), null]);
  const wide = from => pool.data.readBigUInt64LE(from) + (pool.data.readBigUInt64LE(from + 8) << 64n);
  assert.equal(quoteDepth(pool, false, []), (wide(237) * wide(253)) >> 64n);
  const vaults = [0, 1].map(side => account(`clmm.solusdc.vault${side}`));
  const request = {baseMint: account('clmm.solusdc.mint0'), pool: {...pool, vaults}, unit: 3, time: 1_800_000_000, slot: 1};
  assert.match(poolPrice({...request, pool}).reason, /not every account/);
  const found = poolPrice(request);
  assert.equal(found.reason, null);
  assert.equal(found.depth, quoteDepth(pool, false, []));
  const stopped = Buffer.from(pool.data);
  stopped[389] |= 16;
  assert.match(poolPrice({...request, pool: {...request.pool, data: stopped}}).reason, /closed/);
  // the first bytes are a CPMM pool's: the owner says which it is
  assert.match(poolPrice({...request, pool: {...request.pool, owner: PROGRAM}}).reason, /no pool of venue/);
});

test('a DAMM v2 pool is priced from its stored root inside its range and gives what can be sold out of its range as its depth', () => {
  const pool = {...account('dammv2.cred'), venue: VENUE.meteoraDamm};
  const at = name => fixtures[`dammv2.cred${name}`].address;
  assert.deepEqual(poolAccounts(pool), [at(''), at('.vaultA'), at('.vaultB'), null]);
  const wide = from => pool.data.readBigUInt64LE(from) + (pool.data.readBigUInt64LE(from + 8) << 64n);
  assert.equal(quoteAmount(pool, false, []), wide(360) * (wide(456) - wide(424)) >> 128n);
  assert.equal(quoteDepth(pool, false, []), rangeFigures(pool.data)[1]);
  const vaults = ['.vaultA', '.vaultB'].map(side => account(`dammv2.cred${side}`));
  const request = {baseMint: account('dammv2.cred.mintA'), pool: {...pool, vaults}, unit: 3, time: 1_800_000_000,
    slot: 460_000_000};
  assert.match(poolPrice({...request, pool}).reason, /not every account/);
  const found = poolPrice(request);
  assert.equal(found.reason, null);
  assert.equal(found.depth, quoteDepth(pool, false, []));
  for (const some of [[], vaults.slice(0, 1), [...vaults, vaults[0]]]) {
    assert.match(poolPrice({...request, pool: {...request.pool, vaults: some}}).reason, /two vaults|second vault/);
  }
  const changed = change => {
    const data = Buffer.from(pool.data);
    change(data);
    return poolPrice({...request, pool: {...request.pool, data}}).reason;
  };
  assert.match(changed(data => { data[481] = 1; }), /closed/);
  assert.match(changed(data => { data[484] = 3; }), /not read/);
  assert.match(changed(data => { data.copy(data, 424, 456, 472); }), /end of the pool's range/);
  assert.match(changed(data => { data.writeBigUInt64LE(0n, 680); }), /empty/);
  assert.match(poolPrice({...request, slot: 1}).reason, /not open/);
  // the first bytes are a PumpSwap pool's: the owner says which it is
  assert.match(poolPrice({...request, pool: {...request.pool, owner: PROGRAM}}).reason, /no pool of venue/);
});

// `getAmountAFromLiquidityDeltaForConcentratedLiquidity` and `getAmountBFromLiquidityDeltaForConcentratedLiquidity` of
// MeteoraAg/damm-v2-sdk (`src/math/liquidity/concentratedLiquidity.ts`), rounded down.
const sdkAmountA = (lower, upper, liquidity) => liquidity * (upper - lower) / (lower * upper);
const sdkAmountB = (lower, upper, liquidity) => liquidity * (upper - lower) >> 128n;

test('what can be sold out of a DAMM v2 range is what Meteora\'s SDK calculates, and every vault pool needs both', () => {
  const max = (1n << 128n) - 1n;
  for (const name of ['met', 'pearl', 'cred', 'sol', 'edge']) {
    const {data} = account(`dammv2.${name}`);
    const wide = from => data.readBigUInt64LE(from) + (data.readBigUInt64LE(from + 8) << 64n);
    const [root, low, high] = [wide(456), wide(424), wide(440)];
    for (const [liquidity, from, to] of [[wide(360), low, high], [wide(360), root - 1n, high], [wide(360), low, root + 1n],
      [max, root - 1n, high], [max, root - 2n, high], [max, 0n, max]]) {
      const changed = Buffer.from(data);
      for (const [at, value] of [[360, liquidity], [424, from], [440, to]]) {
        changed.writeBigUInt64LE(value & ((1n << 64n) - 1n), at);
        changed.writeBigUInt64LE(value >> 64n, at + 8);
      }
      const amounts = [sdkAmountA(root, to, liquidity), sdkAmountB(from, root, liquidity)];
      assert.deepEqual(rangeAmounts(changed), amounts, name);
      const figures = rangeFigures(changed);
      assert.ok(figures.every((figure, side) => figure <= amounts[side]), name);
      assert.equal(figures.every(figure => figure > 0n), amounts.every(amount => amount > 0n), name);
    }
  }
  const {data} = account('dammv2.edge');
  assert.equal(rangeAmounts(data)[1], 0n);
});

const dammAt = fields => {
  const data = Buffer.alloc(1112);
  for (const [at, size, value] of fields) for (let i = 0; i < size; i++) data[at + i] = Number(BigInt(value) >> BigInt(8 * i) & 255n);
  return {venue: VENUE.meteoraDamm, data};
};
const at = (time, slot = 0n) => ({time, slot});

test('the DAMM v2 swap fee follows its schedule, its volatility and the most of its version', () => {
  // linear by time: 100 bps at the start, 10 less every 60 seconds, six times
  const linear = [[8, 8, 10_000_000n], [16, 1, 0], [22, 2, 6], [24, 8, 60], [32, 8, 1_000_000n], [472, 8, 1000], [480, 1, 1]];
  assert.deepEqual([999n, 1000n, 1059n, 1060n, 1360n, 9999n].map(time => swapFee(dammAt(linear), at(time))), [40, 100, 100, 90, 40, 40]);
  // the same by slot
  assert.equal(swapFee(dammAt([...linear.slice(0, -1), [480, 1, 0]]), at(0n, 1120n)), 80);
  // exponential: half is left after each period
  const halving = [[8, 8, 10_000_000n], [16, 1, 1], [22, 2, 3], [24, 8, 10], [32, 8, 5000], [480, 1, 1]];
  assert.deepEqual([0n, 10n, 20n, 30n, 90n].map(time => swapFee(dammAt(halving), at(time))), [100, 50, 25, 12.5, 12.5]);
  // by the price: one step for every 100 bps that the root has risen, the least once the schedule has expired
  const rising = [[8, 8, 10_000_000n], [16, 1, 3], [22, 2, 5], [24, 4, 100], [28, 4, 1000], [32, 8, 1_000_000n], [152, 16, 1n << 64n],
    [480, 1, 1]];
  const root = times => [456, 16, (1n << 64n) * times / 100n];
  assert.deepEqual([99n, 102n, 104n, 200n].map(r => swapFee(dammAt([...rising, root(r)]), at(5n))), [100, 90, 70, 50]);
  assert.equal(swapFee(dammAt([...rising, root(99n)]), at(1001n)), 50);
  // the volatility term, rounded up, and the most of each fee version
  const moving = [[8, 8, 2_500_000n], [56, 1, 1], [68, 4, 956], [72, 2, 1], [120, 16, 440_000]];
  assert.equal(swapFee(dammAt(moving), at(0n)), (2_500_000 + Math.ceil(956 * 440_000 ** 2 / 1e11)) / 1e5);
  assert.deepEqual([0, 1].map(version => swapFee(dammAt([[8, 8, 990_000_000n], [486, 1, version]]), at(0n))), [5000, 9900]);
  assert.equal(swapFee({venue: VENUE.raydiumV4, data: Buffer.alloc(752)}, at(0n)), null);
});

test('the recorded DAMM v2 pools give a swap fee', () => {
  const recorded = JSON.parse(readFileSync(new URL('../harness/fixtures/price_accounts.json', import.meta.url)));
  const fee = name => swapFee({venue: VENUE.meteoraDamm, data: Buffer.from(recorded[`dammv2.${name}`].data, 'hex')},
    at(1_767_000_000n, 500_000_000n));
  assert.deepEqual(['load', 'cred', 'edge'].map(fee), [150, 50, 4]);
});

test('a collateral other than the quote of the cluster\'s build gives no price and starts no account', () => {
  const lpData = Buffer.alloc(82);
  lpData[45] = 1;
  const lpMint = {address: poolAccounts(pump('pumpusdc'))[3], owner: 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', data: lpData};
  const usdc = {...pump('pumpusdc'), vaults: pumpVaults('pumpusdc'), lpMint};
  const request = {baseMint: account('pump.pumpusdc.baseMint'), pool: usdc, config: account('pump.config'), unit: 3,
    time: 1_800_000_000, slot: 1};
  // left out and the cluster's own quote: the price as without it
  assert.deepEqual(poolPrice({...request, collateral: QUOTE_MINTS.usdc}), poolPrice(request));
  assert.equal(poolPrice(request).reason, null);
  assert.match(poolPrice({...request, collateral: QUOTE_MINTS.wsol}).reason, /collateral/);
  const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5,
    confCapBps: 500};
  const start = {priceProgram: PROGRAM, price: PRICE, pool: near, baseMint: fixtures['near.mintCoin'].address, unit: 0, sampling};
  assert.equal(initPrice({...start, collateral: QUOTE_MINTS.usdc}).data.length, initPrice(start).data.length);
  assert.throws(() => initPrice({...start, collateral: QUOTE_MINTS.wsol}), /collateral/);
});
