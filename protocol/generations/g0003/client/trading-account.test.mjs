// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import test from 'node:test';
import {decodeBase58, encodeBase58} from '../../../../client/lib/solana.mjs';
import {SYSTEM_PROGRAM} from './addresses.mjs';
import {loadSuite} from './fixtures/load.mjs';
import {closeMarket, startWindDown} from './instructions/liquidation.mjs';
import {createTradingAccount, depositCollateral, seededAddress, tradingAddress, withdrawCollateral} from './instructions/trading-account.mjs';

const {identities: ids, vectors} = loadSuite('liquidation');
const c = {core: ids.core, dex: ids.dex, vault: ids.vault, quoteMint: ids.quoteMint, tokenProgram: ids.tokenProgram, market: ids.pool};
/** The harness derives its wallets and their token accounts from a label, and every portfolio from this seed. */
const named = label => createHash('sha256').update(`perpup g0003 curve case: ${label}`).digest();
const HARNESS_SEED = 'perpup-1';
const owner = named('quinn');
const [quinn, quote] = [owner, named('quote account of quinn')].map(encodeBase58);
const metas = ({keys}) => keys.map(({pubkey, isSigner, isWritable}) => `${pubkey}${isSigner ? ' S' : ''}${isWritable ? ' W' : ''}`);

test('an account with a seed of its own is where the harness and the recorded takeovers have it', () => {
  const recorded = vectors.flatMap(({instructions}) => instructions).filter(({programId, data}) => programId === ids.core && data[0] === 12 && data[1] === 1);
  // A takeover names the receiver's portfolio directly before its signing owner.
  const pairs = new Set(recorded.map(({keys}) => { const at = keys.findIndex(({isSigner}) => isSigner); return `${keys[at].pubkey} ${keys[at - 1].pubkey}`; }));
  assert.ok(pairs.size > 0);
  for (const pair of pairs) { const [wallet, portfolio] = pair.split(' '); assert.equal(seededAddress(HARNESS_SEED, wallet, ids.core).portfolio, portfolio); }
});

test('the seed of a market is the start of its curve address, and any other seed has at most 32 bytes', () => {
  assert.deepEqual(tradingAddress(ids.pool, quinn, ids.core), seededAddress(ids.pool.slice(0, 32), quinn, ids.core)); // any address stands for the curve
  assert.notEqual(seededAddress('a', quinn, ids.core).portfolio, seededAddress('b', quinn, ids.core).portfolio);
  for (const seed of ['', 'x'.repeat(33), 'ä'.repeat(17), 5]) assert.throws(() => seededAddress(seed, quinn, ids.core), TypeError);
});

test('an account with a seed of its own is created with CreateAccountWithSeed and Core 5, as the harness sends them', () => {
  const {portfolio} = seededAddress(HARNESS_SEED, quinn, ids.core);
  const made = createTradingAccount(c, {seed: HARNESS_SEED, trader: quinn, rent: 5_608_320n});
  const [create, init] = made.instructions;
  assert.deepEqual([made.portfolio, made.instructions.length], [portfolio, 2]);
  assert.equal(create.programId, SYSTEM_PROGRAM);
  assert.deepEqual(metas(create), [`${quinn} S W`, `${portfolio} W`]);
  assert.equal(create.data.toString('hex'), Buffer.concat([Buffer.from('03000000', 'hex'), owner, Buffer.from('0800000000000000', 'hex'), Buffer.from(HARNESS_SEED),
    Buffer.from('8093550000000000', 'hex'), Buffer.from('d003000000000000', 'hex'), decodeBase58(ids.core, 32)]).toString('hex'));
  assert.deepEqual([init.programId, init.data.toString('hex'), metas(init)], [ids.core, '05', [`${ids.dex} W`, `${portfolio} W`, `${quinn} S`]]);
});

test('collateral goes in with Core 6 and out with Core 7, with the markets of open positions behind', () => {
  const {portfolio} = seededAddress(HARNESS_SEED, quinn, ids.core);
  const accounts = [`${ids.dex} W`, `${portfolio} W`, `${quinn} S`, `${quote} W`, ids.quoteMint, `${ids.vault} W`, ids.tokenProgram];
  const paidIn = depositCollateral(c, {portfolio, trader: quinn, tokenAccount: quote, amount: 15_000_000n});
  assert.deepEqual([paidIn.data.toString('hex'), metas(paidIn)], ['06c0e1e40000000000', accounts]);
  const paidOut = withdrawCollateral(c, {portfolio, trader: quinn, tokenAccount: quote, amount: 1n, markets: [ids.pool]});
  assert.deepEqual([paidOut.data.toString('hex'), metas(paidOut)], ['070100000000000000', [...accounts, ids.pool]]);
});

test('anyone starts a wind-down with Core 14 and closes an empty resolved market with Core 19', () => {
  const start = startWindDown(c, quinn);
  assert.deepEqual([start.programId, start.data.toString('hex'), metas(start)], [ids.core, '0e', [`${c.market} W`, `${quinn} S`]]);
  const close = closeMarket(c, {caller: quinn, to: quinn});
  assert.deepEqual([close.data.toString('hex'), metas(close)], ['13', [`${c.market} W`, `${quinn} S`, `${quinn} W`]]);
});
