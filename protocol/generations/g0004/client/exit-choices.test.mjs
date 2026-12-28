// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the client may say and ask to be signed: rent that adds up, one request and never a guess, no figure or advice
// from a refresh that failed, reads that a node answers, and an execution only when it can happen.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {blockers} from './blockers.mjs';
import {nodeOf} from './exit-cli.mjs';
import {PORTFOLIO, SITE, address, coin, connection, portfolio, rentAt} from './exit-fixtures.mjs';
import {LAYOUTS} from './core-accounts.mjs';
import {exitInstructions, transaction} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {fundingOf, rentTerms} from './rent.mjs';
import {chooseRequest, refuseOther} from './requests.mjs';

const WALLET = address(40);
const rent = rate => ({rent: async size => BigInt(await rentAt(rate)(size))});
const funded = async (node, accounts, maxRent) => fundingOf(node, await rentTerms(node), accounts, maxRent);

test('the funding that the packet encodes is the one that the node names, at the usual rate', async () => {
  const accounts = [{for: 'request', size: 208}, {for: 'lot', size: 104}];
  assert.deepEqual((await funded(rent(2_575n), accounts)).map(f => f.lamports), [865_200n, 597_400n]);
  // One rate for the first byte and another for the rest: the slope would fund many times what is named.
  const bent = {rent: async size => (size === 1 ? 129n * 5_080n : (128n + BigInt(size)) * 2_575n)};
  await assert.rejects(funded(bent, accounts), /does not add up/);
  // A packet that names more than the node does, whatever the terms were.
  await assert.rejects(funded(rent(2_575n), [{for: 'request', size: 208, lamports: 2_338_560n}]), /does not add up/);
});

test('a rate above the usual one is accepted only by naming the amount, which holds at any rate', async () => {
  const accounts = [{for: 'request', size: 208}];
  await assert.rejects(funded(rent(6_960n), accounts), /--max-rent 2338560/);
  await assert.rejects(funded(rent(6_960n), accounts, 2_338_559n), /--max-rent/);
  assert.equal((await funded(rent(6_960n), accounts, 2_338_560n))[0].lamports, 2_338_560n);
  await assert.rejects(funded(rent(2_575n), accounts, 1n), /--max-rent 865200/);
});

test('a token account that the command has to create is part of the funding', async () => {
  const node = nodeOf(connection(coin(WALLET)));
  const {funding, instructions} = await transaction(SITE, node, WALLET, 'withdraw', {portfolio: PORTFOLIO, amount: 1n});
  assert.deepEqual([funding.length, funding[0].lamports, instructions.length], [1, 586_000n, 2]);
});

test('one request is chosen, several need their number, and no account option is dropped', () => {
  const two = [{nonce: 0, state: 0}, {nonce: 1, state: 0}, {nonce: 2, state: 3}];
  assert.throws(() => chooseRequest(two, 0), /--nonce \(0, 1\)/);
  assert.equal(chooseRequest(two, 0, 1), two[1]);
  assert.equal(chooseRequest(two, 3), two[2]);
  assert.throws(() => chooseRequest(two, 0, 2), /no such request/);
  const record = {quoteAccount: address(1), shareAccount: address(2)};
  refuseOther('execute', {userQuote: address(1)}, record);
  assert.throws(() => refuseOther('execute', {userQuote: address(3)}, record), /--quote-account/);
  assert.throws(() => refuseOther('cancel', {userShares: address(3)}, record, 'userQuote'), /--share-account/);
});

/** A portfolio with one long in `market`, which is active. */
function long(owner, market, marketId = 1n) {
  const account = portfolio(owner);
  const at = 136;
  account.data.writeUInt8(1, at);
  account.data.writeUInt8(1, at + 1);
  account.data.writeBigUInt64LE(marketId, at + 8);
  Buffer.alloc(32, market).copy(account.data, at + 16);
  return account;
}

function activeMarket() {
  const data = Buffer.alloc(456);
  data.writeUInt32LE(0x50544b4d, 0);
  data.writeBigUInt64LE(1n, 8);
  data.writeBigUInt64LE(100n, LAYOUTS.market.maxStaleness[1]);
  return {owner: SITE.core, data};
}

for (const [what, refusal, command] of [['a fee error', 'InsufficientFundsForFee', /could not be simulated/],
  ['a stale price', {InstructionError: [1, {Custom: 106}]}, /could not be simulated \(106\)/]]) {
  test(`${what} says nothing about the position or the money`, async () => {
    const accounts = coin(WALLET);
    accounts.set(PORTFOLIO, long(WALLET, 50));
    accounts.set(address(50), activeMarket());
    const fake = connection(accounts, {simulate: () => refusal});
    fake.getProgramAccounts = async program => (program === SITE.core ? [{pubkey: PORTFOLIO, account: accounts.get(PORTFOLIO)}] : []);
    const rows = await holdings(SITE, nodeOf(fake), WALLET);
    assert.deepEqual(rows.map(row => [row.holding, row.amount === null || row.holding === 'position', row.send]),
      [['free trading money', true, null], ['position', true, null]]);
    for (const row of rows) assert.match(row.waits.reason, command);
  });
}

test('liquidate is named only when its simulation passes', async () => {
  const accounts = coin(WALLET);
  accounts.set(PORTFOLIO, long(WALLET, 50));
  accounts.set(address(50), activeMarket());
  for (const [second, send] of [[null, 'liquidate'], [{InstructionError: [1, {Custom: 116}]}, null]]) {
    let asked = 0;
    const fake = connection(accounts, {simulate: () => (asked++ ? second : {InstructionError: [1, {Custom: 107}]})});
    fake.getProgramAccounts = async program => (program === SITE.core ? [{pubkey: PORTFOLIO, account: accounts.get(PORTFOLIO)}] : []);
    const rows = await holdings(SITE, nodeOf(fake), WALLET);
    assert.equal(rows.find(row => row.holding === 'position').send, send);
  }
});

test('a DEX with more portfolios than one read takes is searched whole, by market address and number', async () => {
  const accounts = new Map();
  const listed = Array.from({length: 101}, (_, i) => ({pubkey: address(100 + i)}));
  listed.forEach((entry, i) => accounts.set(entry.pubkey, entry.account = long(WALLET, 50, i === 100 ? 1n : 2n)));
  accounts.set(address(50), activeMarket());
  const fake = connection(accounts);
  const read = fake.getMultipleAccounts;
  fake.getMultipleAccounts = async keys => {
    assert.ok(keys.length <= 100, `${keys.length} accounts in one read`);
    return read(keys);
  };
  fake.getProgramAccounts = async () => listed;
  const pool = {market: address(50), found: {state: 'windDown', marketId: 1n}, portfolio: address(99)};
  assert.deepEqual(await blockers(SITE, nodeOf(fake), WALLET, pool), [{portfolio: listed[100].pubkey, command: 'clear'}]);
});

test('a missing curve, DEX or pool stops the run and says what is missing', async () => {
  const stops = async (change, why) => {
    const accounts = coin(WALLET);
    change(accounts);
    await assert.rejects(exitInstructions(SITE, nodeOf(connection(accounts)), WALLET, 'execute'), why);
  };
  await stops(accounts => accounts.clear(), /no curve of this mint, these terms and this epoch/);
  await stops(accounts => accounts.delete(SITE.dex), /no account at the dex address/);
  await stops(accounts => { accounts.values().next().value.data[8] = 2; }, /no pool/);
});
