// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The client against `fixtures/lean.json`, which Lean writes from upstream's own definitions, and against
// `fixtures/accounts.json`, which the harness writes from what the pinned programs stored and accepted.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {encodeBase58} from '../../../../client/lib/solana.mjs';
import * as adapterAccounts from './adapter-accounts.mjs';
import {oracleAuthorityAddress, vaultAddress} from './addresses.mjs';
import * as coreAccounts from './core-accounts.mjs';
import {ADAPTER_OP, initAdapter, recordPrice, refreshMarket} from './instructions/adapter.mjs';
import * as core from './instructions/core.mjs';
import * as tokenAccounts from './token-accounts.mjs';

const fixture = name => JSON.parse(readFileSync(new URL(`fixtures/${name}.json`, import.meta.url), 'utf8'));
const lean = fixture('lean');
const recorded = fixture('accounts');
const layouts = {...coreAccounts.LAYOUTS, ...adapterAccounts.LAYOUTS, ...tokenAccounts.LAYOUTS};
const numbers = group => Object.fromEntries(Object.entries(lean.constants[group]).map(([name, value]) => [name, Number(value)]));
const text = record => Object.fromEntries(Object.entries(record).map(([name, value]) => [name, String(value)]));

test('every field of every account lies where Lean says it lies', () => {
  assert.deepEqual(Object.keys(layouts).sort(), Object.keys(lean.layouts).sort());
  for (const [record, layout] of Object.entries(layouts)) assert.deepEqual(layout, lean.layouts[record].fields, record);
});

test('sizes, markers and constants are those Lean reads from upstream', () => {
  const {MAGIC, SIZE, STATUS, SIDE, LEG_COUNT} = coreAccounts;
  const size = record => lean.layouts[record].size;
  assert.deepEqual(SIZE, {dex: size('dex'), market: size('market'), portfolio: Number(lean.constants.portfolio.accountSize),
    portfolioHeader: size('portfolio'), leg: size('leg')});
  assert.deepEqual([MAGIC.dex, MAGIC.market, MAGIC.portfolio], [lean.layouts.dex.marker, lean.layouts.market.marker, lean.layouts.portfolio.marker]);
  const c = numbers('core');
  assert.equal(MAGIC.closed, c.MAGIC_CLOSED);
  assert.equal(LEG_COUNT, c.MAX_LEGS);
  assert.deepEqual(STATUS, {active: c.STATUS_ACTIVE, windDown: c.STATUS_WINDDOWN, resolved: c.STATUS_RESOLVED, tombstoned: c.STATUS_TOMBSTONED});
  assert.deepEqual(SIDE, {none: c.SIDE_FLAT, long: c.SIDE_LONG, short: c.SIDE_SHORT});
  assert.deepEqual(core.OP, numbers('operations'));

  const a = numbers('adapter');
  assert.deepEqual([adapterAccounts.ADAPTER_SIZE, adapterAccounts.ADAPTER_MAGIC], [size('adapter'), lean.layouts.adapter.marker]);
  assert.deepEqual(adapterAccounts.FEED, {custom: a.FEED_CUSTOM, pythV2: a.FEED_PYTH_V2, chainlink: a.FEED_CHAINLINK, switchboard: a.FEED_SWITCHBOARD});
  assert.deepEqual(adapterAccounts.FLAG, {hasQuote: a.FLAG_HAS_QUOTE, pinFeedId: a.FLAG_PIN_FID, pinQuoteFeedId: a.FLAG_PIN_QFID, hybrid: a.FLAG_HYBRID_AH});
  const operations = numbers('adapterOperations');
  assert.deepEqual(ADAPTER_OP, Object.fromEntries(Object.keys(ADAPTER_OP).map(name => [name, operations[`OP_${name.toUpperCase()}`]])));
  assert.deepEqual(tokenAccounts.SIZE, {tokenAccount: size('tokenAccount'), mint: size('mint')});
});

test('the accounts that the programs wrote read as what was sent to them', () => {
  const {keys} = recorded;
  const account = name => ({owner: recorded.accounts[name].owner, data: Buffer.from(recorded.accounts[name].data, 'hex')});
  const expected = name => recorded.accounts[name].expected;

  assert.deepEqual(text(coreAccounts.readDex(account('dex'), keys.core)), expected('dex'));
  for (const name of ['marketCreated', 'marketPriced']) {
    const {state, ...market} = coreAccounts.readMarket(account(name), keys.core);
    assert.equal(state, 'active', name);
    assert.deepEqual(text(market), expected(name), name);
  }
  const {legs, ...portfolio} = coreAccounts.readPortfolio(account('portfolioOpen'), keys.core);
  assert.deepEqual(text(portfolio), expected('portfolioOpen'));
  assert.deepEqual(legs.map(text), [{place: '0', ...expected('positionOpen')}]);
  assert.deepEqual(text(adapterAccounts.readAdapter(account('adapterPriced'), keys.adapterProgram)), expected('adapterPriced'));
  assert.deepEqual(text(tokenAccounts.readTokenAccount(account('vault'))), expected('vault'));
  assert.deepEqual(text(tokenAccounts.readMint(account('mint'))), expected('mint'));
});

test('an account of another program, size or marker is none', () => {
  const data = Buffer.from(recorded.accounts.marketPriced.data, 'hex');
  const {core: owner, adapterProgram} = recorded.keys;
  assert.deepEqual(coreAccounts.readMarket({owner: adapterProgram, data}, owner), {state: 'gone'});
  assert.deepEqual(coreAccounts.readMarket({owner, data: data.subarray(1)}, owner), {state: 'malformed'});
  assert.equal(coreAccounts.readDex({owner, data}, owner), null);
  assert.equal(coreAccounts.readPortfolio({owner, data}, owner), null);
  assert.equal(adapterAccounts.readAdapter({owner: adapterProgram, data}, adapterProgram), null);
});

test('the searched addresses are the ones the programs used', () => {
  const {keys} = recorded;
  assert.equal(vaultAddress(keys.core, keys.dex), keys.vault);
  assert.equal(oracleAuthorityAddress(keys.adapterProgram, keys.adapter), keys.oracleAuthority);
});

const key = hex => encodeBase58(Buffer.from(hex, 'hex'));

/** The arguments of a call as the builders take them. */
function argumentsOf(args) {
  const value = (name, raw) => {
    if (name === 'orders') return raw.map(order => ({...order, quantity: BigInt(order.quantity), price: BigInt(order.price)}));
    if (name === 'quantities') return raw.map(BigInt);
    if (typeof raw !== 'string') return raw;
    if (raw.length === 64) return key(raw);
    return ['allowFreeze', 'hasQuote', 'feedType', 'quoteFeedType', 'hybrid', 'format', 'place'].includes(name) ? Number(raw) : BigInt(raw);
  };
  return Object.fromEntries(Object.entries(args).map(([name, raw]) => [name, value(name, raw)]));
}

/** The request of each call, by the names of the accounts that the harness used. */
function requests(k) {
  const base = {core: k.core, dex: k.dex, mint: k.mint, vault: k.vault};
  const adapter = {adapterProgram: k.adapterProgram, adapter: k.adapter, authority: k.oracleAuthority, core: k.core, market: k.firstMarket};
  const money = {...base, market: k.firstMarket, portfolio: k.portfolioA, payer: k.ownerA, source: k.tokenA};
  const out = authority => ({...base, market: k.firstMarket, authority, destination: k.tokenA});
  const walk = (portfolio, market) => ({...base, portfolio, markets: [market]});
  const pair = (buyer, buyerOwner, markets) => args => ({...base, buyer, seller: k.portfolioB, buyerOwner, sellerOwner: k.ownerB,
    orders: args.orders.map((order, i) => ({...order, market: markets[i]}))});
  const price = {core: k.core, market: k.secondMarket, oracle: k.oracle};
  const market = address => ({core: k.core, market: address});
  return {
    initDex: {...base, payer: k.payer},
    createFirstMarket: args => ({...base, market: k.firstMarket, oracle: k.oracleAuthority, terms: args}),
    createSecondMarket: args => ({...base, market: k.secondMarket, oracle: k.oracle, terms: args}),
    adapterInit: args => ({...adapter, feed: k.baseFeed, quoteFeed: k.quoteFeed, args}),
    recordBase: {...adapter, feed: k.baseFeed}, recordQuote: {...adapter, feed: k.quoteFeed}, crank: adapter,
    ...Object.fromEntries(lean.calls.filter(c => c.call === 'updateOracle').map(c => [c.name, args => ({...price, price: args.amount})])),
    initPortfolio: {...base, portfolio: k.portfolioA, owner: k.ownerA},
    depositLarge: money,
    depositSmall: {...money, portfolio: k.portfolioC, payer: k.ownerC, source: k.tokenC},
    openFirst: pair(k.portfolioA, k.ownerA, [k.firstMarket]),
    openSecond: pair(k.portfolioC, k.ownerC, [k.firstMarket, k.secondMarket]),
    depositInsurance: money, depositBuffer: money,
    withdrawInsurance: out(k.insurance), withdrawBuffer: out(k.buffer), claimReward: out(k.reward),
    withdrawCollateral: {...base, portfolio: k.portfolioA, owner: k.ownerA, destination: k.tokenA, markets: [k.firstMarket]},
    refresh: walk(k.portfolioA, k.firstMarket),
    setMatcher: {core: k.core, portfolio: k.portfolioA, owner: k.ownerA, context: k.feedProgram},
    takeover: args => ({...base, loser: k.portfolioE, taker: k.portfolioD, takerOwner: k.ownerD,
      markets: [{market: k.secondMarket, quantity: args.quantities[0]}]}),
    liquidate: walk(k.portfolioC, k.secondMarket),
    startWindDown: market(k.firstMarket),
    clearPosition: {...market(k.secondMarket), portfolio: k.portfolioB},
    resolve: market(k.secondMarket),
    claimResolved: {...market(k.secondMarket), portfolio: k.portfolioB},
    closePortfolio: {core: k.core, portfolio: k.portfolioF, owner: k.ownerF},
    closeMarket: {...market(k.secondMarket), rentTo: k.rent},
  };
}

const builders = {...core, adapterInit: initAdapter, adapterRecord: recordPrice, adapterCrank: refreshMarket};

test('every instruction has the bytes Lean wrote and the accounts the program accepted', () => {
  const table = requests(recorded.keys);
  assert.deepEqual(Object.keys(table).sort(), lean.calls.map(call => call.name).sort());
  for (const {name, call, args, data} of lean.calls) {
    const values = argumentsOf(args);
    const request = typeof table[name] === 'function' ? table[name](values) : {...values, ...table[name]};
    const built = builders[call](request);
    assert.equal(built.data.toString('hex'), data, `${name}: data`);
    assert.deepEqual(built.keys, recorded.calls[name], `${name}: accounts`);
    const program = call.startsWith('adapter') ? recorded.keys.adapterProgram : recorded.keys.core;
    assert.equal(built.programId, program, `${name}: program`);
  }
  const built = Object.keys(core).filter(name => typeof core[name] === 'function').sort();
  const written = [...new Set(lean.calls.map(c => c.call).filter(call => !call.startsWith('adapter')))].sort();
  assert.deepEqual(built, written, 'every builder is checked');
});
