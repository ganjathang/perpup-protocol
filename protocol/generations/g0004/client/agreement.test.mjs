// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The client against `fixtures/lean.json`, which Lean writes from upstream's own definitions, and against
// `fixtures/accounts.json`, which the harness writes from what the pinned programs stored and accepted.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {encodeBase58} from '../../../../client/lib/solana.mjs';
import {unpack} from './bytes.mjs';
import * as adapterAccounts from './adapter-accounts.mjs';
import {INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, TOKEN_PROGRAM, oracleAuthorityAddress, vaultAddress} from './addresses.mjs';
import * as coreAccounts from './core-accounts.mjs';
import {ADAPTER_OP, initAdapter, recordPrice, refreshMarket} from './instructions/adapter.mjs';
import * as core from './instructions/core.mjs';
import * as tokenAccounts from './token-accounts.mjs';

const fixture = name => JSON.parse(readFileSync(new URL(`fixtures/${name}.json`, import.meta.url), 'utf8'));
const lean = fixture('lean');
const recorded = fixture('accounts');
// What upstream's own decoders read from the recorded records, and from the two patterns of `Decode.lean`.
const decoded = fixture('decoded');
const bytes = of => Buffer.from(Array.from({length: 1024}, (_, i) => of(i)));
const PATTERNS = {low: bytes(i => i % 256), high: bytes(i => Math.floor(i / 256) + 1)};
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

/** A decoded value as text: keys come from Lean as hex and are read here as base58. */
const shown = record => Object.fromEntries(Object.entries(record)
  .map(([name, value]) => [name, value.length === 64 ? key(value) : value]));

/** What a snapshot must read as: from upstream's decoder, or for the Token program's accounts from what was sent. */
const expected = name => (decoded[name] ? shown(decoded[name]) : recorded.accounts[name].expected);

/** Every field of the table, read where the table says. */
const readAt = (layout, data, at = 0) =>
  Object.fromEntries(Object.entries(layout).map(([name, [type, offset]]) => [name, String(unpack(type, data, at + offset))]));

const snapshots = Object.entries(recorded.accounts).map(([name, s]) =>
  ({name, record: s.record, at: s.at, data: Buffer.from(s.data, 'hex')}));
const patterns = Object.keys(decoded).map(name => [name, ...name.split('.')]).filter(([, kind]) => kind in PATTERNS)
  .map(([name, kind, record]) => ({name, record, at: 0, data: PATTERNS[kind]}));
const reads = (layout, {name, data, at}) => {
  const values = readAt(layout, data, at);
  return Object.entries(expected(name)).every(([field, value]) => values[field] === value)
    && Object.keys(values).length === Object.keys(expected(name)).length;
};

test('every table reads every recorded account and the pattern as upstream and the sent values say', () => {
  for (const snapshot of [...snapshots, ...patterns]) {
    assert.deepEqual(readAt(layouts[snapshot.record], snapshot.data, snapshot.at), expected(snapshot.name), snapshot.name);
  }
});

test('swapping any two neighbouring fields of equal width is noticed', () => {
  for (const [record, layout] of Object.entries(layouts)) {
    const shots = [...snapshots, ...patterns].filter(snapshot => snapshot.record === record);
    const fields = Object.entries(layout).sort((a, b) => a[1][1] - b[1][1]);
    for (const [[first, [type, at]], [second, [other, next]]] of fields.slice(1).map((field, i) => [fields[i], field])) {
      if (type !== other) continue;
      const swapped = {...layout, [first]: [type, next], [second]: [type, at]};
      assert.ok(shots.some(snapshot => !reads(swapped, snapshot)), `${record}: ${first} and ${second}`);
    }
  }
});

test('the client readers give what the tables give', () => {
  const {keys} = recorded;
  const account = name => ({owner: recorded.accounts[name].owner, data: Buffer.from(recorded.accounts[name].data, 'hex')});
  const readers = {
    dex: name => coreAccounts.readDex(account(name), keys.core),
    market: name => {
      const {state, ...market} = coreAccounts.readMarket(account(name), keys.core);
      assert.equal(state, Object.keys(coreAccounts.STATUS)[Number(market.status)], name);
      return market;
    },
    portfolio: name => {
      const {legs, ...portfolio} = coreAccounts.readPortfolio(account(name), keys.core);
      return portfolio;
    },
    leg: name => {
      const {at} = recorded.accounts[name];
      const {legs} = coreAccounts.readPortfolio(account(name), keys.core);
      const {place, ...leg} = legs.find(l => l.place === (at - coreAccounts.SIZE.portfolioHeader) / coreAccounts.SIZE.leg);
      return leg;
    },
    adapter: name => adapterAccounts.readAdapter(account(name), keys.adapterProgram),
    tokenAccount: name => tokenAccounts.readTokenAccount(account(name)),
    mint: name => tokenAccounts.readMint(account(name)),
  };
  for (const {name, record} of snapshots) assert.deepEqual(text(readers[record](name)), expected(name), name);
  const second = recorded.accounts.positionSecond.at;
  assert.ok(second > coreAccounts.SIZE.portfolioHeader, 'a position above the first place');
  assert.notEqual(expected('portfolioMatched').matcherCtx, expected('portfolioOpen').matcherCtx);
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
    if (name === 'orders') {
      return raw.map(order => Object.fromEntries(Object.entries(order)
        .map(([field, v]) => [field, typeof v === 'string' ? BigInt(v) : v])));
    }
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
    closeSome: args => ({...base, buyer: k.portfolioB, seller: k.portfolioA, buyerOwner: k.ownerB, sellerOwner: k.ownerA,
      orders: args.orders.map((order, i) => ({...order, market: [k.firstMarket, k.secondMarket][i]}))}),
    matcherFill: args => ({...base, taker: k.portfolioG, takerOwner: k.ownerG, maker: k.portfolioA, matcher: k.matcher,
      context: k.context, orders: args.orders.map(order => ({...order, market: k.firstMarket}))}),
    depositInsurance: money, depositBuffer: money,
    withdrawInsurance: out(k.insurance), withdrawBuffer: out(k.buffer), claimReward: out(k.reward),
    withdrawCollateral: {...base, portfolio: k.portfolioA, owner: k.ownerA, destination: k.tokenA, markets: [k.firstMarket]},
    refresh: walk(k.portfolioA, k.firstMarket),
    setMatcher: {core: k.core, portfolio: k.portfolioA, owner: k.ownerA, context: k.context},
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

/** The key of each account that Lean names, call by call; `marketN` comes after the fixed ones. */
function namedKeys(k) {
  const vaultKeys = {dex: k.dex, mint: k.mint, vault: k.vault, token: TOKEN_PROGRAM};
  const money = (goal, payer, source) => ({...vaultKeys, goal, payer, source});
  const pot = auth => ({...vaultKeys, mkt: k.firstMarket, auth, dest: k.tokenA});
  const markets = (...list) => Object.fromEntries(list.map((address, i) => [`market${i}`, address]));
  const large = money(k.portfolioA, k.ownerA, k.tokenA);
  const adapter = {adapter: k.adapter, authority: k.oracleAuthority, core: k.core, market: k.firstMarket};
  return {
    initDex: {...vaultKeys, payer: k.payer, sys: SYSTEM_PROGRAM},
    createFirstMarket: {dex: k.dex, market: k.firstMarket, mint: k.mint, oracle: k.oracleAuthority},
    createSecondMarket: {dex: k.dex, market: k.secondMarket, mint: k.mint, oracle: k.oracle},
    adapterInit: {...adapter, feed: k.baseFeed, quoteFeed: k.quoteFeed},
    recordBase: {adapter: k.adapter, feed: k.baseFeed},
    recordQuote: {adapter: k.adapter, feed: k.quoteFeed},
    crank: adapter,
    ...Object.fromEntries(lean.calls.filter(c => c.call === 'updateOracle')
      .map(c => [c.name, {mkt: k.secondMarket, oracle: k.oracle}])),
    initPortfolio: {dex: k.dex, pfl: k.portfolioA, owner: k.ownerA},
    depositLarge: large,
    depositSmall: money(k.portfolioC, k.ownerC, k.tokenC),
    openFirst: {dex: k.dex, buyer: k.portfolioA, seller: k.portfolioB, buyerOwner: k.ownerA, sellerOwner: k.ownerB,
      ...markets(k.firstMarket)},
    openSecond: {dex: k.dex, buyer: k.portfolioC, seller: k.portfolioB, buyerOwner: k.ownerC, sellerOwner: k.ownerB,
      ...markets(k.firstMarket, k.secondMarket)},
    closeSome: {dex: k.dex, buyer: k.portfolioB, seller: k.portfolioA, buyerOwner: k.ownerB, sellerOwner: k.ownerA,
      ...markets(k.firstMarket, k.secondMarket)},
    matcherFill: {dex: k.dex, taker: k.portfolioG, takerOwner: k.ownerG, maker: k.portfolioA, matcher: k.matcher,
      ctx: k.context, instructions: INSTRUCTIONS_SYSVAR, ...markets(k.firstMarket)},
    depositInsurance: money(k.firstMarket, k.ownerA, k.tokenA),
    depositBuffer: money(k.firstMarket, k.ownerA, k.tokenA),
    withdrawInsurance: pot(k.insurance), withdrawBuffer: pot(k.buffer), claimReward: pot(k.reward),
    withdrawCollateral: {...vaultKeys, pfl: k.portfolioA, owner: k.ownerA, dest: k.tokenA, ...markets(k.firstMarket)},
    refresh: {dex: k.dex, portfolio: k.portfolioA, ...markets(k.firstMarket)},
    setMatcher: {pfl: k.portfolioA, owner: k.ownerA, ctx: k.context},
    takeover: {dex: k.dex, loser: k.portfolioE, taker: k.portfolioD, owner: k.ownerD, ...markets(k.secondMarket)},
    liquidate: {dex: k.dex, portfolio: k.portfolioC, ...markets(k.secondMarket)},
    startWindDown: {mkt: k.firstMarket},
    clearPosition: {mkt: k.secondMarket, pfl: k.portfolioB},
    resolve: {mkt: k.secondMarket},
    claimResolved: {mkt: k.secondMarket, pfl: k.portfolioB},
    closePortfolio: {pfl: k.portfolioF, owner: k.ownerF},
    closeMarket: {mkt: k.secondMarket, dest: k.rent},
  };
}

const builders = {...core, adapterInit: initAdapter, adapterRecord: recordPrice, adapterCrank: refreshMarket};

test('every instruction has the bytes Lean wrote and the accounts Lean lists', () => {
  const table = requests(recorded.keys);
  const byName = namedKeys(recorded.keys);
  assert.deepEqual(Object.keys(table).sort(), lean.calls.map(call => call.name).sort());
  assert.deepEqual(Object.keys(byName).sort(), Object.keys(table).sort());
  for (const {name, call, args, data, accounts} of lean.calls) {
    const values = argumentsOf(args);
    const request = typeof table[name] === 'function' ? table[name](values) : {...values, ...table[name]};
    const built = builders[call](request);
    assert.equal(built.data.toString('hex'), data, `${name}: data`);
    const listed = accounts.map(([account, isSigner, isWritable]) => ({pubkey: byName[name][account], isSigner, isWritable}));
    assert.deepEqual(built.keys, listed, `${name}: the accounts that Lean lists`);
    assert.deepEqual(built.keys, recorded.calls[name], `${name}: the accounts that the program accepted`);
    const program = call.startsWith('adapter') ? recorded.keys.adapterProgram : recorded.keys.core;
    assert.equal(built.programId, program, `${name}: program`);
  }
  const built = Object.keys(core).filter(name => typeof core[name] === 'function').sort();
  const written = [...new Set(lean.calls.map(c => c.call).filter(call => !call.startsWith('adapter')))].sort();
  assert.deepEqual(built, written, 'every builder is checked');
});
