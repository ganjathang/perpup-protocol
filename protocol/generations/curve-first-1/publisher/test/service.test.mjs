// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The round flow with fake RPCs: dry runs never sign, live rounds journal before sending, a failed send is
// reconciled by signature and rebroadcast byte for byte (never re-signed), and nothing is signed without the
// lease or against a FEED state the program would refuse.
import assert from 'node:assert/strict';
import {createHash, sign} from 'node:crypto';
import {mkdtempSync, readFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, test} from 'node:test';
import {MAINNET_GENESIS} from '../../../../mainnet-constants.mjs';
import {ed25519PrivateKeyFromSeed} from '../../../../mainnet-constants.mjs';
import {pairLayouts} from '../../../../mainnet-constants.mjs';
import {ed25519Public} from '../../sources/feed/feed-constants.mjs';
import {FEED_FIXTURE_PUBLISHER} from '../../../validate.mjs';
import {loadFeedTerms, readGeneration} from '../src/feed-terms.mjs';
import {memoryAdmissionStore} from '../src/admission.mjs';
import {memoryReservations, openReservations} from '../src/reservations.mjs';
import {writeSync} from 'node:fs';
import {openJournal} from '../src/journal.mjs';
import {LeaseLostError, createMemoryLease} from '../src/lease.mjs';
import {readWireTransaction} from '../src/transaction.mjs';
import {MARKET_FEED, RECORD, SYSTEM_PROGRAM, decodeBase58, encodeAddress, findProgramAddress, recordAddress} from '../src/message.mjs';
import {admissionPolicy, bootChecks, createPublisher} from '../src/service.mjs';
import {POLICY, feedVenueFor} from '../src/observation.mjs';
import {maxAgeSeconds as READER_FRESHNESS_SECONDS} from '../../../../mainnet-constants.mjs';
import {createHash as testHash} from 'node:crypto';
import {encodeAddress as testAddress} from '../src/message.mjs';
import {MAINNET_USDC_MINT} from '../../../../mainnet-constants.mjs';
import {WRAPPED_SOL} from '../../../../mainnet-constants.mjs';
const testAddr = label => testAddress(testHash('sha256').update(`perpup publisher test address: ${label}`).digest());
const TEST_ADDR_A = testAddr('a');
const TEST_ADDR_B = testAddr('b');
const TEST_ADDR_D = testAddr('d');

const dir = mkdtempSync(join(tmpdir(), 'perpup-publisher-service-'));
after(() => rmSync(dir, {recursive: true, force: true}));
const seed = createHash('sha256').update('publisher service unit test').digest();
const generation = structuredClone(readGeneration());
generation.terms.feed.publishers = [encodeAddress(ed25519Public(seed))];
delete generation.terms.feed.publishersStatus;
const PROGRAM = TEST_ADDR_A;
generation.programs.feed.id = PROGRAM;
const terms = loadFeedTerms(generation);
const MINT = WRAPPED_SOL;
const USDC = MAINNET_USDC_MINT;
const NOW = 1_760_000_002_000;

let mainnetSlot = 300_000_000;
const poolAccountsOk = async (mint, source) => {
  const layout = pairLayouts[source.venue];
  const pool = Buffer.alloc(layout.size);
  decodeBase58(MINT).copy(pool, layout.mints[0]);
  terms.quoteMint.copy(pool, layout.mints[1]);
  const mintAccount = decimals => { const d = Buffer.alloc(82); d[44] = decimals; return {owner: TOKEN_PROGRAM, data: [d.toString('base64'), 'base64']}; };
  return {pool: {owner: encodeAddress(source.feedVenue.dex), data: [pool.toString('base64'), 'base64']}, baseMint: mintAccount(9), quoteMint: mintAccount(6)};
};
const TOKEN_PROGRAM = ['Tokenkeg', 'QfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'].join('');
const POOLS = {orca: TEST_ADDR_A, raydium: TEST_ADDR_B, meteora: TEST_ADDR_D};
const TABLE = {orca: {price: '150000000000000', depth: 9_000}, raydium: {price: '150100000000000', depth: 8_000}, meteora: {price: '150050000000000', depth: 7_000}};
// The reader boundary: discovery returns the pools found, and a snapshot prices exactly the pools it is given.
const makeMainnet = ({table = TABLE, found = ['orca', 'raydium', 'meteora'], status = 'snapshot-agrees', blockTime = 1_760_000_000, snapshotFails = null} = {}) => ({
  poolAccounts: poolAccountsOk,
  discover: async () => ({sources: found.map(venue => ({venue, pool: POOLS[venue], quoteMint: USDC})), minimumQuoteUsd: 0}),
  snapshot: async (mint, selection) => {
    if (snapshotFails?.(selection)) throw new Error('pool changed');
    return {status, reservesPass: true, priceDecimals: 12, slot: mainnetSlot++, blockTime: typeof blockTime === 'function' ? blockTime() : blockTime, baseDecimals: 9, maxObservedDeviationBps: '5',
      sources: selection.sources.map(src => ({venue: src.venue, pool: src.pool, price: table[src.venue].price, quoteMint: USDC,
        quoteReserveAtoms: String(table[src.venue].depth), quoteUsdMicros: `${table[src.venue].depth}000000`}))};
  },
});
const mainnet = makeMainnet();

function fakeDevnet({accounts = () => [null, null, null, null], send = () => null, status = () => null, height = () => 10, onBlockhash = () => {}, blockTime = () => 1_760_000_003} = {}) {
  const calls = [];
  const rpc = async (method, params) => {
    calls.push([method, params]);
    switch (method) {
      case 'getGenesisHash': return encodeAddress(terms.genesis);
      case 'getSlot': return 5_000;
      case 'getBlockTime': return blockTime();
      case 'getMultipleAccounts': return {value: accounts(params[0])};
      case 'getLatestBlockhash': onBlockhash(); return {value: {blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 160}};
      case 'sendTransaction': { const r = send(params); if (r instanceof Error) throw r; return r; }
      case 'getSignatureStatuses': return {context: {slot: 5_000}, value: [status(params[0][0])]};
      case 'getEpochInfo': return {absoluteSlot: 5_000, blockHeight: height()};
      case 'getAccountInfo': return {value: {executable: true}};
      default: throw new Error(`unexpected ${method}`);
    }
  };
  return {rpc, calls};
}

function setup(name, devnet, {live = true, mainnet: m = mainnet, now = () => NOW, preAdmit = true, store = memoryAdmissionStore(), reservations: r = null} = {}) {
  const key = ed25519PrivateKeyFromSeed(seed);
  const signer = {publicKey: ed25519Public(seed), signatures: 0, sign(m) { this.signatures++; return sign(null, m, key); }};
  const lease = createMemoryLease(name);
  lease.acquire();
  const journal = live ? openJournal(join(dir, `${name}.jsonl`)) : null;
  const logs = [];
  const config = {live, program: live ? PROGRAM : null, discoverySeconds: 3600};
  const reservations = r ?? memoryReservations({program: PROGRAM});
  const publisher = createPublisher({config, terms, deps: {mainnet: m, devnetRpc: devnet?.rpc ?? null, signer, journal, reservations, admissionStore: store, lease,
    log: (event, fields) => logs.push({event, ...fields}), now}});
  const ready = preAdmit ? publisher.admit(MINT) : Promise.resolve();
  return {publisher, signer, lease, journal, logs, store, reservations, ready};
}
const start = async (name, devnet, options) => { const s = setup(name, devnet, options); await s.ready; return s; };

test('dry run reads Mainnet, prints the observations and predicted feed, and signs nothing', async () => {
  const {publisher, signer, logs} = await start('dry', null, {live: false});
  await publisher.round(MINT);
  const line = logs.find(l => l.event === 'dry-run-observation');
  assert.ok(line, JSON.stringify(logs));
  assert.deepEqual(line.problems, []);
  assert.deepEqual(line.observations.map(o => [o.venue, o.priceE6]), [[1, '150000000'], [2, '150100000']]);
  assert.equal(line.predictedFeed.price, '150050000');
  assert.equal(signer.signatures, 0);
});

test('live round journals the signed packet before sending it, then records the send', async () => {
  const order = [];
  const devnet = fakeDevnet({send: params => { order.push('send'); return 'sig'; }});
  const {publisher, signer, journal, logs} = await start('live', devnet);
  const original = journal.recordPacket;
  journal.recordPacket = p => { order.push('journal'); original(p); };
  await publisher.round(MINT);
  assert.deepEqual(order, ['journal', 'send']);
  assert.equal(signer.signatures, 3, 'two observations and the transaction');
  const lines = readFileSync(join(dir, 'live.jsonl'), 'utf8').trim().split('\n').map(l => JSON.parse(l));
  assert.deepEqual(lines.map(l => l.kind), ['packet', 'status']);
  const sent = devnet.calls.find(([m]) => m === 'sendTransaction')[1][0];
  assert.equal(sent, lines[0].wire);
  assert.ok(logs.some(l => l.event === 'round-sent'));
});

test('a failed send is reconciled by signature: rebroadcast unchanged, then expired, never re-signed', async () => {
  let fail = true;
  let height = 100;
  const devnet = fakeDevnet({send: () => (fail ? new Error('sendTransaction: transport') : 'ok'), height: () => height});
  let blockTime = 1_760_000_000;
  const {publisher, signer, journal, logs} = await start('reconcile', devnet, {mainnet: makeMainnet({blockTime: () => blockTime++})});
  await publisher.round(MINT);
  const [packet] = journal.unresolved(MINT);
  assert.equal(packet.status, 'send-error');
  const signatures = signer.signatures;
  fail = false;
  await publisher.round(MINT);
  const sends = devnet.calls.filter(([m]) => m === 'sendTransaction').map(([, p]) => p);
  assert.equal(sends.length, 2);
  assert.equal(sends[1][0], packet.wire, 'the identical bytes are rebroadcast');
  assert.equal(sends[1][1].skipPreflight, true);
  assert.equal(signer.signatures, signatures, 'nothing re-signed while the packet can still land');
  assert.ok(logs.some(l => l.event === 'round-skipped' && l.reason === 'unresolved-packet'));
  height = 161;
  await publisher.round(MINT);
  assert.equal(journal.packets.get(packet.id).status, 'expired');
  assert.equal(signer.signatures, signatures + 3, 'a new observation is signed only after expiry');
});

test('an RPC error during reconciliation keeps the packet pending', async () => {
  const devnet = fakeDevnet({send: () => new Error('x')});
  const {publisher, journal, signer} = await start('rpc-error', devnet);
  await publisher.round(MINT);
  const broken = async (method, params) => (method === 'getSignatureStatuses' ? Promise.reject(new Error('rpc-429')) : devnet.rpc(method, params));
  const pending = createPublisher({config: {live: true, program: PROGRAM, discoverySeconds: 3600}, terms,
    deps: {mainnet, devnetRpc: broken, signer, journal, lease: null, log: () => {}, now: () => NOW}});
  assert.equal(await pending.reconcile(MINT), false);
  assert.equal(journal.unresolved(MINT).length, 1);
});

test('reconciliation rebroadcasts only packets of the release identity, and only while the service is pinned', async () => {
  const devnet = fakeDevnet({send: () => new Error('transport')});
  const run = await start('rebroadcast-pin', devnet);
  await run.publisher.round(MINT);
  const [own] = run.journal.unresolved(MINT);
  // The same journal, read by a service whose release record names another program or another publisher.
  const sends = () => devnet.calls.filter(([m]) => m === 'sendTransaction').length;
  const reader = (t, name) => {
    const logs = [];
    const g = structuredClone(generation);
    t(g);
    const otherTerms = loadFeedTerms(g);
    const seedOf = encodeAddress(otherTerms.releasePublisher) === encodeAddress(terms.releasePublisher) ? seed : createHash('sha256').update('another signer').digest();
    const service = createPublisher({config: {live: true, program: otherTerms.programId, discoverySeconds: 3600}, terms: otherTerms,
      deps: {mainnet, devnetRpc: devnet.rpc, signer: {publicKey: ed25519Public(seedOf), sign() { throw new Error(`${name} must not sign`); }},
        journal: run.journal, lease: null, log: (event, fields) => logs.push({event, ...fields}), now: () => NOW}});
    return {service, logs};
  };
  for (const [name, change] of [['other program', g => { g.programs.feed.id = TEST_ADDR_B; }],
    ['other publisher', g => { g.terms.feed.publishers = [encodeAddress(ed25519Public(createHash('sha256').update('another signer').digest()))]; }]]) {
    const before = sends();
    const {service, logs} = reader(change, name);
    assert.equal(await service.reconcile(MINT), false, name);
    assert.equal(sends(), before, `${name}: nothing rebroadcast`);
    assert.ok(logs.some(l => l.event === 'packet-not-rebroadcast' && l.signature === own.signature), `${name}: ${JSON.stringify(logs)}`);
  }
  // A reconciliation is the one it started as: it captured live mode and the release identity at entry, so a
  // configuration that changes while it waits for the cluster neither stops nor redirects it. It rebroadcasts the
  // release packet byte for byte; the changed configuration takes effect at the next entry.
  for (const [name, change, next] of [
    ['program', c => { c.program = TEST_ADDR_B; }, async service => { await assert.rejects(service.reconcile(MINT), /release record/); }],
    ['dry run', c => { c.live = false; }, async service => { assert.equal(await service.reconcile(MINT), false); }]]) {
    const cfg = {live: true, program: PROGRAM, discoverySeconds: 3600};
    let armed = true;
    const waiting = async (method, params) => { if (armed && method === 'getSignatureStatuses') change(cfg); return devnet.rpc(method, params); };
    const service = createPublisher({config: cfg, terms, deps: {mainnet, devnetRpc: waiting, signer: run.signer, journal: run.journal, lease: null, log: () => {}, now: () => NOW}});
    const before = sends();
    assert.equal(await service.reconcile(MINT), false, name);
    assert.equal(sends(), before + 1, `${name}: the release packet is rebroadcast`);
    assert.equal(devnet.calls.filter(([m]) => m === 'sendTransaction').at(-1)[1][0], own.wire, name);
    armed = false;
    const calls = devnet.calls.length;
    await next(service);
    assert.equal(devnet.calls.length, calls, `${name}: the next reconciliation makes no call`);
  }
  // The rebroadcast check compares the packet with the pin captured at entry, not with terms read again later,
  // and the public reconcile takes no pin from its caller: it always captures its own.
  {
    const g = structuredClone(generation);
    const mutableTerms = loadFeedTerms(g);
    const original = Buffer.from(mutableTerms.releasePublisher);
    const cfg = {live: true, program: PROGRAM, discoverySeconds: 3600};
    const waiting = async (method, params) => { if (method === 'getSignatureStatuses') mutableTerms.releasePublisher.fill(7); return devnet.rpc(method, params); };
    const service = createPublisher({config: cfg, terms: mutableTerms, deps: {mainnet, devnetRpc: waiting, signer: run.signer, journal: run.journal, lease: null, log: () => {}, now: () => NOW}});
    const before = sends();
    assert.equal(await service.reconcile(MINT), false);
    assert.equal(sends(), before + 1, 'the packet of the captured publisher is still rebroadcast');
    original.copy(mutableTerms.releasePublisher);
    cfg.live = false;
    const calls = devnet.calls.length;
    assert.equal(await service.reconcile(MINT, Object.freeze({live: true, program: PROGRAM, publisher: original})), false);
    assert.equal(devnet.calls.length, calls, 'a pin handed in by the caller is ignored');
  }
  // The release identity itself still rebroadcasts the identical bytes; an unpinned configuration does not reconcile.
  const before = sends();
  assert.equal(await run.publisher.reconcile(MINT), false);
  assert.equal(sends(), before + 1);
  const unpinned = createPublisher({config: {live: true, program: PROGRAM, discoverySeconds: 3600}, terms,
    deps: {mainnet, devnetRpc: devnet.rpc, signer: run.signer, journal: run.journal, lease: null, log: () => {}, now: () => NOW}});
  run.signer.publicKey = Buffer.alloc(32, 7);
  await assert.rejects(unpinned.reconcile(MINT), /release record/);
  assert.equal(sends(), before + 1);
});

test('without the lease nothing is signed or journaled', async () => {
  const {publisher, signer, lease, journal} = await start('lease', fakeDevnet());
  lease.release();
  await assert.rejects(publisher.round(MINT), LeaseLostError);
  assert.equal(signer.signatures, 0);
  assert.equal(journal.packets.size, 0);
});

test('a record FEED would refuse to overwrite stops the round locally', async () => {
  const record = Buffer.alloc(RECORD.size);
  RECORD.magic.copy(record, 0);
  decodeBase58(MINT).copy(record, RECORD.mint);
  decodeBase58(TEST_ADDR_A).copy(record, RECORD.pool);
  record.writeBigUInt64LE(1_760_000_000n, RECORD.obsTime);
  record[RECORD.baseDecimals] = 9;
  const devnet = fakeDevnet({accounts: () => [{owner: PROGRAM, data: [record.toString('base64'), 'base64']}, null, null, null]});
  const {publisher, signer, logs} = await start('refuse', devnet);
  await publisher.round(MINT);
  const line = logs.find(l => l.event === 'round-refused-locally');
  assert.ok(line);
  assert.ok(line.problems.includes('venue 1: not-newer-than-record'));
  assert.equal(signer.signatures, 0);
  assert.deepEqual(devnet.calls.find(([m]) => m === 'getMultipleAccounts')[1][0][0], encodeAddress(recordAddress(PROGRAM, MINT, 1)));
});

// What `getMultipleAccounts` returns for the three venue records and the market feed, in that order.
const FEED_POSITIONS = ['venue 1 record', 'venue 2 record', 'unused venue 3 record', 'market feed'];
// Lamports as the FEED tests prefund an address (above the rent-exempt minimum of an empty account).
const fundedEmpty = {owner: SYSTEM_PROGRAM, executable: false, lamports: 1_000_000, data: ['', 'base64'], space: 0};
const accountOf = (owner, bytes, more = {}) => ({owner, executable: false, lamports: 2_000_000, data: [bytes.toString('base64'), 'base64'], space: bytes.length, ...more});
// A record as Feed.lean initRecord and writeObservation leave it: every immutable field set from the first message.
// A market feed as Feed.lean initFeed and writeFeed leave it after aggregating the two older records below.
const aggregatedFeed = () => {
  const feed = Buffer.alloc(MARKET_FEED.size);
  MARKET_FEED.discriminator.copy(feed, 0);
  decodeBase58(PROGRAM).copy(feed, 8);
  feed[40] = 1;
  decodeBase58(MINT).copy(feed, 41);
  feed.writeBigUInt64LE(149_000_000n, MARKET_FEED.price);
  feed.writeBigUInt64LE(100_000n, MARKET_FEED.conf);
  feed.writeInt32LE(-6, 89);
  feed.writeBigUInt64LE(1_759_999_990n, MARKET_FEED.publishTime);
  feed.writeBigUInt64LE(149_000_000n, 109);
  feed.writeBigUInt64LE(100_000n, 117);
  feed.writeBigUInt64LE(4_000n, MARKET_FEED.postedSlot);
  recordAddress(PROGRAM, MINT, 1).copy(feed, MARKET_FEED.recordA);
  recordAddress(PROGRAM, MINT, 2).copy(feed, MARKET_FEED.recordB);
  feed.writeBigUInt64LE(1_759_999_990n, MARKET_FEED.obsTimeA);
  feed.writeBigUInt64LE(1_759_999_990n, MARKET_FEED.obsTimeB);
  return feed;
};
const olderRecord = (sourceVenue, {quoteMint = terms.quoteMint, quoteDecimals = terms.quoteDecimals} = {}) => {
  const venue = feedVenueFor(sourceVenue, terms);
  const record = Buffer.alloc(RECORD.size);
  RECORD.magic.copy(record, 0);
  decodeBase58(MINT).copy(record, RECORD.mint);
  record.writeBigUInt64LE(BigInt(venue.id), RECORD.venue);
  venue.dex.copy(record, RECORD.dex);
  decodeBase58(POOLS[sourceVenue]).copy(record, RECORD.pool);
  record.writeBigUInt64LE(149_000_000n, RECORD.price);
  record.writeBigUInt64LE(100_000n, RECORD.conf);
  record.writeBigUInt64LE(299_999_000n, RECORD.obsSlot);
  record.writeBigUInt64LE(1_759_999_990n, RECORD.obsTime);
  record.writeBigUInt64LE(4_000n, RECORD.signedSlot);
  terms.releasePublisher.copy(record, RECORD.publisher);
  quoteMint.copy(record, RECORD.quoteMint);
  record[RECORD.baseDecimals] = 9;
  record[RECORD.quoteDecimals] = quoteDecimals;
  record[RECORD.bump] = findProgramAddress([Buffer.from([0x65, 0x76, venue.id & 0xff, venue.id >> 8]), decodeBase58(MINT)], PROGRAM).bump;
  return record;
};

test('lamports sent to a FEED address do not stop the mint: a funded, empty System account is one FEED creates', async () => {
  for (const [position, label] of FEED_POSITIONS.entries()) {
    const accounts = () => FEED_POSITIONS.map((_, i) => (i === position ? fundedEmpty : null));
    const run = await start(`funded-${position}`, fakeDevnet({send: () => 'sig', accounts}));
    assert.ok(run.logs.some(l => l.event === 'admission-recorded'), `${label}: ${JSON.stringify(run.logs)}`);
    await run.publisher.round(MINT);
    assert.ok(run.logs.some(l => l.event === 'round-sent'), `${label}: ${JSON.stringify(run.logs)}`);
    assert.equal(run.signer.signatures, 3, label);
  }
  // Every address funded at once, and funded addresses next to records and a feed FEED already owns.
  const all = await start('funded-all', fakeDevnet({send: () => 'sig', accounts: () => FEED_POSITIONS.map(() => fundedEmpty)}));
  await all.publisher.round(MINT);
  assert.equal(all.signer.signatures, 3);
  // A state FEED itself produces: two records, the feed aggregated from them, and the third venue only prefunded.
  const mixedAccounts = () => [accountOf(PROGRAM, olderRecord('orca')), accountOf(PROGRAM, olderRecord('raydium')), fundedEmpty, accountOf(PROGRAM, aggregatedFeed())];
  const mixed = await start('funded-mixed', fakeDevnet({send: () => 'sig', accounts: mixedAccounts}));
  await mixed.publisher.round(MINT);
  assert.ok(mixed.logs.some(l => l.event === 'round-sent'), JSON.stringify(mixed.logs));
  assert.equal(mixed.signer.signatures, 3);
  assert.deepEqual(mixed.logs.find(l => l.event === 'round-sent').observations.map(o => o.venue), [1, 2]);
});

test('a stored record whose pair differs from the observation is refused locally: FEED would refuse the aggregate', async () => {
  for (const [name, change] of [['quote mint', {quoteMint: decodeBase58(MINT)}], ['quote decimals', {quoteDecimals: 9}]]) {
    const accounts = () => [null, accountOf(PROGRAM, olderRecord('raydium', change)), null, null];
    const run = await start(`record-pair-${name.replace(' ', '-')}`, fakeDevnet({send: () => 'sig', accounts}));
    await run.publisher.round(MINT);
    const line = run.logs.find(l => l.event === 'round-refused-locally');
    assert.ok(line, `${name}: ${JSON.stringify(run.logs)}`);
    assert.ok(line.problems.includes('venue 2: record-pair-mismatch'), line.problems.join());
    assert.equal(run.signer.signatures, 0, name);
  }
});

test('every other account at a FEED address is one FEED refuses, and the publisher signs nothing for the mint', async () => {
  const shapes = {
    'System-owned with data': accountOf(SYSTEM_PROGRAM, Buffer.alloc(1)),
    'System-owned, empty, executable': {...fundedEmpty, executable: true},
    'System-owned, empty, executable flag missing': {owner: SYSTEM_PROGRAM, lamports: 5_000, data: ['', 'base64']},
    'foreign owner, empty': {...fundedEmpty, owner: TOKEN_PROGRAM},
    'foreign owner, record-sized': accountOf(TOKEN_PROGRAM, olderRecord('orca')),
    'FEED-owned, empty': accountOf(PROGRAM, Buffer.alloc(0)),
    'FEED-owned, wrong size': accountOf(PROGRAM, Buffer.alloc(RECORD.size + MARKET_FEED.size)),
    'unreadable data': {owner: SYSTEM_PROGRAM, executable: false, lamports: 5_000, data: null},
    'System-owned, payload that is not base64': {...fundedEmpty, data: ['!', 'base64']},
    'System-owned, one stray base64 character': {...fundedEmpty, data: ['A', 'base64']},
    'System-owned, empty payload but a reported size': {...fundedEmpty, space: 1},
    'FEED-owned record with another reported size': accountOf(PROGRAM, olderRecord('orca'), {space: RECORD.size + 1}),
  };
  let id = 0;
  for (const [position, label] of FEED_POSITIONS.entries()) {
    for (const [shape, account] of Object.entries(shapes)) {
      let current = null;
      const accounts = () => FEED_POSITIONS.map((_, i) => (i === position ? current : null));
      const run = await start(`refused-shape-${id++}`, fakeDevnet({send: () => 'sig', accounts}));
      current = account;
      await assert.rejects(run.publisher.round(MINT), /FEED address|Devnet account read invalid/, `${label}: ${shape}`);
      await assert.rejects(run.publisher.admit(MINT), /FEED address|Devnet account read invalid/, `${label}: ${shape} (admission)`);
      assert.equal(run.signer.signatures, 0, `${label}: ${shape}`);
      assert.equal(run.journal.packets.size, 0, `${label}: ${shape}`);
    }
  }
  // A FEED-owned record of the right size without the record magic is not a record FEED accepts either.
  const noMagic = await start('refused-magic', fakeDevnet({send: () => 'sig', accounts: () => [accountOf(PROGRAM, Buffer.alloc(RECORD.size)), null, null, null]}), {preAdmit: false});
  await assert.rejects(noMagic.publisher.admit(MINT), /FEED address/);
  // Nor is a FEED-owned account of the feed's size without the feed discriminator (Feed.lean requireFeed).
  let feedAccount = null;
  const noDisc = await start('refused-discriminator', fakeDevnet({send: () => 'sig', accounts: () => [null, null, null, feedAccount]}));
  feedAccount = accountOf(PROGRAM, Buffer.alloc(MARKET_FEED.size));
  await assert.rejects(noDisc.publisher.round(MINT), /FEED address/);
  assert.equal(noDisc.signer.signatures, 0);
});

test('boot refuses the wrong clusters and a missing program', async () => {
  const config = {live: true, program: PROGRAM};
  const signerPublicKey = ed25519Public(seed);
  const mainnetRpc = async () => MAINNET_GENESIS;
  await bootChecks({config, terms, mainnetRpc, devnetRpc: fakeDevnet().rpc, signerPublicKey});
  await assert.rejects(bootChecks({config, terms, mainnetRpc: async () => encodeAddress(terms.genesis), devnetRpc: fakeDevnet().rpc, signerPublicKey}), /Mainnet/);
  await assert.rejects(bootChecks({config, terms, mainnetRpc, devnetRpc: async () => MAINNET_GENESIS, signerPublicKey}), /Devnet RPC genesis/);
  const noProgram = async (m) => (m === 'getGenesisHash' ? encodeAddress(terms.genesis) : {value: null});
  await assert.rejects(bootChecks({config, terms, mainnetRpc, devnetRpc: noProgram, signerPublicKey}), /not an executable program/);
});

test('a live publisher is pinned to the release record: another program or another signer starts nothing', async () => {
  const mainnetRpc = async () => MAINNET_GENESIS;
  const releaseKey = ed25519Public(seed);
  const otherKey = ed25519Public(createHash('sha256').update('another signer').digest());
  assert.equal(terms.programId, PROGRAM);
  assert.deepEqual(terms.releasePublisher, releaseKey);
  // The committed record itself names both identities, so the pin is never empty for the released generation.
  const committed = readGeneration();
  const committedTerms = loadFeedTerms(committed);
  assert.equal(committedTerms.programId, committed.programs.feed.id);
  assert.equal(encodeAddress(committedTerms.releasePublisher), committed.terms.feed.publishers[0]);
  // Boot: the configured program is executable on the right cluster, but it is not the released FEED.
  const boot = (config, signerPublicKey, t = terms) => { const devnet = fakeDevnet(); return {devnet, done: bootChecks({config, terms: t, mainnetRpc, devnetRpc: devnet.rpc, signerPublicKey})}; };
  await boot({live: true, program: PROGRAM}, releaseKey).done;
  const wrongProgram = boot({live: true, program: TEST_ADDR_B}, releaseKey);
  await assert.rejects(wrongProgram.done, /FEED_PROGRAM_ID is not the FEED program of the release record/);
  assert.equal(wrongProgram.devnet.calls.length, 0, 'refused before any Devnet call');
  await assert.rejects(boot({live: true, program: PROGRAM}, otherKey).done, /signer is not the publisher key of the release record/);
  await assert.rejects(boot({live: true, program: PROGRAM}, undefined).done, /signer is not the publisher key of the release record/);
  await assert.rejects(boot({live: true, program: null}, releaseKey).done, /FEED_PROGRAM_ID is not the FEED program of the release record/);

  // Boot looks up the released program itself, not whatever the configuration names by then, and a configuration
  // that changed while boot waited for the clusters does not boot.
  {
    const config = {live: true, program: PROGRAM};
    const devnet = fakeDevnet();
    const changing = async () => { config.program = TEST_ADDR_B; return MAINNET_GENESIS; };
    await assert.rejects(bootChecks({config, terms, mainnetRpc: changing, devnetRpc: devnet.rpc, signerPublicKey: releaseKey}), /FEED_PROGRAM_ID is not the FEED program of the release record/);
    assert.deepEqual(devnet.calls.filter(([m]) => m === 'getAccountInfo').map(([, p]) => p[0]), [PROGRAM]);
  }

  // A release record that still holds placeholders pins nothing, so nothing live starts against it.
  const noProgram = structuredClone(generation);
  noProgram.programs.feed.id = 'PLACEHOLDER: FEED program id';
  await assert.rejects(boot({live: true, program: PROGRAM}, releaseKey, loadFeedTerms(noProgram)).done, /release record names no FEED program/);
  const fixtureKey = structuredClone(generation);
  fixtureKey.terms.feed.publishers = [FEED_FIXTURE_PUBLISHER];
  assert.equal(loadFeedTerms(fixtureKey).releasePublisher, null);
  await assert.rejects(boot({live: true, program: PROGRAM}, decodeBase58(FEED_FIXTURE_PUBLISHER), loadFeedTerms(fixtureKey)).done, /release record names no publisher key/);
  // Identities of the wrong width are not identities: the record is refused when it is read, in either profile.
  for (const profile of ['draft', 'release']) {
    for (const [name, change] of [['short program id', g => { g.programs.feed.id = TEST_ADDR_A.slice(0, 20); }], ['long program id', g => { g.programs.feed.id = TEST_ADDR_A + 'abc'; }],
      ['short publisher', g => { g.terms.feed.publishers = [TEST_ADDR_B.slice(0, 20)]; }], ['long publisher', g => { g.terms.feed.publishers = [TEST_ADDR_B + 'abc']; }]]) {
      const g = structuredClone(generation);
      change(g);
      assert.throws(() => loadFeedTerms(g, {profile}), /32-byte|not 32/, `${profile}: ${name}`);
    }
  }
  const annotated = structuredClone(generation);
  annotated.terms.feed.publishersStatus = 'PLACEHOLDER: publisher key not created yet';
  await assert.rejects(boot({live: true, program: PROGRAM}, releaseKey, loadFeedTerms(annotated)).done, /release record names no publisher key/);

  // The service itself: zero signer calls and zero submissions, at construction and on a configuration changed later.
  const key = ed25519PrivateKeyFromSeed(seed);
  const build = (config, publicKey) => {
    const devnet = fakeDevnet({send: () => 'sig'});
    const signer = {publicKey, signatures: 0, sign(m) { this.signatures++; return sign(null, m, key); }};
    const lease = createMemoryLease(`pin-${Math.random()}`);
    lease.acquire();
    const make = () => createPublisher({config, terms, deps: {mainnet, devnetRpc: devnet.rpc, signer, journal: openJournal(join(dir, `pin-${Math.random()}.jsonl`)),
      reservations: memoryReservations({program: PROGRAM}), admissionStore: memoryAdmissionStore(), lease, log: () => {}, now: () => NOW}});
    return {devnet, signer, make};
  };
  const other = build({live: true, program: TEST_ADDR_B, discoverySeconds: 3600}, releaseKey);
  assert.throws(other.make, /FEED_PROGRAM_ID is not the FEED program of the release record/);
  const impostor = build({live: true, program: PROGRAM, discoverySeconds: 3600}, otherKey);
  assert.throws(impostor.make, /signer is not the publisher key of the release record/);
  const config = {live: true, program: PROGRAM, discoverySeconds: 3600};
  const moved = build(config, releaseKey);
  const publisher = moved.make();
  await publisher.admit(MINT);
  config.program = TEST_ADDR_B;
  await assert.rejects(publisher.round(MINT), /FEED_PROGRAM_ID is not the FEED program of the release record/);
  await assert.rejects(publisher.admit(MINT), /FEED_PROGRAM_ID is not the FEED program of the release record/);
  config.program = PROGRAM;
  moved.signer.publicKey = otherKey;
  await assert.rejects(publisher.round(MINT), /signer is not the publisher key of the release record/);
  for (const run of [other, impostor, moved]) {
    assert.equal(run.signer.signatures, 0);
    assert.equal(run.devnet.calls.filter(([m]) => m === 'sendTransaction').length, 0);
  }

  // A round is the round it started as: its mode and both identities are captured once at entry, and every later
  // step uses that captured value. Whatever the configuration or the signer's label does afterwards, during the
  // blockhash wait, between two signatures or while the packet is journaled, the round signs, journals and sends
  // exactly the packet of the release identity; the changed configuration only takes effect at the next entry.
  const during = async (name, change, when, next) => {
    const cfg = {live: true, program: PROGRAM, discoverySeconds: 3600};
    let armed = false;
    const devnet = fakeDevnet({send: () => 'sig', onBlockhash: () => { if (armed && when === 'blockhash') change(cfg, signer); }});
    const signer = {publicKey: releaseKey, signatures: 0, sign(m) {
      this.signatures++;
      const out = sign(null, m, key);
      if (armed && when === 'first-signature' && this.signatures === 1) change(cfg, signer);
      return out;
    }};
    const lease = createMemoryLease(name);
    lease.acquire();
    const journal = openJournal(join(dir, `${name}.jsonl`));
    const record = journal.recordPacket;
    journal.recordPacket = packet => { record(packet); if (armed && when === 'journal') change(cfg, signer); };
    const logs = [];
    const service = createPublisher({config: cfg, terms, deps: {mainnet, devnetRpc: devnet.rpc, signer, journal,
      reservations: memoryReservations({program: PROGRAM}), admissionStore: memoryAdmissionStore(), lease, log: (event, fields) => logs.push({event, ...fields}), now: () => NOW}});
    await service.admit(MINT);
    armed = true;
    await service.round(MINT);
    armed = false;
    const sent = devnet.calls.filter(([m]) => m === 'sendTransaction');
    assert.equal(sent.length, 1, name);
    assert.equal(signer.signatures, 3, name);
    assert.equal(journal.packets.size, 1, name);
    const wire = readWireTransaction(Buffer.from(sent[0][1][0], 'base64'));
    assert.deepEqual(wire.payer, releaseKey, name);
    assert.ok(wire.invoked.some(k => k.equals(decodeBase58(PROGRAM))) && !wire.invoked.some(k => k.equals(decodeBase58(TEST_ADDR_B))), name);
    await next(service, logs, name);
    assert.equal(devnet.calls.filter(([m]) => m === 'sendTransaction').length, 1, `${name}: nothing further sent`);
    assert.equal(signer.signatures, 3, `${name}: nothing further signed`);
  };
  const refusedAtEntry = async (service, logs, name) => { await assert.rejects(service.round(MINT), /release record/, name); };
  const dryAtEntry = async (service, logs, name) => { await service.round(MINT); assert.ok(logs.some(l => l.event === 'dry-run-observation'), name); };
  for (const when of ['blockhash', 'first-signature', 'journal']) {
    await during(`pin-${when}-program`, cfg => { cfg.program = TEST_ADDR_B; }, when, refusedAtEntry);
    await during(`pin-${when}-signer`, (cfg, signer) => { signer.publicKey = otherKey; }, when, refusedAtEntry);
    await during(`pin-${when}-dry`, cfg => { cfg.live = false; }, when, dryAtEntry);
  }

  // The captured publisher binds the signatures themselves: a signer that starts signing with another key during
  // the round produces nothing that is journaled or sent, whatever key it reports.
  for (const [name, rotateAt] of [['first', 1], ['second', 2], ['transaction', 3]]) {
    const otherPrivate = ed25519PrivateKeyFromSeed(createHash('sha256').update('another signer').digest());
    const devnet = fakeDevnet({send: () => 'sig'});
    const signer = {publicKey: releaseKey, signatures: 0, sign(m) { this.signatures++; return sign(null, m, this.signatures >= rotateAt ? otherPrivate : key); }};
    const lease = createMemoryLease(`pin-rotate-${name}`);
    lease.acquire();
    const journal = openJournal(join(dir, `pin-rotate-${name}.jsonl`));
    const service = createPublisher({config: {live: true, program: PROGRAM, discoverySeconds: 3600}, terms, deps: {mainnet, devnetRpc: devnet.rpc, signer, journal,
      reservations: memoryReservations({program: PROGRAM}), admissionStore: memoryAdmissionStore(), lease, log: () => {}, now: () => NOW}});
    await service.admit(MINT);
    await assert.rejects(service.round(MINT), /signature does not verify under the publisher key of the release record/, name);
    assert.equal(signer.signatures, rotateAt, `${name}: no signing call after the first bad signature`);
    assert.equal(journal.packets.size, 0, name);
    assert.equal(devnet.calls.filter(([m]) => m === 'sendTransaction').length, 0, name);
  }

  // The other direction: a round that started as a dry run stays one. It has not reconciled, so it must not sign
  // either, even when the configuration turns live while it reads Mainnet.
  {
    const cfg = {live: false, program: PROGRAM, discoverySeconds: 3600};
    let armed = false;
    const turning = {...mainnet, snapshot: async (mint, selection) => { if (armed) cfg.live = true; return mainnet.snapshot(mint, selection); }};
    const devnet = fakeDevnet({send: () => 'sig'});
    const signer = {publicKey: releaseKey, signatures: 0, sign(m) { this.signatures++; return sign(null, m, key); }};
    const lease = createMemoryLease('pin-dry-to-live');
    lease.acquire();
    const journal = openJournal(join(dir, 'pin-dry-to-live.jsonl'));
    const logs = [];
    const service = createPublisher({config: cfg, terms, deps: {mainnet: turning, devnetRpc: devnet.rpc, signer, journal,
      reservations: memoryReservations({program: PROGRAM}), admissionStore: memoryAdmissionStore(), lease, log: (event, fields) => logs.push({event, ...fields}), now: () => NOW}});
    await service.admit(MINT);
    armed = true;
    await service.round(MINT);
    assert.ok(logs.some(l => l.event === 'dry-run-observation'), JSON.stringify(logs));
    assert.equal(signer.signatures, 0);
    assert.equal(journal.packets.size, 0);
    assert.equal(devnet.calls.filter(([m]) => m === 'sendTransaction' || m === 'getEpochInfo' || m === 'getLatestBlockhash').length, 0);
  }

  // A dry run signs nothing and stays free to look at any program.
  const dry = await start('pin-dry', null, {live: false});
  await dry.publisher.round(MINT);
  assert.ok(dry.logs.some(l => l.event === 'dry-run-observation'));
});

test('an unreadable Mainnet snapshot is reported once, as a skipped round, and signs nothing', async () => {
  let failing = false;
  const flaky = makeMainnet({snapshotFails: () => failing});
  const {publisher, signer, logs} = await start('snapshot-unreadable', fakeDevnet(), {mainnet: flaky});
  failing = true;
  await publisher.round(MINT);
  const lines = logs.filter(l => l.reason === 'snapshot-unreadable');
  assert.equal(lines.length, 1, JSON.stringify(logs));
  assert.equal(lines[0].event, 'round-skipped');
  assert.equal(lines[0].error, 'pool changed');
  assert.equal(signer.signatures, 0);
});

test('a first observation is not signed when the pool fails the first-observation gate', async () => {
  const bad = {...mainnet, poolAccounts: async (mint, source) => {
    const ok = await poolAccountsOk(mint, source);
    return source.feedVenue.id === 1 ? {...ok, pool: {...ok.pool, owner: TOKEN_PROGRAM}} : ok;
  }};
  const {publisher, signer, logs} = await start('gate', fakeDevnet(), {mainnet: bad});
  await publisher.round(MINT);
  const line = logs.find(l => l.event === 'round-skipped' && l.reason === 'pool-not-verified');
  assert.ok(line, JSON.stringify(logs));
  assert.equal(line.unverified[0].venue, 1);
  assert.equal(signer.signatures, 0);
});

test('admission: two venues admit and publish; one venue admits nothing and publishes nothing', async () => {
  const two = await start('adm-two', fakeDevnet({send: () => 'sig'}), {mainnet: makeMainnet({found: ['orca', 'meteora']})});
  await two.publisher.round(MINT);
  const sent = two.logs.find(l => l.event === 'round-sent');
  assert.ok(sent, JSON.stringify(two.logs));
  assert.deepEqual(sent.observations.map(o => o.venue), [1, 3]);
  assert.equal(two.signer.signatures, 3);
  const one = await start('adm-one', fakeDevnet({send: () => 'sig'}), {mainnet: makeMainnet({found: ['orca']})});
  await one.publisher.round(MINT);
  assert.ok(one.logs.some(l => l.event === 'admission-failed'), JSON.stringify(one.logs));
  assert.ok(one.logs.some(l => l.event === 'round-skipped' && l.reason === 'no-admission'));
  assert.equal(one.signer.signatures, 0);
  assert.equal(one.journal.packets.size, 0);
});

test('depth is evidence, not a per-price gate: 9,000 + 7,000 USD admit, 9,000 + 5,000 do not, an outlier depth never counts', async () => {
  const depth = (...d) => makeMainnet({found: ['orca', 'raydium', 'meteora'], table: {orca: {...TABLE.orca, depth: d[0]}, raydium: {...TABLE.raydium, depth: d[1]}, meteora: {...TABLE.meteora, depth: d[2]}}});
  const ok = await start('depth-ok', fakeDevnet({send: () => 'sig'}), {mainnet: depth(9_000, 100, 7_000)});
  assert.ok(ok.logs.some(l => l.event === 'admission-recorded' && l.depthUsdTogether === '16000'), JSON.stringify(ok.logs));
  const no = await start('depth-no', fakeDevnet({send: () => 'sig'}), {mainnet: depth(9_000, 100, 5_000)});
  assert.ok(no.logs.some(l => l.event === 'admission-failed' && l.skipped?.some(x => x.reason === 'agreeing-venues-below-depth-floor')), JSON.stringify(no.logs));
  await no.publisher.round(MINT);
  assert.equal(no.signer.signatures, 0);
});

test('a pool that turns shallow after admission still publishes: depth is not rechecked per price', async () => {
  const live = makeMainnet();
  const thin = {...live, snapshot: async (m, sel) => { const s = await live.snapshot(m, sel); s.sources.forEach(x => { x.quoteUsdMicros = '1'; x.quoteReserveAtoms = '1'; }); return s; }};
  const run = await start('thin', fakeDevnet({send: () => 'sig'}));
  run.publisher.admit; // admitted at full depth
  const swap = createPublisher({config: {live: true, program: PROGRAM, discoverySeconds: 3600}, terms,
    deps: {mainnet: thin, devnetRpc: fakeDevnet({send: () => 'sig'}).rpc, signer: run.signer, journal: run.journal, reservations: memoryReservations({program: PROGRAM}),
      admissionStore: run.store, lease: run.lease, log: (e, f) => run.logs.push({event: e, ...f}), now: () => NOW}});
  await swap.round(MINT);
  assert.ok(run.logs.some(l => l.event === 'round-sent'), JSON.stringify(run.logs));
});

test('a failing or diverging third venue never suppresses the admitted agreeing pair', async () => {
  const outlier = makeMainnet({table: {...TABLE, raydium: {...TABLE.raydium, price: '190000000000000'}}, status: 'sources-diverge'});
  const a = await start('third-out', fakeDevnet({send: () => 'sig'}), {mainnet: outlier});
  await a.publisher.round(MINT);
  assert.ok(a.logs.some(l => l.event === 'round-sent'), JSON.stringify(a.logs));
  assert.deepEqual(a.logs.find(l => l.event === 'round-sent').observations.map(o => o.venue), [1, 3]);
});

test('expired depth evidence stops publication with its own reason; no evidence is a different reason', async () => {
  let clock = NOW;
  const run = await start('expire', fakeDevnet({send: () => 'sig'}), {now: () => clock});
  clock = NOW + 24 * 3600 * 1000 + 40_000;
  await run.publisher.round(MINT);
  assert.ok(run.logs.some(l => l.event === 'round-skipped' && l.reason === 'depth-evidence-expired'), JSON.stringify(run.logs));
  assert.equal(run.signer.signatures, 0);
  const none = await start('none', fakeDevnet(), {preAdmit: false});
  await none.publisher.round(MINT);
  assert.ok(none.logs.some(l => l.event === 'round-skipped' && l.reason === 'no-admission'));
});

test('restart: the reservation watermark refuses an older or equal time and different bytes whatever the Devnet read says', async () => {
  const path = join(dir, 'restart.reservations');
  const first = await start('restart-a', fakeDevnet({send: () => 'sig'}), {reservations: openReservations(path, {program: PROGRAM})});
  await first.publisher.round(MINT);
  assert.ok(first.logs.some(l => l.event === 'round-sent'), JSON.stringify(first.logs));
  first.reservations.close();
  const lines = readFileSync(path, 'utf8').trim().split('\n').slice(1).map(l => JSON.parse(l.split(':').slice(2).join(':')));
  assert.equal(lines.length, 2);
  assert.ok(lines.every(l => l.hash.length === 64 && l.bytes.length === 512));
  // A restarted publisher sees stale (empty) Devnet records and a snapshot with the SAME block time: refused.
  const second = await start('restart-b', fakeDevnet({send: () => 'sig'}), {reservations: openReservations(path, {program: PROGRAM})});
  await second.publisher.round(MINT);
  assert.ok(second.logs.some(l => l.event === 'round-refused-locally' && l.problems.some(p => /reservation-holds-different-bytes/.test(p))), JSON.stringify(second.logs));
  assert.equal(second.signer.signatures, 0);
  second.reservations.close();
  // A strictly newer time is accepted.
  const third = await start('restart-c', fakeDevnet({send: () => 'sig'}), {reservations: openReservations(path, {program: PROGRAM}),
    mainnet: makeMainnet({blockTime: 1_760_000_001}), now: () => NOW + 1000});
  await third.publisher.round(MINT);
  assert.ok(third.logs.some(l => l.event === 'round-sent'), JSON.stringify(third.logs));
  third.reservations.close();
});

test('the last gate re-reads the clock: an old context, a moved-back clock and a passed deadline refuse before any signature', async () => {
  let clock = NOW;
  const later = await start('late', fakeDevnet({send: () => 'sig', onBlockhash: () => { clock = NOW + 60_000; }}), {now: () => clock});
  await later.publisher.round(MINT);
  assert.ok(later.logs.some(l => l.event === 'round-refused-locally' && l.problems.some(p => /context-too-old/.test(p))), JSON.stringify(later.logs));
  assert.equal(later.signer.signatures, 0);

  clock = NOW;
  let blockTime = 1_760_000_000;
  const back = await start('back', fakeDevnet({send: () => 'sig', status: () => ({confirmationStatus: 'finalized', err: null})}), {now: () => clock, mainnet: makeMainnet({blockTime: () => blockTime})});
  await back.publisher.round(MINT);
  assert.ok(back.logs.some(l => l.event === 'round-sent'));
  clock = NOW - 1000;
  blockTime = 1_760_000_001;
  await back.publisher.round(MINT);
  assert.ok(back.logs.some(l => l.event === 'round-refused-locally' && l.problems.includes('clock-behind-last-signature')), JSON.stringify(back.logs.slice(-2)));

  const past = await start('deadline', fakeDevnet({send: () => 'sig'}));
  await past.publisher.round(MINT, {deadlineAt: NOW - 1});
  assert.ok(past.logs.some(l => l.event === 'round-refused-locally' && l.problems.includes('deadline-passed')), JSON.stringify(past.logs));
  assert.equal(past.signer.signatures, 0);
});

test('reconciliation binds expiry to ONE finalized bank (getEpochInfo) read before the lookup, which must be at least as new', async () => {
  const order = [];
  let lookupSlot = 4_000;
  const base = fakeDevnet({send: () => new Error('transport'), height: () => 200});
  const devnet = {calls: base.calls, rpc: async (method, params) => {
    order.push(method);
    if (method === 'getSignatureStatuses') return {context: {slot: lookupSlot}, value: [null]};
    return base.rpc(method, params);
  }};
  const run = await start('order', devnet);
  await run.publisher.round(MINT);
  const [packet] = run.journal.unresolved(MINT);
  order.length = 0;
  await run.publisher.reconcile(MINT);
  assert.deepEqual(order, ['getEpochInfo', 'getSignatureStatuses'], 'one finalized read, then the lookup');
  assert.equal(run.journal.packets.get(packet.id).status, 'send-error', 'a lookup older than the finalized bank declares no absence');
  lookupSlot = 5_000;
  await run.publisher.reconcile(MINT);
  assert.equal(run.journal.packets.get(packet.id).status, 'expired');
});

test('the admission policy comes from the manifest and is never defaulted', () => {
  assert.deepEqual(admissionPolicy(terms), {minimumVenues: 2, minimumQuoteUsdTogether: 15_000, venues: ['orca', 'raydium', 'meteora']});
  const bare = structuredClone(generation);
  delete bare.terms.admission;
  const unconfigured = loadFeedTerms(bare);
  assert.equal(unconfigured.admission, null);
  assert.throws(() => admissionPolicy(unconfigured), /terms\.admission is missing/);
  assert.throws(() => createPublisher({config: {}, terms: unconfigured, deps: {}}), /admission/);
  for (const bad of [{minimumVenues: 1, minimumQuoteUsdTogether: 15_000}, {minimumVenues: 4, minimumQuoteUsdTogether: 15_000},
    {minimumVenues: 2, minimumQuoteUsdTogether: 0}, {minimumVenues: 2}]) {
    const g = structuredClone(generation);
    g.terms.admission = bad;
    assert.throws(() => loadFeedTerms(g), /admission/);
  }
});


test('B3: a slow reservation write cannot let a 42-second-old observation be signed', async () => {
  let clock = NOW;
  const inner = memoryReservations({program: PROGRAM});
  const slow = {...inner, reserve(o, bytes) { inner.reserve(o, bytes); clock += 42_000; }};
  const run = await start('slow-reserve', fakeDevnet({send: () => 'sig'}), {now: () => clock, reservations: slow});
  await run.publisher.round(MINT, {deadlineAt: NOW + 120_000});
  const line = run.logs.find(l => l.event === 'round-refused-locally');
  assert.ok(line, JSON.stringify(run.logs));
  assert.ok(line.problems.some(p => /mainnet-read-too-old|context-too-old/.test(p)), line.problems.join());
  assert.equal(run.signer.signatures, 0, 'nothing signed after the delay');
  assert.ok(inner.watermark(1, MINT), 'the reservation stays and only forbids different bytes');
});

test('B3: the gate runs before every signature, so a clock that jumps between two signatures stops the second', async () => {
  let clock = NOW;
  const run = await start('between', fakeDevnet({send: () => 'sig'}), {now: () => clock});
  let signatures = 0;
  const real = run.signer.sign.bind(run.signer);
  run.signer.sign = message => { const out = real(message); if (++signatures === 1) clock += 42_000; return out; };
  await run.publisher.round(MINT, {deadlineAt: NOW + 120_000});
  assert.equal(signatures, 1, 'the first signature was valid; the second is refused by its own gate');
  assert.ok(run.logs.some(l => l.event === 'round-refused-locally'));
  assert.ok(!run.logs.some(l => l.event === 'round-sent'));
});

test('B4: a round that crosses the depth-evidence expiry signs nothing; the captured evidence is rechecked, not live depth', async () => {
  const store = memoryAdmissionStore();
  let clock = NOW;
  const run = await start('cross-expiry', fakeDevnet({send: () => 'sig', onBlockhash: () => { clock = Number((BigInt(store.get(MINT).expiresAt) + 31n) * 1000n); }}), {now: () => clock, store});
  await run.publisher.round(MINT, {deadlineAt: Infinity});
  const line = run.logs.find(l => l.event === 'round-refused-locally');
  assert.ok(line, JSON.stringify(run.logs));
  assert.ok(line.problems.includes('depth-evidence-expired'), line.problems.join());
  assert.equal(run.signer.signatures, 0);
});

test('evidence time: validity starts at the depth snapshot, not at receipt; evidence 86,401 s old signs nothing', async () => {
  const store = memoryAdmissionStore();
  let depthBlockTime = 1_760_000_000 - 40;
  const lateBank = makeMainnet({blockTime: () => depthBlockTime});
  const stale = await start('stale-depth', fakeDevnet({send: () => 'sig'}), {store, mainnet: lateBank});
  assert.ok(stale.logs.some(l => l.event === 'admission-failed' && l.reason === 'depth-snapshot-stale'), JSON.stringify(stale.logs));
  assert.equal(store.get(MINT), null, 'a snapshot older than the reader freshness limit is not admitted');

  depthBlockTime = 1_760_000_000 - 20;
  const fresh = await start('fresh-depth', fakeDevnet({send: () => 'sig'}), {store, mainnet: lateBank});
  const record = store.get(MINT);
  assert.equal(record.admittedAt, String(depthBlockTime));
  assert.equal(record.expiresAt, String(depthBlockTime + 86_400));
  // The price snapshot is now 86,401 s after the depth snapshot: its observation time is past the expiry.
  depthBlockTime = 1_760_000_000 - 20 + 86_401;
  const clock = depthBlockTime * 1000 + 2000;
  const run = await start('probe', fakeDevnet({send: () => 'sig'}), {store, mainnet: lateBank, now: () => clock, preAdmit: false});
  await run.publisher.round(MINT, {deadlineAt: Infinity});
  assert.equal(run.signer.signatures, 0, 'nothing signed on expired evidence');
  assert.ok(run.logs.some(l => l.event === 'round-refused-locally' && l.problems.includes('depth-evidence-expired')) ||
    run.logs.some(l => l.event === 'round-skipped' && l.reason === 'depth-evidence-expired'), JSON.stringify(run.logs));
  void fresh;
});

test('a depth snapshot dated after the current time is not admitted: the 24 hours never start in the future', async () => {
  const nowSeconds = Math.floor(NOW / 1000);
  const allowance = Number(POLICY.maxFutureSeconds);
  assert.ok(allowance > 0 && allowance < READER_FRESHNESS_SECONDS, 'the allowance stays inside the margin every signature keeps before expiry');
  let depthBlockTime = nowSeconds + allowance;
  const bank = makeMainnet({blockTime: () => depthBlockTime});
  const store = memoryAdmissionStore();
  const edge = await start('future-edge', fakeDevnet({send: () => 'sig'}), {store, mainnet: bank});
  assert.ok(edge.logs.some(l => l.event === 'admission-recorded'), JSON.stringify(edge.logs));
  const good = store.get(MINT);
  assert.equal(good.expiresAt, String(nowSeconds + allowance + 86_400), 'exactly at the allowance is admitted');

  // One second past the allowance is refused, and the refused snapshot does not replace the good evidence.
  depthBlockTime = nowSeconds + allowance + 1;
  await edge.publisher.admit(MINT);
  assert.ok(edge.logs.some(l => l.event === 'admission-failed' && l.reason === 'depth-snapshot-ahead-of-clock'), JSON.stringify(edge.logs));
  assert.deepEqual(store.get(MINT), good);

  // A reader or clock fault a day ahead, then ordinary fresh prices: no evidence, so nothing is signed.
  let faulty = nowSeconds + 86_400;
  const ahead = await start('future-day', fakeDevnet({send: () => 'sig'}), {mainnet: makeMainnet({blockTime: () => faulty})});
  assert.ok(ahead.logs.some(l => l.event === 'admission-failed' && l.reason === 'depth-snapshot-ahead-of-clock'), JSON.stringify(ahead.logs));
  assert.equal(ahead.store.get(MINT), null);
  faulty = nowSeconds - 2;
  await ahead.publisher.round(MINT);
  assert.ok(ahead.logs.some(l => l.event === 'round-skipped' && l.reason === 'no-admission'), JSON.stringify(ahead.logs));
  assert.equal(ahead.signer.signatures, 0);
  assert.equal(ahead.journal.packets.size, 0);
});

test('a persistence failure is fatal: no signing call follows, a retry stays refused, the error carries fatal', async () => {
  const dirPath = join(dir, 'fatal.reservations');
  let writes = 0;
  const reservations = openReservations(dirPath, {program: PROGRAM, io: {writeSync(fd, buffer, offset, length) {
    if (++writes === 3) { writeSync(fd, buffer, offset, Math.min(20, length)); throw new Error('EIO'); }
    return writeSync(fd, buffer, offset, length);
  }}});
  const run = await start('fatal', fakeDevnet({send: () => 'sig'}), {reservations, mainnet: makeMainnet({blockTime: () => 1_760_000_000})});
  await assert.rejects(run.publisher.round(MINT, {deadlineAt: Infinity}), error => error.fatal === true);
  assert.equal(run.signer.signatures, 0);
  await assert.rejects(run.publisher.round(MINT, {deadlineAt: Infinity}), error => error.fatal === true);
  assert.equal(run.signer.signatures, 0, 'the retry signs nothing either');
  assert.ok(!run.logs.some(l => l.event === 'round-sent'));
  reservations.close();
});

// The reviewer's probe and its boundary. Evidence expires at E; a price snapshot at E-31 signed with the clock at E-31
// leaves exactly the 30 s allowance; one more second of awaited work (the blockhash wait) must stop every signing call.
let probeCount = 0;
async function expiryProbe(advanceSeconds) {
  const id = ++probeCount;
  const store = memoryAdmissionStore();
  let depthBlockTime = 1_760_000_000 - 20;
  const bank = makeMainnet({blockTime: () => depthBlockTime});
  await start(`probe-admit-${id}`, fakeDevnet({send: () => 'sig'}), {store, mainnet: bank});
  const expiry = Number(store.get(MINT).expiresAt);
  depthBlockTime = expiry - 31;
  let clock = (expiry - 31) * 1000;
  const devnet = fakeDevnet({send: () => 'sig', onBlockhash: () => { clock += advanceSeconds * 1000; }, blockTime: () => Math.floor(clock / 1000) + 1});
  const run = await start(`probe-sign-${id}`, devnet, {store, mainnet: bank, now: () => clock, preAdmit: false});
  await run.publisher.round(MINT, {deadlineAt: Infinity});
  return run;
}

test('expiry gate: with no time passing the signature is allowed at expiry minus 31 s', async () => {
  const run = await expiryProbe(0);
  assert.equal(run.signer.signatures, 3);
  assert.ok(run.logs.some(l => l.event === 'round-sent'), JSON.stringify(run.logs));
});

test('expiry gate: the allowance shortens validity; time advancing to exactly expiry minus 30 s during the blockhash wait signs nothing', async () => {
  const run = await expiryProbe(1);
  assert.equal(run.signer.signatures, 0, 'zero signing calls at the boundary');
  assert.ok(run.logs.some(l => l.event === 'round-refused-locally' && l.problems.includes('depth-evidence-expired')), JSON.stringify(run.logs));
  const two = await expiryProbe(2);
  assert.equal(two.signer.signatures, 0, 'the reviewer probe: two seconds advance, zero signing calls');
  assert.ok(!two.logs.some(l => l.event === 'round-sent'));
});
