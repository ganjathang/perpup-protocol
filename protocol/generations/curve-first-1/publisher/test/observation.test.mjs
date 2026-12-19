// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {loadFeedTerms, readGeneration} from '../src/feed-terms.mjs';
import {pairLayouts} from '../../../../mainnet-constants.mjs';
import {decodeBase58, encodeAddress} from '../src/message.mjs';
import {
  POLICY, aggregateProblems, buildObservations, chooseAdmission, chooseVenues, confidenceE6, feedVenueFor, observationProblems, poolProblems,
  predictMarketFeed, priceE6FromE12,
} from '../src/observation.mjs';
import {createHash as testHash} from 'node:crypto';
import {encodeAddress as testAddress} from '../src/message.mjs';
import {MAINNET_USDC_MINT} from '../../../../mainnet-constants.mjs';
import {WRAPPED_SOL} from '../../../../mainnet-constants.mjs';
const testAddr = label => testAddress(testHash('sha256').update(`perpup publisher test address: ${label}`).digest());
const TEST_ADDR_A = testAddr('a');
const TEST_ADDR_B = testAddr('b');
const TEST_ADDR_C = testAddr('c');
const TEST_ADDR_D = testAddr('d');

const generation = readGeneration();
const terms = loadFeedTerms(generation);
const USDC = MAINNET_USDC_MINT;
const MINT = WRAPPED_SOL;
const POOLS = {orca: TEST_ADDR_A, raydium: TEST_ADDR_B,
  'raydium-v4': TEST_ADDR_C, meteora: TEST_ADDR_D};
const k = byte => Buffer.alloc(32, byte);

function snapshot(overrides = {}) {
  return {status: 'snapshot-agrees', reservesPass: true, priceDecimals: 12, slot: 300_000_000, blockTime: 1_760_000_000,
    baseDecimals: 9, maxObservedDeviationBps: '12', sources: [
      {venue: 'orca', pool: POOLS.orca, price: '150123456789012', quoteMint: USDC, quoteReserveAtoms: '9000000000000', quoteUsdMicros: '9000000000000'},
      {venue: 'raydium', pool: POOLS.raydium, price: '150200000000000', quoteMint: USDC, quoteReserveAtoms: '2000000000000', quoteUsdMicros: '2000000000000'},
      {venue: 'meteora', pool: POOLS.meteora, price: '150100000000000', quoteMint: USDC, quoteReserveAtoms: '5000000000000', quoteUsdMicros: '5000000000000'}],
    ...overrides};
}

test('qualification venues map to the FEED registry by DEX program, not by name', () => {
  assert.equal(feedVenueFor('orca', terms).id, 1);
  assert.equal(feedVenueFor('raydium', terms).id, 2);
  assert.equal(feedVenueFor('meteora', terms).id, 3);
  assert.equal(feedVenueFor('raydium-v4', terms), null, 'Raydium AMM v4 is not a registered FEED venue');
  assert.equal(feedVenueFor('raydium-cpmm', terms), null);
  assert.equal(feedVenueFor('unknown', terms), null);
});

test('price E12 to E6 rounds half up; confidence is the index rule plus one atom', () => {
  assert.equal(priceE6FromE12('150123456789012'), 150123457n);
  assert.equal(priceE6FromE12('150123456499999'), 150123456n);
  assert.equal(priceE6FromE12('400000'), 0n);
  assert.equal(confidenceE6(150_000_000n, '12'), 180_001n);
  assert.equal(confidenceE6(150_000_001n, '12'), 180_002n, 'rounded up');
  assert.equal(confidenceE6(150_000_000n, '0'), 1n);
});

test('chooseVenues takes the two deepest registered USDC venues and honours record pool bindings', () => {
  const {chosen} = chooseVenues(snapshot(), terms);
  assert.deepEqual(chosen.map(c => c.feedVenue.id), [1, 3]);
  const v4 = snapshot();
  v4.sources[0] = {...v4.sources[0], venue: 'raydium-v4', pool: POOLS['raydium-v4']};
  const r = chooseVenues(v4, terms);
  assert.deepEqual(r.chosen.map(c => c.feedVenue.id), [3, 2]);
  assert.equal(r.skipped[0].reason, 'venue-not-registered');
  const bound = new Map([[1, {pool: k(9), baseDecimals: 9}]]);
  const b = chooseVenues(snapshot(), terms, bound);
  assert.deepEqual(b.chosen.map(c => c.feedVenue.id), [3, 2]);
  assert.equal(b.skipped[0].reason, 'record-bound-to-other-pool');
  const decimals = chooseVenues(snapshot(), terms, new Map([[1, {pool: decodeBase58(POOLS.orca), baseDecimals: 6}]]));
  assert.equal(decimals.skipped[0].reason, 'record-decimals-differ');
  const sol = snapshot();
  sol.sources[2] = {...sol.sources[2], quoteMint: MINT};
  assert.deepEqual(chooseVenues(sol, terms).chosen.map(c => c.feedVenue.id), [1, 2]);
});

function observations(signedSlot = 1_000n) {
  const s = snapshot();
  return buildObservations({snapshot: s, chosen: chooseVenues(s, terms).chosen, terms, program: k(2), mint: MINT, signedSlot});
}
const ctx = (extra = {}) => ({terms, devnetSlot: 1_000n, devnetTime: 1_760_000_003n, nowSeconds: 1_760_000_002, ...extra});

test('buildObservations fills every signed field from the snapshot and FEED terms', () => {
  const [a, b] = observations();
  assert.equal(a.venue, 1);
  assert.deepEqual(a.dex, terms.venues[0].dex);
  assert.deepEqual(a.pool, decodeBase58(POOLS.orca));
  assert.deepEqual(a.quoteMint, terms.quoteMint);
  assert.deepEqual(a.genesis, terms.genesis);
  assert.equal(a.quoteDecimals, terms.quoteDecimals);
  assert.deepEqual([a.price, a.conf, a.obsSlot, a.obsTime, a.signedSlot], [150123457n, 180150n, 300_000_000n, 1_760_000_000n, 1_000n]);
  assert.equal(b.venue, 3);
  assert.throws(() => buildObservations({snapshot: {...snapshot(), status: 'insufficient-reserves'}, chosen: [], terms, program: k(2), mint: MINT, signedSlot: 1n}));
  assert.throws(() => buildObservations({snapshot: {...snapshot(), reservesPass: false}, chosen: [], terms, program: k(2), mint: MINT, signedSlot: 1n}));
});

test('observationProblems mirrors each FEED Observe refusal and the read-age policy', () => {
  const [a] = observations();
  assert.deepEqual(observationProblems(a, ctx()), []);
  const cases = [
    [{price: 0n}, {}, 'price-out-of-range'],
    [{price: terms.maxPriceE6 + 1n, conf: 0n}, {}, 'price-out-of-range'],
    [{conf: a.price + 1n}, {}, 'confidence-above-price'],
    [{quoteDecimals: 9}, {}, 'pair-mismatch'],
    [{venue: 9}, {}, 'venue-not-registered'],
    [{dex: terms.venues[1].dex}, {}, 'venue-not-registered'],
    [{signedSlot: 1_001n}, {}, 'signed-slot-ahead'],
    [{}, {devnetTime: a.obsTime - terms.maxClockSkewSeconds - 1n}, 'observation-ahead-of-devnet'],
    [{}, {devnetTime: a.obsTime + terms.maxObservationAgeSeconds - POLICY.landingBudgetSeconds + 1n, nowSeconds: 1_760_000_000}, 'observation-too-old-for-devnet'],
    [{}, {nowSeconds: 1_760_000_000 + Number(POLICY.maxReadAgeSeconds) + 1}, 'mainnet-read-too-old'],
    [{obsTime: 1_760_000_005n}, {devnetTime: 1_760_000_005n}, 'observation-ahead-of-real-time'],
    [{conf: a.price * terms.maxConfBps / 10_000n + 1n}, {}, 'confidence-above-limit'],
    [{}, {devnetSlot: a.signedSlot + terms.maxAgeSlots + 1n}, 'signed-slot-too-old'],
  ];
  for (const [change, context, expected] of cases) {
    assert.ok(observationProblems({...a, ...change}, ctx(context)).includes(expected), expected);
  }
  const record = {mint: a.mint, venue: a.venue, pool: a.pool, baseDecimals: 9, quoteMint: a.quoteMint, quoteDecimals: a.quoteDecimals, obsSlot: a.obsSlot - 1n, obsTime: a.obsTime - 1n, signedSlot: a.signedSlot};
  assert.deepEqual(observationProblems(a, ctx({record})), []);
  // Order is the signed Mainnet time (strict) and the signed Devnet slot (non-decreasing); the Mainnet slot is not ordered.
  assert.deepEqual(observationProblems(a, ctx({record: {...record, obsSlot: a.obsSlot + 5n}})), []);
  assert.ok(observationProblems(a, ctx({record: {...record, obsTime: a.obsTime}})).includes('not-newer-than-record'));
  assert.ok(observationProblems(a, ctx({record: {...record, obsTime: a.obsTime + 1n}})).includes('not-newer-than-record'));
  assert.ok(observationProblems(a, ctx({record: {...record, signedSlot: a.signedSlot + 1n}})).includes('not-newer-than-record'));
  assert.ok(observationProblems(a, ctx({record: {...record, pool: k(1)}})).includes('record-pool-mismatch'));
  assert.ok(observationProblems(a, ctx({record: {...record, baseDecimals: 6}})).includes('record-decimals-mismatch'));
  assert.ok(observationProblems(a, ctx({record: {...record, quoteMint: k(1)}})).includes('record-pair-mismatch'));
  assert.ok(observationProblems(a, ctx({record: {...record, quoteDecimals: 9}})).includes('record-pair-mismatch'));
  assert.ok(observationProblems(a, ctx({record: {...record, venue: a.venue + 1}})).includes('record-venue-mismatch'));
});

test('FEED bounds come from feed-constants.mjs, not from optional manifest keys', async () => {
  const {feedConstants} = await import('../../sources/feed/feed-constants.mjs');
  const c = feedConstants(generation, 'draft');
  assert.equal(terms.maxConfBps, c.maxConfBps);
  assert.equal(terms.maxConfBps, 500n);
  for (const k of ['maxAgeSlots', 'maxObservationAgeSeconds', 'maxClockSkewSeconds', 'priceAgreementBps']) assert.equal(terms[k], c[k], k);
  assert.deepEqual(terms.venues.map(v => v.id), c.venues.map(v => Number(v.id)));
  assert.equal(terms.quoteDecimals, Number(c.quoteDecimals));
});

test('chooseVenues publishes the deepest agreeing pair when one venue diverges, and none when no two agree', () => {
  const outlier = snapshot({status: 'sources-diverge'});
  outlier.sources[0] = {...outlier.sources[0], price: '180000000000000'}; // the deepest venue is the outlier
  const r = chooseVenues(outlier, terms);
  assert.deepEqual(r.chosen.map(c => c.feedVenue.id), [3, 2]);
  const obs = buildObservations({snapshot: outlier, chosen: r.chosen, terms, program: k(2), mint: MINT, signedSlot: 1_000n});
  assert.ok(obs[0].conf * 10_000n <= obs[0].price * terms.maxConfBps, 'the outlier does not widen the confidence');
  const none = snapshot({status: 'sources-diverge'});
  none.sources[1] = {...none.sources[1], price: '170000000000000'};
  none.sources[2] = {...none.sources[2], price: '190000000000000'};
  none.sources[0] = {...none.sources[0], price: '150000000000000'};
  const n = chooseVenues(none, terms);
  assert.deepEqual(n.chosen, []);
  assert.ok(n.skipped.some(x => x.reason === 'no-two-venues-agree'));
  const one = snapshot();
  one.sources = [one.sources[0]];
  assert.deepEqual(chooseVenues(one, terms).chosen, [], 'one venue alone is never published');
});

const b64 = bytes => [Buffer.from(bytes).toString('base64'), 'base64'];
function poolFixture(venueName = 'orca') {
  const layout = pairLayouts[venueName];
  const venue = feedVenueFor(venueName, terms);
  const pool = Buffer.alloc(layout.size);
  decodeBase58(MINT).copy(pool, layout.mints[0]);
  terms.quoteMint.copy(pool, layout.mints[1]);
  const mintAccount = decimals => { const d = Buffer.alloc(82); d[44] = decimals; return {owner: TOKEN, data: b64(d)}; };
  return {source: {venue: venueName}, venue, mint: MINT, baseDecimals: 9, terms,
    accounts: {pool: {owner: encodeAddress(venue.dex), data: b64(pool)}, baseMint: mintAccount(9), quoteMint: mintAccount(6)}};
}
const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';

test('poolProblems gates the first observation on owner, size, mint pair and decimals', () => {
  assert.deepEqual(poolProblems(poolFixture()), []);
  const wrongOwner = poolFixture();
  wrongOwner.accounts.pool = {...wrongOwner.accounts.pool, owner: TOKEN};
  assert.ok(poolProblems(wrongOwner).includes('pool-not-owned-by-venue-program'));
  const other = poolFixture();
  other.mint = POOLS.orca;
  assert.ok(poolProblems(other).includes('pool-mints-not-the-pair'));
  const base = poolFixture();
  base.baseDecimals = 6;
  assert.ok(poolProblems(base).includes('base-decimals-mismatch'));
  const quote = poolFixture();
  quote.accounts.quoteMint = {owner: TOKEN, data: b64(Buffer.alloc(82, 0))};
  assert.ok(poolProblems(quote).includes('quote-decimals-mismatch'));
  const short = poolFixture();
  short.accounts.pool = {...short.accounts.pool, data: b64(Buffer.alloc(10))};
  assert.ok(poolProblems(short).includes('pool-size-mismatch'));
  const missing = poolFixture();
  missing.accounts.pool = null;
  assert.ok(poolProblems(missing).includes('pool-not-owned-by-venue-program'));
  for (const name of ['raydium', 'meteora']) assert.deepEqual(poolProblems(poolFixture(name)), [], name);
});

test('predictMarketFeed equals the FEED tests expected Aggregate values', () => {
  // feed_tests.rs feed_aggregate_writes_the_pyth_layout_from_two_fresh_venues.
  const a = {price: 200_000_000n, conf: 150_000n, obsTime: 100n};
  const b = {price: 201_000_001n, conf: 90_000n, obsTime: 97n};
  assert.deepEqual(predictMarketFeed(a, b), {price: 200_000_000n + 1_000_001n / 2n, conf: 150_000n + (1_000_001n - 1_000_001n / 2n), publishTime: 97n});
  assert.deepEqual(predictMarketFeed(b, a), predictMarketFeed(a, b));
});

test('aggregateProblems: agreement band boundary, distinct venues and pools, equal decimals, advancing time', () => {
  const [a, b] = observations();
  assert.deepEqual(aggregateProblems(a, b, {terms, feed: null}), []);
  const band = a.price * terms.priceAgreementBps / 10_000n;
  assert.deepEqual(aggregateProblems(a, {...b, price: a.price + band}, {terms, feed: null}), []);
  assert.ok(aggregateProblems(a, {...b, price: a.price + band + 1n}, {terms, feed: null}).includes('venues-disagree'));
  assert.ok(aggregateProblems(a, {...b, venue: a.venue}, {terms, feed: null}).includes('same-venue'));
  assert.ok(aggregateProblems(a, {...b, pool: a.pool}, {terms, feed: null}).includes('same-pool'));
  assert.ok(aggregateProblems(a, {...b, baseDecimals: 6}, {terms, feed: null}).includes('decimals-differ'));
  assert.ok(aggregateProblems(a, b, {terms, feed: {publishTime: a.obsTime}}).includes('publish-time-not-advancing'));
  assert.deepEqual(aggregateProblems(a, b, {terms, feed: {publishTime: a.obsTime - 1n}}), []);
});

test('aggregateProblems: the exact stored aggregate is a no-op, a wide feed confidence is refused', () => {
  const [a, b] = observations();
  const keys = {a: k(7), b: k(8)};
  const feed = {publishTime: a.obsTime, recordA: k(7), recordB: k(8), obsTimeA: a.obsTime, obsTimeB: b.obsTime};
  assert.deepEqual(aggregateProblems(a, b, {terms, feed, keys}), []);
  const swapped = {...feed, recordA: k(8), recordB: k(7), obsTimeA: b.obsTime, obsTimeB: a.obsTime};
  assert.deepEqual(aggregateProblems(a, b, {terms, feed: swapped, keys}), []);
  assert.ok(aggregateProblems(a, b, {terms, feed: {...feed, obsTimeA: a.obsTime - 1n}, keys}).includes('publish-time-not-advancing'));
  assert.ok(aggregateProblems(a, b, {terms, feed: {...feed, recordB: k(9)}, keys}).includes('publish-time-not-advancing'));
  const wide = {...a, conf: a.price * terms.maxConfBps / 10_000n};
  assert.ok(aggregateProblems(wide, {...b, conf: wide.conf}, {terms, feed: null}).includes('feed-confidence-above-limit'));
});

test('admission: the agreeing venues must hold 15,000 USD together, and an outlier depth does not count', () => {
  const usd = n => String(BigInt(n) * 1_000_000n);
  const depth = (...d) => { const s = snapshot(); s.sources.forEach((x, i) => { x.quoteUsdMicros = usd(d[i]); x.quoteReserveAtoms = usd(d[i]); }); return s; };
  const ids = s => chooseAdmission(s, terms).admitted.map(c => c.feedVenue.id).sort();
  assert.deepEqual(ids(depth(9_000, 1_000, 7_000)), [1, 2, 3], 'the third agreeing venue is admitted without a depth requirement');
  assert.deepEqual(chooseAdmission(depth(9_000, 1_000, 7_000), terms).admitted.slice(0, 2).map(c => c.feedVenue.id), [1, 3], '9,000 + 7,000 admit');
  const shallow = chooseAdmission(depth(9_000, 1_000, 5_000), terms);
  assert.deepEqual(shallow.admitted, [], '9,000 + 5,000 admit nothing');
  assert.ok(shallow.skipped.some(x => x.reason === 'agreeing-venues-below-depth-floor'));
  const outlier = depth(90_000, 9_000, 5_000);
  outlier.sources[0].price = '190000000000000';
  const r = chooseAdmission(outlier, terms);
  assert.deepEqual(r.admitted, []);
  assert.ok(r.skipped.some(x => x.reason === 'agreeing-venues-below-depth-floor'), 'the 90,000 USD outlier does not lift the pair');
  assert.deepEqual(chooseAdmission(depth(9_000, 6_000, 1), terms).admitted.slice(0, 2).map(c => c.feedVenue.id), [1, 2], 'exactly 15,000 passes');
  const one = snapshot();
  one.sources = [one.sources[0]];
  assert.ok(chooseAdmission(one, terms).skipped.some(x => x.reason === 'fewer-than-two-venues'));
});

const admittedOf = (s, pairs, depth = 9_000_000_000n) => ({venues: new Map(s.sources.map(x => [feedVenueFor(x.venue, terms).id, {pool: x.pool, depthMicros: depth}])), pairs});

test('publication has no depth check: an admitted pair is chosen whatever the current depth, and only admitted pairs publish', () => {
  const s = snapshot();
  s.sources.forEach(x => { x.quoteUsdMicros = '1'; x.quoteReserveAtoms = '1'; });
  assert.equal(chooseVenues(s, terms, new Map(), admittedOf(s, [[1, 2], [1, 3], [2, 3]])).chosen.length, 2);
  const onlyOrca = {venues: new Map([[1, {pool: s.sources[0].pool, depthMicros: 1n}]]), pairs: [[1, 2]]};
  const r = chooseVenues(s, terms, new Map(), onlyOrca);
  assert.deepEqual(r.chosen, []);
  assert.equal(r.skipped.filter(x => x.reason === 'not-admitted').length, 2);
  const wrongPool = admittedOf(s, [[1, 2]]);
  wrongPool.venues.set(1, {pool: 'OtherPool', depthMicros: 1n});
  assert.ok(chooseVenues(s, terms, new Map(), wrongPool).skipped.some(x => x.reason === 'not-admitted' && x.venue === 1));
});

test('B6: with depths 15,000 / 1 / 1 only the pairs containing A qualified; losing A leaves B+C unpublishable', () => {
  const usd = n => String(BigInt(n) * 1_000_000n);
  const s = snapshot();
  [15_000, 1, 1].forEach((d, i) => { s.sources[i].quoteUsdMicros = usd(d); s.sources[i].quoteReserveAtoms = usd(d); });
  const admission = chooseAdmission(s, terms);
  assert.deepEqual(admission.admitted.map(c => c.feedVenue.id), [1, 2, 3]);
  assert.deepEqual(admission.pairs, [[1, 2], [1, 3]], 'B+C never held the floor together');
  assert.equal(admission.depthMicros, 15_001_000_000n);
  const view = {venues: new Map(admission.admitted.map(c => [c.feedVenue.id, {pool: c.pool, depthMicros: c.depthMicros}])), pairs: admission.pairs};
  assert.deepEqual(chooseVenues(s, terms, new Map(), view).chosen.map(c => c.feedVenue.id), [1, 2], 'with A present the deepest admitted pair publishes');
  const withoutA = {...s, sources: s.sources.slice(1)};
  const r = chooseVenues(withoutA, terms, new Map(), view);
  assert.deepEqual(r.chosen, []);
  assert.ok(r.skipped.some(x => x.reason === 'no-admitted-pair-available'), JSON.stringify(r.skipped));
  const aDisagrees = snapshot();
  [15_000, 1, 1].forEach((d, i) => { aDisagrees.sources[i].quoteUsdMicros = usd(d); });
  aDisagrees.sources[0].price = '190000000000000';
  assert.deepEqual(chooseVenues(aDisagrees, terms, new Map(), view).chosen, [], 'a diverging A cannot be replaced by B+C');
});
