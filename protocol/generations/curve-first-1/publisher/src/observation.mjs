// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Pure core: which pools represent which FEED venue, the price and confidence the publisher signs, and every
// local check that mirrors a FEED refusal (so a transaction FEED would reject is never paid for).
import {pairLayouts} from '../../../../mainnet-constants.mjs';
import {MSG_LEN, decodeBase58, encodeAddress, key32} from './message.mjs';

// Publisher policy (not FEED rules), following the qualification index rule.
export const POLICY = Object.freeze({
  maxReadAgeSeconds: 10n,     // refuse a Mainnet read older than this when signing
  landingBudgetSeconds: 10n,  // time left for the transaction to land inside FEED's observation age bound
  maxContextAgeSeconds: 5n,   // age of the Devnet context (slot, records) at the moment of signing
  maxFutureSeconds: 2n,       // local clock tolerance: never sign a time ahead of real Mainnet time
  snapshotPriceDecimals: 12,  // qualification spot-index price scale
  feedPriceDecimals: 6,       // FEED price scale (quote E6 per whole base token)
});

const BPS = 10_000n;

/** The FEED registry entry whose DEX program owns the qualification venue's pools, or null. */
export function feedVenueFor(sourceVenue, terms) {
  const owner = pairLayouts[sourceVenue]?.owner;
  if (!owner) return null;
  const dex = decodeBase58(owner);
  return terms.venues.find(v => v.dex.equals(dex)) ?? null;
}

const TOKEN_PROGRAMS = new Set(['TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb']);

const accountBytes = account => {
  const [encoded, encoding] = Array.isArray(account?.data) ? account.data : [];
  return encoding === 'base64' && typeof encoded === 'string' ? Buffer.from(encoded, 'base64') : null;
};

/**
 * First-observation gate. FEED pins a record's pool and base decimals with the first relayed signature, forever,
 * and any relayer can relay it, so these facts are read straight from the Mainnet accounts again, independent of
 * the snapshot, before the first signature for a (venue, mint): the pool is owned by the venue's registered DEX
 * program, has that venue's account size, names exactly the (base, quote) mints, and the mint accounts are token
 * mints with the decimals about to be signed. Returns problem strings; empty means the pool may be signed.
 */
export function poolProblems({source, venue, mint, baseDecimals, accounts, terms}) {
  const p = [];
  const layout = pairLayouts[source.venue];
  const pool = accounts.pool;
  if (!layout || !pool || pool.owner !== encodeAddress(venue.dex) || layout.owner !== pool.owner) p.push('pool-not-owned-by-venue-program');
  const data = accountBytes(pool);
  if (!layout || !data || data.length !== layout.size) p.push('pool-size-mismatch');
  else {
    const mints = layout.mints.map(o => data.subarray(o, o + 32));
    const holds = key => mints.some(m => m.equals(key));
    if (!holds(key32(mint, 'mint')) || !holds(terms.quoteMint) || mints[0].equals(mints[1])) p.push('pool-mints-not-the-pair');
  }
  const base = accountBytes(accounts.baseMint);
  if (!TOKEN_PROGRAMS.has(accounts.baseMint?.owner) || !base || base.length < 82 || base[44] !== baseDecimals) p.push('base-decimals-mismatch');
  const quote = accountBytes(accounts.quoteMint);
  if (!TOKEN_PROGRAMS.has(accounts.quoteMint?.owner) || !quote || quote.length < 82 || quote[44] !== terms.quoteDecimals) p.push('quote-decimals-mismatch');
  return p;
}

/** USDC E12 (spot-index) to E6, rounded half up. */
export function priceE6FromE12(priceE12) {
  const scale = 10n ** BigInt(POLICY.snapshotPriceDecimals - POLICY.feedPriceDecimals);
  return (BigInt(priceE12) + scale / 2n) / scale;
}

/**
 * Confidence rule: the qualification index's own rule (the Mainnet asset-index policy, not published: price x the snapshot's largest
 * deviation of a venue from the median, rounded up), applied to each venue's price, plus one atom
 * for the E12 to E6 rounding. Depth is a gate, not a term: the admission rule sums the depth of the agreeing venues and the snapshot rechecks the
 * reserve floors.
 */
export function confidenceE6(priceE6, deviationBps) {
  const bps = BigInt(deviationBps);
  return (priceE6 * bps + BPS - 1n) / BPS + 1n;
}

/** Both prices within FEED's agreement band of the lower one (Feed.lean requireAgreement, floor division). */
export function pricesAgree(priceA, priceB, terms) {
  const lo = priceA < priceB ? priceA : priceB;
  const hi = priceA < priceB ? priceB : priceA;
  return hi - lo <= lo * terms.priceAgreementBps / BPS;
}

function candidatesOf(snapshot, terms, records, skipped, admitted) {
  const candidates = [];
  for (const source of snapshot.sources ?? []) {
    const venue = feedVenueFor(source.venue, terms);
    if (!venue) { skipped.push({pool: source.pool, reason: 'venue-not-registered'}); continue; }
    if (!decodeBase58(source.quoteMint).equals(terms.quoteMint)) { skipped.push({pool: source.pool, reason: 'other-quote'}); continue; }
    const grant = admitted?.venues.get(venue.id);
    if (admitted && (!grant || grant.pool !== source.pool)) { skipped.push({pool: source.pool, venue: venue.id, reason: 'not-admitted'}); continue; }
    const record = records.get(venue.id);
    if (record && !record.pool.equals(decodeBase58(source.pool))) { skipped.push({pool: source.pool, venue: venue.id, reason: 'record-bound-to-other-pool'}); continue; }
    if (record && record.baseDecimals !== snapshot.baseDecimals) { skipped.push({pool: source.pool, venue: venue.id, reason: 'record-decimals-differ'}); continue; }
    candidates.push({...source, feedVenue: venue, depthMicros: BigInt(grant?.depthMicros ?? source.quoteUsdMicros ?? 0)});
  }
  candidates.sort((a, b) => (a.depthMicros === b.depthMicros ? a.feedVenue.id - b.feedVenue.id : a.depthMicros > b.depthMicros ? -1 : 1));
  return candidates.filter((c, i) => candidates.findIndex(d => d.feedVenue.id === c.feedVenue.id) === i);
}

const agree = (a, b, terms) => pricesAgree(priceE6FromE12(a.price), priceE6FromE12(b.price), terms);

/**
 * Picks the two venues to publish from one price snapshot. The admission rule has no depth check per price: only the admitted
 * PAIRS count (admission.mjs records which pairs held the depth floor together), deepest pair first, and the first
 * admitted pair whose fresh E6 prices agree within FEED's band is published. A venue that never qualified in a
 * pair cannot publish, and a shallow, failing or diverging extra venue never suppresses an agreeing admitted pair.
 * Records bound to another pool or other decimals are skipped (FEED binds a record to its first pool for life).
 * Without `admitted` every agreeing pair of the snapshot qualifies (dry tests of the pair rule only).
 */
export function chooseVenues(snapshot, terms, records = new Map(), admitted = null) {
  const skipped = [];
  const unique = candidatesOf(snapshot, terms, records, skipped, admitted);
  const byId = new Map(unique.map(c => [c.feedVenue.id, c]));
  const pairs = admitted ? admitted.pairs.map(([x, y]) => [byId.get(x), byId.get(y)]).filter(([x, y]) => x && y)
    .sort((p, q) => {
      const dp = p[0].depthMicros + p[1].depthMicros;
      const dq = q[0].depthMicros + q[1].depthMicros;
      return dp !== dq ? (dq > dp ? 1 : -1) : p[0].feedVenue.id - q[0].feedVenue.id || p[1].feedVenue.id - q[1].feedVenue.id;
    })
    : unique.flatMap((x, i) => unique.slice(i + 1).map(y => [x, y]));
  for (const [x, y] of pairs) if (agree(x, y, terms)) return {chosen: [x, y], skipped};
  skipped.push({reason: pairs.length >= 1 ? 'no-two-venues-agree' : 'no-admitted-pair-available'});
  return {chosen: [], skipped};
}

/**
 * Admission (depth evidence valid 24 hours, no depth check per price): the deepest pair of
 * registered venues that agree and hold `terms.admission.minimumQuoteUsdTogether` between them. A third registered
 * venue that agrees with one of them is admitted too, but only the pairs whose own summed depth reaches the floor
 * are recorded as publishable pairs: with depths 15,000 / 1 / 1, A+B and A+C qualify and B+C never does. Returns
 * the admitted venues, those pairs (venue id pairs) and the best pair's depth, or an empty set with the reason.
 */
export function chooseAdmission(snapshot, terms, records = new Map()) {
  const skipped = [];
  const unique = candidatesOf(snapshot, terms, records, skipped, null);
  const floor = BigInt(terms.admission.minimumQuoteUsdTogether) * 1_000_000n;
  let shallow = false;
  for (let i = 0; i < unique.length; i++) {
    for (let j = i + 1; j < unique.length; j++) {
      if (!agree(unique[i], unique[j], terms)) continue;
      if (unique[i].depthMicros + unique[j].depthMicros < floor) { shallow = true; continue; }
      const admitted = [unique[i], unique[j], ...unique.filter((c, k) => k !== i && k !== j && (agree(c, unique[i], terms) || agree(c, unique[j], terms)))];
      const pairs = admitted.flatMap((x, a) => admitted.slice(a + 1).map(y => [x, y])).filter(([x, y]) => x.depthMicros + y.depthMicros >= floor);
      const best = pairs.reduce((max, [x, y]) => (x.depthMicros + y.depthMicros > max ? x.depthMicros + y.depthMicros : max), 0n);
      return {admitted, pairs: pairs.map(([x, y]) => [x.feedVenue.id, y.feedVenue.id]), depthMicros: best, skipped};
    }
  }
  skipped.push({reason: shallow ? 'agreeing-venues-below-depth-floor' : unique.length >= 2 ? 'no-two-venues-agree' : 'fewer-than-two-venues'});
  return {admitted: [], pairs: [], depthMicros: 0n, skipped};
}

/** Basis points the chosen prices lie apart, relative to the lower one, rounded up. */
export function pairSpreadBps(priceA, priceB) {
  const lo = priceA < priceB ? priceA : priceB;
  const hi = priceA < priceB ? priceB : priceA;
  return ((hi - lo) * BPS + lo - 1n) / lo;
}

/**
 * A snapshot the publisher may sign from: the qualification three-venue index agrees, or exactly one thing failed
 * (a venue diverges from the median) while every pool passes the reserve floor. Depth failures never qualify.
 */
export function snapshotUsable(snapshot) {
  return snapshot.reservesPass === true && (snapshot.status === 'snapshot-agrees' || snapshot.status === 'sources-diverge');
}

/** The two observations to sign, from a snapshot that passed the qualification rules. */
export function buildObservations({snapshot, chosen, terms, program, mint, signedSlot}) {
  if (!snapshotUsable(snapshot) || snapshot.priceDecimals !== POLICY.snapshotPriceDecimals) {
    throw new Error(`snapshot not usable: ${snapshot.status}`);
  }
  // A three-venue snapshot that agrees uses its own largest deviation; when one venue diverged, only the chosen
  // pair counts, so the outlier cannot widen (or hide in) the confidence of the two that agree.
  const pair = chosen.map(source => priceE6FromE12(source.price));
  const deviationBps = snapshot.status === 'snapshot-agrees' ? BigInt(snapshot.maxObservedDeviationBps) : pairSpreadBps(pair[0], pair[1]);
  return chosen.map(source => {
    const price = priceE6FromE12(source.price);
    return {
      genesis: terms.genesis, program: key32(program, 'program'), mint: key32(mint, 'mint'), quoteMint: terms.quoteMint,
      venue: source.feedVenue.id, baseDecimals: snapshot.baseDecimals, quoteDecimals: terms.quoteDecimals,
      dex: source.feedVenue.dex, pool: decodeBase58(source.pool), price,
      conf: confidenceE6(price, deviationBps),
      obsSlot: BigInt(snapshot.slot), obsTime: BigInt(snapshot.blockTime), signedSlot: BigInt(signedSlot),
    };
  });
}

/** Every FEED Observe refusal the publisher can foresee, plus its own read-age policy. Empty when signable. */
export function observationProblems(o, {terms, devnetSlot, devnetTime, nowSeconds, record}) {
  const p = [];
  if (o.price <= 0n || o.price > terms.maxPriceE6) p.push('price-out-of-range');
  if (o.conf > o.price) p.push('confidence-above-price');
  if (o.conf > o.price * terms.maxConfBps / BPS) p.push('confidence-above-limit');
  if (o.quoteDecimals !== terms.quoteDecimals || !o.quoteMint.equals(terms.quoteMint)) p.push('pair-mismatch');
  if (!terms.venues.some(v => v.id === o.venue && v.dex.equals(o.dex))) p.push('venue-not-registered');
  if (o.signedSlot > BigInt(devnetSlot)) p.push('signed-slot-ahead');
  if (BigInt(devnetSlot) - o.signedSlot > terms.maxAgeSlots) p.push('signed-slot-too-old');
  const time = BigInt(devnetTime);
  if (o.obsTime > time + terms.maxClockSkewSeconds) p.push('observation-ahead-of-devnet');
  if (time > o.obsTime && time - o.obsTime > terms.maxObservationAgeSeconds - POLICY.landingBudgetSeconds) p.push('observation-too-old-for-devnet');
  if (BigInt(nowSeconds) - o.obsTime > POLICY.maxReadAgeSeconds) p.push('mainnet-read-too-old');
  if (o.obsTime > BigInt(nowSeconds) + POLICY.maxFutureSeconds) p.push('observation-ahead-of-real-time');
  if (record) {
    if (!record.mint.equals(o.mint) || !record.pool.equals(o.pool)) p.push('record-pool-mismatch');
    if (record.venue !== o.venue) p.push('record-venue-mismatch');
    if (record.baseDecimals !== o.baseDecimals) p.push('record-decimals-mismatch');
    // Feed.lean requireSamePair compares the stored records, and a successor write keeps the stored quote fields.
    if (!record.quoteMint.equals(o.quoteMint) || record.quoteDecimals !== o.quoteDecimals) p.push('record-pair-mismatch');
    // Feed.lean: strictly newer signed Mainnet time, non-decreasing signed Devnet slot (the Mainnet slot is not ordered).
    if (o.obsTime <= record.obsTime || o.signedSlot < record.signedSlot) p.push('not-newer-than-record');
  }
  return p;
}

/** The market feed FEED's Aggregate writes from two records (Feed.lean meanOf, widenedConf, writeFeed). */
export function predictMarketFeed(a, b) {
  const lo = a.price < b.price ? a.price : b.price;
  const hi = a.price < b.price ? b.price : a.price;
  const spread = hi - lo;
  return {
    price: lo + spread / 2n,
    conf: (a.conf > b.conf ? a.conf : b.conf) + (spread - spread / 2n),
    publishTime: a.obsTime < b.obsTime ? a.obsTime : b.obsTime,
  };
}

/** Feed.lean isCurrentAggregate: the feed already is the aggregate of exactly these two records at these times. */
export function isCurrentAggregate(feed, keyA, keyB, timeA, timeB) {
  if (!feed?.recordA) return false;
  const direct = feed.recordA.equals(keyA) && feed.recordB.equals(keyB) && feed.obsTimeA === timeA && feed.obsTimeB === timeB;
  const swapped = feed.recordA.equals(keyB) && feed.recordB.equals(keyA) && feed.obsTimeA === timeB && feed.obsTimeB === timeA;
  return direct || swapped;
}

/**
 * Aggregate refusals the publisher can foresee for the pair `a`, `b` against the current market feed. `keys`
 * (the two record addresses) lets an exact repeat of the stored aggregate pass as FEED's no-op.
 */
export function aggregateProblems(a, b, {terms, feed, keys = null}) {
  const p = [];
  if (a.venue === b.venue) p.push('same-venue');
  if (a.pool.equals(b.pool)) p.push('same-pool');
  if (a.baseDecimals !== b.baseDecimals) p.push('decimals-differ');
  if (!pricesAgree(a.price, b.price, terms)) p.push('venues-disagree');
  const predicted = predictMarketFeed(a, b);
  if (predicted.conf > predicted.price * terms.maxConfBps / BPS) p.push('feed-confidence-above-limit');
  const noop = keys && isCurrentAggregate(feed, keys.a, keys.b, a.obsTime, b.obsTime);
  if (feed && !noop && predicted.publishTime <= feed.publishTime) p.push('publish-time-not-advancing');
  return p;
}

/** A log-safe view of one observation (no message bytes, keys as base58). */
export function describeObservation(o) {
  return {venue: o.venue, pool: encodeAddress(o.pool), priceE6: o.price.toString(), confE6: o.conf.toString(),
    baseDecimals: o.baseDecimals, mainnetSlot: o.obsSlot.toString(), mainnetTime: o.obsTime.toString(),
    devnetSlot: o.signedSlot.toString(), messageBytes: MSG_LEN};
}
