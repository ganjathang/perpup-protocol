// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// FEED's rule values for the publisher, read at run time from generation.json through FEED's own constants
// generator (sources/feed/feed-constants.mjs), so the publisher checks exactly what the program is compiled with.
// Fixed formats (message layout, Ed25519 instruction layout, error codes) live in message.mjs and are checked
// against Feed.lean by test/feed-layout.test.mjs.
import {readFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {decodeBase58, feedConstants} from '../../sources/feed/feed-constants.mjs';
import {PLACEHOLDER_KEYS, isPlaceholder} from '../../../validate.mjs';

const here = dirname(fileURLToPath(import.meta.url));
export const DEFAULT_GENERATION_JSON = join(here, '../../generation.json');

// Upstream Percolator.Layout MAX_PRICE (quote E6 per whole base token), which FEED's requirePrice enforces. It
// is an upstream format constant, not a generation.json rule value; test/feed-layout.test.mjs checks it against
// the FEED tests' MAX_PRICE_E6.
export const UPSTREAM_MAX_PRICE_E6 = 1_000_000_000_000n;

const at = (object, path) => path.reduce((value, key) => value?.[key], object);

/**
 * The admission rule the publisher applies before it signs for a mint (at least two venues, a USD floor per
 * pool), read from generation.json `terms.admission` (outside `terms.feed`, which is compiled into the FEED ELF). Absent means unconfigured and the service refuses to
 * run: the values are never defaulted here.
 */
export function readAdmission(generation) {
  const a = at(generation, ['terms', 'admission']);
  if (a === undefined) return null;
  const {minimumVenues, minimumQuoteUsdTogether} = a ?? {};
  if (!Number.isInteger(minimumVenues) || minimumVenues < 2 || minimumVenues > 3) throw new Error('terms.admission.minimumVenues must be 2 or 3');
  if (!Number.isSafeInteger(minimumQuoteUsdTogether) || minimumQuoteUsdTogether <= 0) {
    throw new Error('terms.admission.minimumQuoteUsdTogether must be a positive integer');
  }
  return Object.freeze({minimumVenues, minimumQuoteUsdTogether});
}

/** FEED terms as the draft (or release) build compiles them, plus the downstream bounds the publisher respects. */
export function loadFeedTerms(generation, {profile = 'draft'} = {}) {
  const c = feedConstants(generation, profile);
  const publisherText = generation.terms.feed.publishers[0];
  const programId = at(generation, ['programs', 'feed', 'id']);
  const adapter = at(generation, ['terms', 'launch', 'adapter']) ?? {};
  const key32 = (text, path) => {
    const bytes = decodeBase58(text);
    if (bytes.length !== 32) throw new Error(`${path} must be a 32-byte base58 key`);
    return bytes;
  };
  const programIsNamed = typeof programId === 'string' && !isPlaceholder(programId) && !PLACEHOLDER_KEYS.has(programId);
  if (programIsNamed) key32(programId, '$.programs.feed.id');
  const publisherIsPlaceholder = PLACEHOLDER_KEYS.has(publisherText) || isPlaceholder(generation.terms.feed.publishersStatus);
  const terms = {
    publisher: c.publisher,
    publisherIsPlaceholder,
    // The key a released FEED verifies, whatever profile `publisher` above was built for; null while the record
    // holds a placeholder or the draft fixture key. A live publisher signs with this key only (service.mjs).
    releasePublisher: publisherIsPlaceholder ? null : key32(publisherText, '$.terms.feed.publishers[0]'),
    programId: programIsNamed ? programId : null,
    quoteMint: c.quoteMint,
    quoteDecimals: Number(c.quoteDecimals),
    genesis: c.genesis,
    maxAgeSlots: c.maxAgeSlots,
    maxObservationAgeSeconds: c.maxObservationAgeSeconds,
    maxClockSkewSeconds: c.maxClockSkewSeconds,
    priceAgreementBps: c.priceAgreementBps,
    maxConfBps: c.maxConfBps,
    admission: readAdmission(generation),
    maxPriceE6: UPSTREAM_MAX_PRICE_E6,
    venues: c.venues.map(v => ({id: Number(v.id), dex: v.dex, name: v.name})),
    adapterMaxFeedAgeSeconds: Number.isSafeInteger(adapter.maxFeedAgeSeconds) ? BigInt(adapter.maxFeedAgeSeconds) : null,
    marketMaxStalenessSlots: Number.isSafeInteger(generation.terms.maxStalenessSlots) ? BigInt(generation.terms.maxStalenessSlots) : null,
  };
  return Object.freeze(terms);
}

export function readGeneration(path = DEFAULT_GENERATION_JSON) {
  return JSON.parse(readFileSync(path, 'utf8'));
}
