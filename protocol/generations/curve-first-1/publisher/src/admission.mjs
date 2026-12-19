// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Depth evidence per mint (two venues, 15,000 USD together, valid 24 hours, renewed in
// the background, no depth check per price). An admission record names the admitted venues and pools and the PAIRS
// whose summed depth reached the floor together; publication only prices an admitted pair whose fresh prices agree,
// and never re-tests depth.
//
// The evidence lives in memory only. Nothing about it is persisted: after every start the publisher performs a fresh
// depth read and admits pairs before the first signature, so there is no stored file to tamper with or migrate.
//
// Time: validity runs from the depth snapshot's own Mainnet block time (the clock the signed observations also use),
// never from local receipt: expiresAt = snapshot time + 24 hours. The service admits a snapshot only when that time
// is neither older than the reader's freshness limit nor ahead of the local clock by more than its clock tolerance.
export const DEPTH_EVIDENCE_VALIDITY_SECONDS = 24 * 60 * 60;

export const admittedAtOf = record => BigInt(record.admittedAt);

/**
 * 'valid', 'expired' or 'none' at `nowSeconds` (plain comparison, used for renewal timing only). Whether evidence may
 * back a signature is decided by `evidenceUsable` in service.mjs, which adds the reader's skew allowance.
 */
export function admissionState(record, nowSeconds) {
  if (!record) return 'none';
  return BigInt(nowSeconds) < BigInt(record.expiresAt) ? 'valid' : 'expired';
}

export function admissionRecord({admitted, pairs, depthMicros, snapshotTimeSeconds}) {
  const at = BigInt(snapshotTimeSeconds);
  return {
    admittedAt: at.toString(), expiresAt: (at + BigInt(DEPTH_EVIDENCE_VALIDITY_SECONDS)).toString(),
    depthMicros: depthMicros.toString(),
    venues: admitted.map(c => ({venue: c.feedVenue.id, sourceVenue: c.venue, pool: c.pool, depthMicros: c.depthMicros.toString()})),
    pairs,
  };
}

/** The view chooseVenues takes: admitted venues (id -> pool, depth) and the pairs that qualified together. */
export const admittedMap = record => ({
  venues: new Map(record.venues.map(v => [v.venue, {pool: v.pool, depthMicros: BigInt(v.depthMicros)}])),
  pairs: record.pairs,
});

export function memoryAdmissionStore() {
  const records = new Map();
  return {get: mint => records.get(mint) ?? null, put: (mint, record) => { records.set(mint, record); }};
}
