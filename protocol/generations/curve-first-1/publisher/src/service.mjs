// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The publisher's rounds: Mainnet snapshot, Devnet context, local FEED checks, then (live) journal, send and
// reconcile. All I/O arrives through `deps`, so the flow is tested with fakes (test/service.test.mjs).
import {createPublicKey, verify} from 'node:crypto';
import {MAINNET_GENESIS} from '../../../../mainnet-constants.mjs';
import {MAINNET_USDC_MINT} from '../../../../mainnet-constants.mjs';
import {ED25519_PROGRAM, SYSTEM_PROGRAM, decodeBase58, encodeAddress, encodeObservation, marketFeedAddress, readMarketFeed, readRecord, recordAddress} from './message.mjs';
import {
  POLICY, aggregateProblems, buildObservations, chooseAdmission, chooseVenues, describeObservation, feedVenueFor, observationProblems, poolProblems, predictMarketFeed,
  snapshotUsable,
} from './observation.mjs';
import {buildRoundTransaction, readWireTransaction} from './transaction.mjs';
import {reconcileDecision} from './journal.mjs';
import {ReservationError, ReservationPoisonedError} from './reservations.mjs';
import {admissionRecord, admittedMap} from './admission.mjs';
import {maxAgeSeconds as READER_FRESHNESS_SECONDS} from '../../../../mainnet-constants.mjs';

const INDEX_VENUES = ['orca', 'raydium', 'raydium-v4', 'meteora'];

/** The shared qualification selector's options for this generation: venue count and summed depth, registered venues only. */
export function admissionPolicy(terms) {
  if (!terms.admission) throw new Error('generation.json terms.admission is missing: the publisher has no admission rule to apply');
  return {minimumVenues: terms.admission.minimumVenues, minimumQuoteUsdTogether: terms.admission.minimumQuoteUsdTogether,
    venues: INDEX_VENUES.filter(name => feedVenueFor(name, terms))};
}

/**
 * The mode and the identities one start, round, admission or reconciliation works with, read from the configuration
 * and the signer exactly once and frozen. A live publisher signs only for the FEED program, and only with the
 * publisher key, that the release record names (generation.json `programs.feed.id` and `terms.feed.publishers`):
 * the configured program receives the publisher as a writable signer and fee payer, so "some executable on the
 * right cluster" is not enough, and a record that still holds a placeholder pins nothing and starts nothing. The
 * live pin therefore carries the record's own values. A dry run signs nothing and is not pinned.
 *
 * Every later step takes the mode, the program and the publisher from the returned value and never from the
 * configuration again, so a configuration that changes while the work waits cannot change what it does.
 */
export function releasePin({config, terms, signerPublicKey}) {
  const live = Boolean(config.live);
  const configured = config.program ?? null;
  if (!live) return Object.freeze({live: false, program: configured, publisher: null});
  if (!terms.programId) throw new Error('the release record names no FEED program id: nothing to pin FEED_PROGRAM_ID to');
  if (configured !== terms.programId) throw new Error('FEED_PROGRAM_ID is not the FEED program of the release record');
  if (!terms.releasePublisher) throw new Error('the release record names no publisher key: nothing to pin the signer to');
  const signerKey = signerPublicKey instanceof Uint8Array ? Buffer.from(signerPublicKey) : null;
  if (!signerKey || !signerKey.equals(terms.releasePublisher)) throw new Error('the signer is not the publisher key of the release record');
  return Object.freeze({live: true, program: terms.programId, publisher: Buffer.from(terms.releasePublisher)});
}

/** Refuses to start against the wrong clusters, program, signer or environment. */
export async function bootChecks({config, terms, mainnetRpc, devnetRpc, signerPublicKey}) {
  admissionPolicy(terms);
  const pin = releasePin({config, terms, signerPublicKey});
  if (encodeAddress(terms.quoteMint) !== MAINNET_USDC_MINT) throw new Error('FEED quote mint is not the Mainnet USDC the pool readers price in');
  if (await mainnetRpc('getGenesisHash') !== MAINNET_GENESIS) throw new Error('the Mainnet RPC is not Solana Mainnet');
  if (devnetRpc) {
    if (await devnetRpc('getGenesisHash') !== encodeAddress(terms.genesis)) throw new Error('the Devnet RPC genesis hash is not the one FEED is compiled for');
  }
  if (pin.live) {
    const info = await devnetRpc('getAccountInfo', [pin.program, {encoding: 'base64', commitment: 'finalized'}]);
    if (info?.value?.executable !== true) throw new Error('FEED_PROGRAM_ID is not an executable program on Devnet');
  }
  // Boot vouches for the configuration the service is about to be built from, so it must still be the one checked.
  const after = releasePin({config, terms, signerPublicKey});
  if (after.live !== pin.live || after.program !== pin.program) throw new Error('the configuration changed during the boot checks');
}

/**
 * One account read at a FEED record or market-feed address, as FEED itself will treat it (Feed.lean handleObserve,
 * handleAggregate and createPda): `null` when FEED will create the account, its bytes when FEED owns it. FEED
 * creates when the data length is zero and the owner is the System program, topping up only the missing rent, so
 * lamports sent to the address in advance block neither FEED nor the publisher. Every other owner or shape is an
 * account FEED refuses with badRecord, and the publisher refuses it too.
 */
export function feedAccountData(account, program) {
  if (account === null) return null;
  const [text, encoding] = Array.isArray(account?.data) ? account.data : [];
  if (typeof account?.owner !== 'string' || typeof text !== 'string' || encoding !== 'base64') throw new Error('Devnet account read invalid');
  const bytes = Buffer.from(text, 'base64');
  // Node decodes malformed base64 leniently, down to zero bytes: only the canonical text of the bytes counts, and
  // a size the reply reports must be theirs, or "empty" would not mean what FEED sees.
  if (bytes.toString('base64') !== text || (account.space !== undefined && account.space !== bytes.length)) throw new Error('Devnet account read invalid');
  if (account.owner === SYSTEM_PROGRAM) {
    if (account.executable === false && bytes.length === 0) return null;
    throw new Error('a FEED address holds a System account that is not empty: FEED would refuse it');
  }
  if (account.owner !== program) throw new Error('a FEED address is owned by another program');
  if (bytes.length === 0) throw new Error('a FEED address holds an empty FEED-owned account: FEED would refuse it');
  return bytes;
}

async function devnetContext({program, terms, devnetRpc, mint, nowSeconds}) {
  if (!devnetRpc) return {slot: 0n, time: BigInt(nowSeconds), records: new Map(), feed: null, readAtMs: null};
  const slot = await devnetRpc('getSlot', [{commitment: 'confirmed'}]);
  const time = await devnetRpc('getBlockTime', [slot]);
  if (!Number.isSafeInteger(slot) || !Number.isSafeInteger(time)) throw new Error('Devnet slot or block time unavailable');
  const records = new Map();
  let feed = null;
  if (program) {
    const addresses = [...terms.venues.map(v => recordAddress(program, mint, v.id)), marketFeedAddress(program, mint)];
    const reply = await devnetRpc('getMultipleAccounts', [addresses.map(encodeAddress), {encoding: 'base64', commitment: 'confirmed'}]);
    if (!Array.isArray(reply?.value) || reply.value.length !== addresses.length) throw new Error('Devnet account read invalid');
    terms.venues.forEach((v, i) => {
      const bytes = feedAccountData(reply.value[i], program);
      if (bytes === null) return;
      const record = readRecord(bytes);
      if (!record) throw new Error(`the FEED address of venue ${v.id}'s record holds a FEED-owned account that is not a record`);
      records.set(v.id, record);
    });
    const bytes = feedAccountData(reply.value[terms.venues.length], program);
    if (bytes !== null) {
      feed = readMarketFeed(bytes);
      if (!feed) throw new Error('the FEED address of the market feed holds a FEED-owned account that is not a market feed');
    }
  }
  return {slot: BigInt(slot), time: BigInt(time), records, feed, readAtMs: null};
}

const ED25519_SPKI_PREFIX = Buffer.from('302a300506032b6570032100', 'hex');
function verifyEd25519(publicKey, message, signature) {
  if (!(signature instanceof Uint8Array) || signature.length !== 64) return false;
  const key = createPublicKey({key: Buffer.concat([ED25519_SPKI_PREFIX, publicKey]), format: 'der', type: 'spki'});
  return verify(null, message, key, signature);
}

class GateRefusal extends Error {
  constructor(reasons) { super(`signing gate refused: ${reasons.join(', ')}`); this.name = 'GateRefusal'; this.reasons = reasons; }
}

export function createPublisher({config, terms, deps}) {
  const admission = admissionPolicy(terms);
  const {mainnet, devnetRpc, signer, journal, reservations, admissionStore, lease, log, now = Date.now} = deps;
  let lastSignedAtMs = 0;
  // Read once when the service is built (a mispinned live service is never constructed) and once at the entry of
  // every round, admission and reconciliation. Nothing below reads `config` or the signer's key again.
  const pinNow = () => releasePin({config, terms, signerPublicKey: signer?.publicKey});
  pinNow();

  // A journal entry is rebroadcast only when it is a complete transaction the pinned publisher pays for and that
  // invokes the pinned FEED and, besides it, nothing but the Ed25519 check.
  const packetOfRelease = (packet, pin) => {
    const read = readWireTransaction(Buffer.from(packet.wire, 'base64'));
    if (read === null || !read.payer.equals(pin.publisher)) return false;
    const feed = decodeBase58(pin.program);
    const ed25519 = decodeBase58(ED25519_PROGRAM);
    return read.invoked.some(k => k.equals(feed)) && read.invoked.every(k => k.equals(feed) || k.equals(ed25519));
  };

  /** Reconciliation under the pin its caller captured at entry. Only a live one reads or sends. */
  async function reconcilePinned(mint, pin) {
    if (!pin.live) return !journal || journal.unresolved(mint).length === 0;
    for (const packet of journal.unresolved(mint)) {
      try {
        // Order matters: ONE finalized getEpochInfo supplies the slot and the block height of the same bank, read
        // BEFORE the signature lookup, and an absence only counts when the lookup's own context is at least as new
        // as that bank's slot.
        const epoch = await devnetRpc('getEpochInfo', [{commitment: 'finalized'}]);
        const finalizedSlot = epoch?.absoluteSlot;
        const height = epoch?.blockHeight;
        const statuses = await devnetRpc('getSignatureStatuses', [[packet.signature], {searchTransactionHistory: true}]);
        if (!Array.isArray(statuses?.value) || statuses.value.length !== 1 || !Number.isSafeInteger(finalizedSlot) || !Number.isSafeInteger(height)) {
          throw new Error('invalid status reply');
        }
        const lookupCurrent = Number.isSafeInteger(statuses?.context?.slot) && statuses.context.slot >= finalizedSlot;
        const decision = reconcileDecision(packet, statuses.value[0], height, lookupCurrent);
        if (decision === 'rebroadcast' && !packetOfRelease(packet, pin)) {
          // Left unresolved: it is still looked up by signature and ends as landed, failed or expired.
          log('packet-not-rebroadcast', {mint, signature: packet.signature, reason: 'not-the-release-identity'}, 'warn');
        } else if (decision === 'rebroadcast') {
          await devnetRpc('sendTransaction', [packet.wire, {encoding: 'base64', skipPreflight: true}]);
          log('packet-rebroadcast', {mint, signature: packet.signature});
        } else if (decision !== 'pending') {
          journal.recordStatus(packet.id, decision, statuses.value[0]?.err ? JSON.stringify(statuses.value[0].err) : undefined);
          log(`packet-${decision}`, {mint, signature: packet.signature});
        }
      } catch (error) {
        log('reconcile-deferred', {mint, signature: packet.signature, error: error.message}, 'warn');
      }
    }
    return journal.unresolved(mint).length === 0;
  }

  /**
   * Admission refresh (runs apart from publication): discover the mint's pools, price them once, and store the
   * depth evidence when at least `minimumVenues` registered venues agree and hold the summed depth. A failed
   * refresh leaves the stored record untouched; it expires on its own clock.
   */
  async function admit(mint) {
    const pin = pinNow();
    const selection = await mainnet.discover(mint);
    if (selection.sources.length < admission.minimumVenues) return log('admission-failed', {mint, reason: selection.reason ?? 'no-sources'}, 'warn');
    const snapshot = await mainnet.snapshot(mint, selection);
    if (!snapshotUsable(snapshot)) return log('admission-failed', {mint, reason: snapshot.status, failures: snapshot.failures}, 'warn');
    // The evidence is dated by the depth snapshot's own Mainnet block time, and only a snapshot no older than the
    // reader's freshness limit is admitted (an old one would start its 24 hours in the past).
    const nowSeconds = Math.floor(now() / 1000);
    const snapshotTimeSeconds = Number(snapshot.blockTime);
    if (!Number.isSafeInteger(snapshotTimeSeconds) || nowSeconds - snapshotTimeSeconds > READER_FRESHNESS_SECONDS) {
      return log('admission-failed', {mint, reason: 'depth-snapshot-stale'}, 'warn');
    }
    // Nor may the 24 hours start in the future: a snapshot dated after the local clock, beyond the tolerance that
    // also bounds every signed observation time (POLICY.maxFutureSeconds), would move the expiry out by that
    // much. The tolerance is smaller than the margin `evidenceUsable` keeps before the expiry, so evidence dated
    // inside it still never backs a signature later than 24 hours after the local time of this admission.
    if (snapshotTimeSeconds - nowSeconds > Number(POLICY.maxFutureSeconds)) {
      return log('admission-failed', {mint, reason: 'depth-snapshot-ahead-of-clock'}, 'warn');
    }
    const ctx = await devnetContext({program: pin.program, terms, devnetRpc, mint, nowSeconds});
    const {admitted, pairs, depthMicros, skipped} = chooseAdmission(snapshot, terms, ctx.records);
    if (admitted.length < admission.minimumVenues) return log('admission-failed', {mint, reason: 'not-admissible', skipped}, 'warn');
    const record = admissionRecord({admitted, pairs, depthMicros, snapshotTimeSeconds});
    admissionStore.put(mint, record);
    log('admission-recorded', {mint, venues: record.venues.map(v => v.venue), depthUsdTogether: (depthMicros / 1_000_000n).toString(), expiresAt: record.expiresAt});
  }

  // Evidence expiry. The allowance only ever SHORTENS validity: evidence is usable only while
  // max(Mainnet time of the observation, freshly read local time) + the reader's skew (30 s) is still before the
  // expiry. The observation time is the clock the signature carries; the local clock covers time that has passed
  // since it was read (a slow await between snapshot and signing); the skew keeps the signature from landing after
  // the evidence expired on a clock that runs slightly behind. No form of "local clock minus skew" exists anywhere.
  const evidenceUsable = (record, mainnetSeconds, localSeconds) => Math.max(mainnetSeconds, localSeconds) + READER_FRESHNESS_SECONDS < Number(record.expiresAt);
  /** 'valid', 'expired' or 'none': whether this mint may be priced now. */
  const admissionOf = mint => {
    const record = admissionStore.get(mint);
    if (!record) return 'none';
    return evidenceUsable(record, 0, Math.floor(now() / 1000)) ? 'valid' : 'expired';
  };

  async function round(mint, {deadlineAt = Infinity} = {}) {
    // The round's mode and identities, fixed here. A round that starts as a dry run has not reconciled and never
    // signs; a round that starts live signs and sends for the release identity only.
    const pin = pinNow();
    if (pin.live && !await reconcilePinned(mint, pin)) return log('round-skipped', {mint, reason: 'unresolved-packet'});
    const state = admissionOf(mint);
    if (state !== 'valid') {
      return log('round-skipped', {mint, reason: state === 'expired' ? 'depth-evidence-expired' : 'no-admission'}, 'warn');
    }
    const record = admissionStore.get(mint);
    const selection = {sources: record.venues.map(v => ({venue: v.sourceVenue, pool: v.pool, quoteMint: encodeAddress(terms.quoteMint)})), minimumQuoteUsd: 0};
    let snapshot;
    try {
      snapshot = await mainnet.snapshot(mint, selection);
    } catch (error) {
      if (error.fatal) throw error;
      return log('round-skipped', {mint, reason: 'snapshot-unreadable', error: error.message}, 'warn');
    }
    if (!snapshotUsable(snapshot)) return log('round-skipped', {mint, reason: snapshot.status, failures: snapshot.failures});
    // The price snapshot carries the Mainnet time the observations will be signed with: evidence must outlive it.
    if (!evidenceUsable(record, Number(snapshot.blockTime), Math.floor(now() / 1000))) return log('round-skipped', {mint, reason: 'depth-evidence-expired'}, 'warn');
    const contextAtMs = now();
    const nowSeconds = Math.floor(contextAtMs / 1000);
    const ctx = await devnetContext({program: pin.program, terms, devnetRpc, mint, nowSeconds});
    const {chosen, skipped} = chooseVenues(snapshot, terms, ctx.records, admittedMap(record));
    if (chosen.length < 2) return log('round-skipped', {mint, reason: 'fewer-than-two-venues', skipped}, 'warn');
    const unverified = [];
    for (const source of chosen) {
      if (ctx.records.has(source.feedVenue.id)) continue;
      const accounts = await mainnet.poolAccounts(mint, source);
      const found = poolProblems({source, venue: source.feedVenue, mint, baseDecimals: snapshot.baseDecimals, accounts, terms});
      if (found.length) unverified.push({venue: source.feedVenue.id, pool: source.pool, problems: found});
    }
    if (unverified.length) return log('round-skipped', {mint, reason: 'pool-not-verified', unverified}, 'warn');
    const program = pin.program ?? Buffer.alloc(32);
    const observations = buildObservations({snapshot, chosen, terms, program, mint, signedSlot: ctx.slot});
    const problemsAt = (seconds, devnetTime) => [
      ...observations.flatMap(o => observationProblems(o, {terms, devnetSlot: ctx.slot, devnetTime, nowSeconds: seconds,
        record: ctx.records.get(o.venue)}).map(p => `venue ${o.venue}: ${p}`)),
      ...aggregateProblems(observations[0], observations[1], {terms, feed: ctx.feed,
        keys: pin.program ? {a: recordAddress(pin.program, mint, observations[0].venue), b: recordAddress(pin.program, mint, observations[1].venue)} : null}),
    ];
    const problems = problemsAt(nowSeconds, ctx.time);
    const summary = {mint, mainnetSlot: snapshot.slot, observations: observations.map(describeObservation),
      predictedFeed: Object.fromEntries(Object.entries(predictMarketFeed(...observations)).map(([k, v]) => [k, v.toString()]))};
    if (!pin.live) {
      return log('dry-run-observation', {...summary, devnetRead: devnetRpc !== null, programKnown: pin.program !== null,
        problems, messagesHex: pin.program ? observations.map(o => encodeObservation(o).toString('hex')) : undefined, skipped});
    }
    if (problems.length) return log('round-refused-locally', {...summary, problems}, 'warn');
    const blockhash = await devnetRpc('getLatestBlockhash', [{commitment: 'confirmed'}]);
    const {blockhash: hash, lastValidBlockHeight} = blockhash?.value ?? {};
    if (typeof hash !== 'string' || !Number.isSafeInteger(lastValidBlockHeight)) throw new Error('Devnet blockhash unavailable');

    // Reservations first (file I/O that may be slow), so the gate below runs AFTER them.
    const reserved = observations.map(o => ({o, bytes: encodeObservation(o)}));
    const reservation = ({o}) => ({venue: o.venue, mintAddress: mint, obsTime: o.obsTime, signedSlot: o.signedSlot});
    if (reservations.poisoned) throw new ReservationPoisonedError('reservation store is poisoned', {cause: reservations.poisoned});
    const refused = reserved.flatMap(r => reservations.problems(reservation(r), r.bytes).map(p => `venue ${r.o.venue}: ${p}`));
    if (refused.length) return log('round-refused-locally', {...summary, problems: refused}, 'warn');
    try {
      for (const r of reserved) reservations.reserve(reservation(r), r.bytes);
    } catch (error) {
      if (error.fatal) throw error;
      if (error instanceof ReservationError) return log('round-refused-locally', {...summary, problems: [error.message]}, 'warn');
      throw error;
    }

    // Last gate. It runs immediately before EVERY signing call, with no await and no file I/O between the check and
    // the signature: the clock is read again and compared with this round's earlier sample and the last signature,
    // every age is recomputed from that fresh reading, the Devnet context, the round deadline and the captured
    // depth evidence (no live depth read) must still hold, and the lease must still be ours. A reservation that
    // was already written stays: it only forbids different bytes for its key.
    let sampleMs = contextAtMs;
    const gate = () => {
      const t = now();
      const reasons = [];
      if (t < sampleMs) reasons.push('clock-moved-backwards');
      if (t < lastSignedAtMs) reasons.push('clock-behind-last-signature');
      if (t > deadlineAt) reasons.push('deadline-passed');
      if (t - contextAtMs > Number(POLICY.maxContextAgeSeconds) * 1000) reasons.push('context-too-old');
      if (!evidenceUsable(record, Math.max(...observations.map(o => Number(o.obsTime))), Math.floor(t / 1000))) reasons.push('depth-evidence-expired');
      const fresh = problemsAt(Math.floor(t / 1000), ctx.time + BigInt(Math.max(0, Math.floor((t - contextAtMs) / 1000))));
      reasons.push(...fresh);
      lease.assertHeld();
      if (reasons.length) throw new GateRefusal(reasons);
      sampleMs = Math.max(sampleMs, t);
      lastSignedAtMs = t;
    };
    let tx;
    try {
      // Each signature is checked against the pinned publisher as it is returned, before the next signing call and
      // before anything is journaled: a signer that signs with another key yields no packet at all.
      const signPinned = message => {
        gate();
        const signature = signer.sign(message);
        if (!verifyEd25519(pin.publisher, message, signature)) throw new Error('a signature does not verify under the publisher key of the release record');
        return signature;
      };
      tx = buildRoundTransaction({program: pin.program, publisher: pin.publisher, observations, recentBlockhash: hash, sign: signPinned});
    } catch (error) {
      if (error instanceof GateRefusal) return log('round-refused-locally', {...summary, problems: error.reasons}, 'warn');
      throw error;
    }
    journal.recordPacket({id: tx.signature, mint, signature: tx.signature, wire: tx.wire.toString('base64'), lastValidBlockHeight,
      observations: summary.observations, journaledAt: new Date(now()).toISOString()});
    try {
      const returned = await devnetRpc('sendTransaction', [tx.wire.toString('base64'), {encoding: 'base64', preflightCommitment: 'confirmed'}]);
      journal.recordStatus(tx.signature, 'sent');
      log('round-sent', {...summary, signature: tx.signature, returnedMatches: returned === tx.signature});
    } catch (error) {
      // Not evidence of absence: the packet stays unresolved and is reconciled by signature.
      journal.recordStatus(tx.signature, 'send-error', error.message);
      log('round-send-error', {mint, signature: tx.signature, error: error.message}, 'warn');
    }
  }

  // The public reconciliation always captures its own pin; it takes none from its caller.
  const reconcile = async mint => reconcilePinned(mint, pinNow());

  return {round, reconcile, admit, admissionOf};
}
