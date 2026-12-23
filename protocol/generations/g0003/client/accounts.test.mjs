// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {AccountError, decodeAccount, layoutSizes, readAccount} from './accounts.mjs';
import {configAddress, curveAddresses, marketInstanceAddress, mintRefAddress, mintSlotAddress, observationAddress, poolAddresses, priceAddress, releaseAddress,
  shareMintAddress} from './addresses.mjs';
import {ZERO_KEY} from './bytes.mjs';
import {loadSuite} from './fixtures/load.mjs';

/** Compares the listed fields; the values come from the inputs of the harness, not from the bytes. */
const has = (record, expected) => assert.deepEqual(Object.fromEntries(Object.keys(expected).map(name => [name, record[name]])), expected);
const after = (vector, key) => vector.after.get(key);

test('every layout covers its account without gap or overlap', () => {
  for (const [kind, {size, covered}] of Object.entries(layoutSizes())) assert.equal(covered, size, kind);
});

test('config, release and mint slot as the Register wrote them', () => {
  const {identities: {register, curve}, find} = loadSuite('register');
  const config = vector => readAccount('config', after(find(vector), configAddress(register)), register);
  const {inputs: start} = find('Initialize');
  has(config('Initialize'), {operator: start.operator, pendingOperatorSet: 0, pendingOperator: ZERO_KEY, head: ZERO_KEY, headVersion: 0n, nextSequence: 1n, paramsVersion: 1n,
    curveTarget: BigInt(start.curveTarget), curveFeeBps: BigInt(start.curveFeeBps), noticeSeconds: BigInt(start.noticeSeconds), pendingRelease: ZERO_KEY});
  has(config('SetParams'), {paramsVersion: 2n, curveTarget: 700_000_000n, curveFeeBps: 80n});
  const {inputs: operator} = find('ProposeOperator');
  has(config('ProposeOperator'), {pendingOperatorSet: 1, pendingOperator: operator.newOperator, pendingOperatorExpiry: BigInt(operator.expiry)});
  has(config('ActivateRelease'), {head: releaseAddress(register, 2), headVersion: 2n, nextSequence: 3n, pendingRelease: ZERO_KEY});

  const proposal = find('ProposeRelease');
  const i = proposal.inputs;
  const release = readAccount('release', after(proposal, releaseAddress(register, 1)), register);
  has(release, {sequence: 1n, handoverIface: 1, verifierIface: 1, evidenceTimeOffset: 93, evidenceSlotOffset: 125, evidenceMinSize: 304, status: 1, componentCount: 3,
    predecessor: ZERO_KEY, wrapper: i.wrapper, verifier: i.verifier, feedProgram: i.feedProgram, quoteMint: i.quoteMint, tokenProgram: i.tokenProgram, vault: i.vault,
    preState: i.preState, component0: i.components[0], component1: i.components[1], component2: i.components[2], component3: ZERO_KEY, schemaId: BigInt(i.schemaId),
    policy: Buffer.from(i.policy, 'hex'), qualification: Buffer.from(i.qualification, 'hex'), proposedAt: BigInt(proposal.unixTime),
    eligibleAt: BigInt(proposal.unixTime + start.noticeSeconds), activatedSlot: 0n});
  has(decodeAccount('release', after(find('ActivateRelease'), releaseAddress(register, 2)).data), {status: 2, activatedSlot: BigInt(find('ActivateRelease').slot)});
  has(decodeAccount('release', after(find('CancelRelease'), releaseAddress(register, 1)).data), {status: 3});

  const {inputs: m, ...recommended} = find('RecommendMarket');
  const instance = marketInstanceAddress(register, m.mint, m.epoch);
  const slot = readAccount('mintSlot', after(recommended, mintSlotAddress(register, m.mint)), register);
  has(slot, {mint: m.mint, lastEpoch: 0, committed: 1, fundingCurve: ZERO_KEY, lastInstance: instance, recommended: instance, lastReleaseSeq: 1n});
  const record = readAccount('marketInstance', after(find('MarkResolved'), instance), register);
  has(record, {bump: slot.instanceBump, resolved: 1, epoch: 0, mint: m.mint, release: m.release, market: m.market, aux: m.portfolio, pool: m.pool, evidence: m.price,
    curve: curveAddresses(curve, m.mint, 0).curve, releaseSeq: 1n, resolvedSlot: BigInt(find('MarkResolved').slot)});
});

test('curve as the Curve wrote it', () => {
  const {identities: {curve: program}, find} = loadSuite('curve');
  const {inputs: i, ...opened} = find('Open');
  const own = curveAddresses(program, i.mint, i.epoch);
  const curve = vector => readAccount('curve', after(vector, own.curve), program);
  has(curve(opened), {phase: 0, epoch: 0, resetNonce: 0, mint: i.mint, shareMint: shareMintAddress(program, own.curve, 0), escrow: own.escrow, feeEscrow: own.feeEscrow,
    payer: i.payer, target: 500_000_000n, virtualQuote: 19n * 500_000_000n, virtualShares: 4_000n * 500_000_000n, reserve: 0n, feeBps: 95n, termsVersion: 1n,
    openedAt: BigInt(opened.unixTime), frozenAt: 0n, pool: ZERO_KEY, market: ZERO_KEY});
  const filled = find('BuyV1 that fills the curve');
  has(curve(filled), {phase: 1, reserve: 500_000_000n, frozenAt: BigInt(filled.unixTime)});
  has(curve(find('Reopen')), {phase: 0, reopened: 1, frozenAt: 0n});
  // Section 7.3: the sale of the last shares restores the opening price path.
  const last = find('SellV1 of the last shares after a burn');
  has(curve(last), {phase: 0, reopened: 0, resetNonce: 0, reserve: 0n, virtualQuote: 19n * 500_000_000n, virtualShares: 4_000n * 500_000_000n, openedAt: BigInt(opened.unixTime)});
  assert.ok(readAccount('curve', last.before.get(own.curve), program).virtualShares < 4_000n * 500_000_000n);
  has(curve(find('RecoveryResetV1')), {phase: 0, resetNonce: 0, reserve: 0n, shareMint: shareMintAddress(program, own.curve, 0)});
});

test('observation, mint reference and price as the FEED wrote them', () => {
  const {find} = loadSuite('feed');
  const seen = find('Observe two-hop, leg 1');
  const [peer, leg] = seen.inputs.legs;
  const {feed, mint, unit} = seen.inputs;
  has(readAccount('observation', after(seen, observationAddress(feed, leg.venue, mint, leg.pool, 1)), feed), {mint, pool: leg.pool, peerPool: peer.pool, venue: leg.venue,
    peerVenue: peer.venue, baseDecimals: 9, quoteDecimals: 6, unit, price: BigInt(leg.price), conf: BigInt(leg.conf), depth: BigInt(leg.depth),
    observedSlot: BigInt(seen.inputs.observedSlot), observedTime: BigInt(seen.inputs.observedTime), signedSlot: BigInt(leg.signedSlot), signerMask: 1, flags: 1,
    pairDigest: Buffer.from(seen.inputs.digest, 'hex')});

  // Converted numbers of the two-hop example in section 8.8 of the contract.
  const round = find('Aggregate two-hop');
  const reference = readAccount('mintRef', after(round, mintRefAddress(feed, mint)), feed);
  has(reference, {hasHistory: 1, refUnit: -4, selValid: 1, selUnit: -4, armed: 0, flags: 1, mint, refPrice: 30_054_714n, refConf: 97_678n, refTime: BigInt(round.inputs.observedTime),
    refPostedSlot: BigInt(round.slot), refObservedSlot: BigInt(round.inputs.observedSlot), refSignedSlot: BigInt(leg.signedSlot), depthA: 749_866_650_000n,
    depthB: 449_919_990_000n, refDigest: Buffer.from(round.inputs.digest, 'hex'), venueA: 1, venueB: 2, candPrice: 0n});
  const armed = find('Aggregate that arms the limit');
  has(decodeAccount('mintRef', after(armed, mintRefAddress(feed, mint)).data), {armed: 1, refPrice: 5_000_000n, armedAt: BigInt(armed.unixTime), candPrice: 9_000_000n,
    candUnit: 0, candTime: BigInt(armed.inputs.observedTime), candDigest: Buffer.from(armed.inputs.digest, 'hex'), candSignedSlot: BigInt(armed.inputs.legs[0].signedSlot),
    candPostedSlot: BigInt(armed.slot), armedRefTime: 998n});
  const shown = find('Publish');
  has(readAccount('price', after(shown, priceAddress(feed, mint, shown.inputs.unit)), feed), {authority: feed, verification: 1, feedId: mint, price: 30_054_714n, conf: 97_678n,
    exponent: -6, publishTime: reference.refTime, previousPublishTime: 0n, postedSlot: reference.refPostedSlot, mintRef: mintRefAddress(feed, mint),
    observedSlot: reference.refObservedSlot, signedSlot: reference.refSignedSlot, depthA: reference.depthA, depthB: reference.depthB, unit: shown.inputs.unit,
    venueA: 1, venueB: 2, flags: 1, digest: reference.refDigest, layoutVersion: 3});
});

test('pool, market record and curve after a real graduation', () => {
  const {identities: ids, find} = loadSuite('graduation');
  const {inputs: i, ...vector} = find('graduation in a negative unit');
  const p = poolAddresses(ids.wrapper, ids.adapter, i.mint, i.epoch);
  const own = curveAddresses(ids.curve, i.mint, i.epoch);
  const shown = readAccount('price', after(vector, priceAddress(ids.feed, i.mint, i.unit)), ids.feed);
  has(readAccount('pool', after(vector, p.pool), ids.wrapper), {bump: p.bumps[0], rewardBump: p.bumps[5], unit: i.unit, bufferRecorded: 0, epoch: 0, mint: i.mint,
    curve: own.curve, shareMint: shareMintAddress(ids.curve, own.curve, 0), market: p.market, portfolio: p.portfolio, matcherCtx: p.matcherContext, adapter: p.adapterState,
    price: priceAddress(ids.feed, i.mint, i.unit), mintRef: mintRefAddress(ids.feed, i.mint), feeEscrow: p.feeEscrow, releaseEscrow: p.releaseEscrow,
    depositEscrow: p.depositEscrow, shareEscrow: p.shareEscrow, release: releaseAddress(ids.register, 1), migrationPrice: shown.price,
    migrationDepth: shown.depthA + shown.depthB, bufferSeed: 4_000_000n, lastRiskBase: 500_000_000n, graduatedSlot: BigInt(vector.slot), lockedShares: 0n,
    matcherVersion: 0, treasuryHeld: 0n});
  has(decodeAccount('curve', after(vector, own.curve).data), {phase: 2, reserve: 0n, bufferPaid: 4_000_000n, pool: p.pool, market: p.market,
    reserveReceiver: p.reserveReceiver, bufferReceiver: p.feeEscrow, release: releaseAddress(ids.register, 1), headVersion: 1n});
  // The unit is negative, so the opaque identifier is its byte extended with zeros.
  has(decodeAccount('marketInstance', after(vector, marketInstanceAddress(ids.register, i.mint, 0)).data), {unitId: BigInt(256 + i.unit), market: p.market, aux: p.portfolio});
});

test('decoding refuses another length, magic, owner, and a set reserved byte', () => {
  const {identities: {register}, find} = loadSuite('register');
  const account = after(find('Initialize'), configAddress(register));
  const edited = change => { const data = Buffer.from(account.data); change(data); return data; };
  const refuses = (run, pattern) => assert.throws(run, error => error instanceof AccountError && pattern.test(error.message));
  refuses(() => decodeAccount('config', account.data.subarray(1)), /255 bytes instead of 256/);
  refuses(() => decodeAccount('config', Buffer.concat([account.data, Buffer.alloc(1)])), /257 bytes/);
  refuses(() => decodeAccount('config', edited(d => { d[7] ^= 1; })), /wrong magic/);
  refuses(() => decodeAccount('config', edited(d => { d[255] = 1; })), /reserved bytes at 200/);
  refuses(() => readAccount('config', account, ZERO_KEY), /not by/);
  refuses(() => readAccount('config', null, register), /does not exist/);
  // Absent and malformed are different findings: only the first may be read as "not there yet".
  const problem = run => { try { run(); } catch (error) { return error.problem; } return undefined; };
  assert.equal(problem(() => readAccount('config', null, register)), 'missing');
  assert.equal(problem(() => readAccount('config', {...account, data: account.data.subarray(1)}, register)), 'size');
});

