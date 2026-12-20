// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import { createHash } from 'node:crypto';
import { encodeBase58, isOnCurve, decodeBase58 } from '../lib/solana.mjs';
import {
  G2_MAGICS,
  G2_SIZES,
  availableQuoteV2,
  buildG2,
  buyQuoteV2,
  curveFor,
  decodeCurveV2,
  decodeEpochEndV2,
  decodeFeedV2,
  decodeLockLotV2,
  decodeLpRequestV2,
  decodeMintStateV2,
  decodeResetRecordV2,
  epochEndFor,
  feeSplitV2,
  feedFor,
  feedRecordFor,
  graduationFor,
  lockLotFor,
  lotPaymentV2,
  lpRequestFor,
  resetAccountsFor,
  resetRefundV2,
  sellQuoteV2,
  tierTargetV2,
} from '../lib/g0002.mjs';
import { helpText, parseG2Args } from '../perpup-g2.mjs';

const keyOf = label => encodeBase58(createHash('sha256').update(label).digest());
const IDS = {
  launch: keyOf('g2-test-launch'),
  feed: keyOf('g2-test-feed'),
  core: keyOf('g2-test-core'),
  adapter: keyOf('g2-test-adapter'),
  matcher: keyOf('g2-test-matcher'),
  dex: keyOf('g2-test-dex'),
  quoteMint: keyOf('g2-test-quote'),
  treasuryOwner: keyOf('g2-test-treasury'),
};
const MINT = keyOf('g2-test-mint');
const USER = keyOf('g2-test-user');
const POOL = keyOf('g2-test-pool');
const TREASURY_ATA = keyOf('g2-test-treasury-ata');
const USER_Q = keyOf('g2-test-user-q');
const USER_S = keyOf('g2-test-user-s');

test('G2 PDAs are deterministic, off-curve, and separate epochs/resetNonces/matcherVersions', () => {
  const c0 = curveFor(IDS, MINT, 0, 0);
  const c0r1 = curveFor(IDS, MINT, 0, 1);
  const c1 = curveFor(IDS, MINT, 1, 0);
  assert.equal(c0.curve, c0r1.curve);
  assert.notEqual(c0.shares, c0r1.shares);
  assert.notEqual(c0.curve, c1.curve);
  for (const addr of [c0.curve, c0.shares, c0.escrow, c0.feeEscrow, c0.mintState]) {
    assert.equal(isOnCurve(decodeBase58(addr, 32)), false);
  }
  const g0 = graduationFor(IDS, c0.curve, 0);
  const g1 = graduationFor(IDS, c0.curve, 1);
  assert.notEqual(g0.matcherCtx, g1.matcherCtx);
  assert.notEqual(lpRequestFor(IDS, c0.curve, USER, 0), lpRequestFor(IDS, c0.curve, USER, 1));
  assert.notEqual(lockLotFor(IDS, c0.curve, USER, 0, 0), lockLotFor(IDS, c0.curve, USER, 1, 0));
  assert.notEqual(epochEndFor(IDS, c0.curve, 0), epochEndFor(IDS, c0.curve, 1));
  assert.notEqual(feedRecordFor(IDS, MINT, 1, POOL), feedRecordFor(IDS, MINT, 3, POOL));
  assert.equal(isOnCurve(decodeBase58(feedFor(IDS, MINT), 32)), false);
  const r0 = resetAccountsFor(IDS, c0.curve, 0);
  assert.equal(r0.nextShares, c0r1.shares);
});

test('G2 account decoders validate exact sizes, magics and round-trip fields', () => {
  const curve = Buffer.alloc(G2_SIZES.curve);
  curve.write(G2_MAGICS.curve, 0, 'latin1');
  curve[8] = 2;
  curve[11] = 1;
  curve.writeUInt16LE(3, 12);
  curve.writeInt8(-9, 14);
  decodeBase58(MINT, 32).copy(curve, 16);
  curve.writeBigUInt64LE(500_000_000n, 144);
  curve.writeUInt32LE(4, 408);
  curve.writeUInt16LE(2, 412);
  curve.writeBigUInt64LE(1_760_000_000n, 456);
  const cd = decodeCurveV2(curve);
  assert.equal(cd.phase, 'graduated');
  assert.equal(cd.tier, 1);
  assert.equal(cd.epoch, 3);
  assert.equal(cd.lotExp, -9);
  assert.equal(cd.mint, MINT);
  assert.equal(cd.matcherVersion, 4);
  assert.equal(cd.resetNonce, 2);
  assert.equal(cd.openedAt, 1_760_000_000n);
  assert.throws(() => decodeCurveV2(curve.subarray(0, 456)), /expected 464/);
  curve[0] = 0x58;
  assert.throws(() => decodeCurveV2(curve), /bad magic/);

  const ms = Buffer.alloc(G2_SIZES.mintState);
  ms.write(G2_MAGICS.mintState, 0, 'latin1');
  ms[8] = 254;
  ms.writeUInt16LE(1, 10);
  decodeBase58(MINT, 32).copy(ms, 16);
  ms[48] = 1;
  assert.equal(decodeMintStateV2(ms).activeMarket, 1);

  const req = Buffer.alloc(G2_SIZES.lpRequest);
  req.write(G2_MAGICS.lpRequest, 0, 'latin1');
  req[9] = 1;
  req.writeUInt32LE(7, 12);
  req.writeBigUInt64LE(999n, 144);
  req.writeBigInt64LE(1_760_000_123n, 168);
  assert.equal(decodeLpRequestV2(req).kindName, 'redeem');
  assert.equal(decodeLpRequestV2(req).nonce, 7);
  assert.equal(decodeLpRequestV2(req).requestTime, 1_760_000_123n);

  const rr = Buffer.alloc(G2_SIZES.resetRecord);
  rr.write(G2_MAGICS.resetRecord, 0, 'latin1');
  rr.writeUInt16LE(5, 10);
  rr.writeBigUInt64LE(1000n, 80);
  rr.writeBigUInt64LE(250n, 88);
  assert.equal(decodeResetRecordV2(rr).remainingReserve, 250n);

  const lot = Buffer.alloc(G2_SIZES.lockLot);
  lot.write(G2_MAGICS.lockLot, 0, 'latin1');
  lot[9] = 1;
  lot.writeUInt32LE(42, 12);
  lot.writeBigUInt64LE(9n, 16);
  assert.equal(decodeLockLotV2(lot).collected, true);
  assert.equal(decodeLockLotV2(lot).lot, 42);

  const ep = Buffer.alloc(G2_SIZES.epochEnd);
  ep.write(G2_MAGICS.epochEnd, 0, 'latin1');
  ep.writeBigUInt64LE(3n, 8);
  ep.writeBigUInt64LE(500n, 16);
  ep.writeBigUInt64LE(750n, 24);
  assert.equal(decodeEpochEndV2(ep).payout, 750n);

  const feed = Buffer.alloc(G2_SIZES.feed);
  feed.writeBigUInt64LE(G2_MAGICS.feedDisc, 0);
  feed[40] = 1;
  decodeBase58(MINT, 32).copy(feed, 41);
  feed.writeBigUInt64LE(10_000_000n, 73);
  feed.writeInt32LE(-6, 89);
  feed.writeInt8(-9, 232);
  feed.writeUInt16LE(3, 236);
  feed[239] = 1;
  const fd = decodeFeedV2(feed);
  assert.equal(fd.price, 10_000_000n);
  assert.equal(fd.expo, -6);
  assert.equal(fd.lotExp, -9);
  assert.equal(fd.venueB, 3);
  assert.equal(fd.breakerState, 1);
});

test('All 21 Launch v2 and 3 FEED v2 builders match exact account counts and wire sizes', () => {
  const c = curveFor(IDS, MINT, 0, 0);
  const g = graduationFor(IDS, c.curve, 0);
  const r = resetAccountsFor(IDS, c.curve, 0);
  const lpReq = lpRequestFor(IDS, c.curve, USER, 0);
  const lot = lockLotFor(IDS, c.curve, USER, 0, 0);
  const ep = epochEndFor(IDS, c.curve, 0);

  const cases = [
    [buildG2.open(IDS, USER, c, 0), 11, 34, 0],
    [buildG2.buy(IDS, USER, USER_Q, USER_S, c, 10_000_000n, 1n, 0, 0, 0), 9, 22, 1],
    [buildG2.sell(IDS, USER, USER_S, USER_Q, c, 1000n, 0n, 0), 9, 18, 3],
    [buildG2.reopen(IDS, c), 1, 1, 5],
    [buildG2.graduate(IDS, USER, c, g), 23, 1, 6],
    [buildG2.redeemResolved(IDS, USER, USER_S, USER_Q, lot, c, g, 100n, 0n, 1, 0), 17, 22, 7],
    [buildG2.relaunch(IDS, USER, c, c.curve, g.market, 0), 13, 34, 8],
    [buildG2.settleFees(IDS, c, g), 10, 1, 9],
    [buildG2.sweep(IDS, c, TREASURY_ATA), 5, 1, 10],
    [buildG2.resetUnderfundedCurve(IDS, USER, c, r, 0), 11, 2, 11],
    [buildG2.requestDeposit(IDS, USER, c, g, lpReq, USER_Q, USER_S, 1000n, 1n, 0), 11, 21, 12],
    [buildG2.settleLocked(IDS, USER, c, g, ep), 16, 1, 13],
    [buildG2.collectLocked(IDS, USER, c, g, lot, ep, USER_Q), 8, 1, 14],
    [buildG2.recoverOrphan(IDS, c, g, TREASURY_ATA), 13, 1, 15],
    [buildG2.requestRedeem(IDS, USER, c, g, lpReq, USER_S, USER_Q, 1000n, 0n, 1, 0, 0), 10, 26, 16],
    [buildG2.assertPosition(IDS, g.portfolio, g.market, 2, 555_555n), 2, 10, 17],
    [buildG2.refundResetHolder(IDS, USER, c.curve, r.resetRecord, c.shares, USER_S, r.resetEscrow, USER_Q, 10n), 9, 9, 18],
    [buildG2.refreshCapacity(IDS, USER, c, g, g.matcherCtx), 10, 1, 19],
    [buildG2.clearActiveMarket(IDS, c, g), 3, 1, 20],
    [buildG2.executeLpRequest(IDS, USER, c, g, lpReq, USER, USER_Q, USER_S, g.depositEscrow, lot), 20, 1, 21],
    [buildG2.cancelLpRequest(IDS, USER, c, g, lpReq, USER, g.depositEscrow, USER_Q, IDS.quoteMint), 10, 1, 22],
  ];
  for (const [ix, accs, len, op] of cases) {
    assert.equal(ix.programId, IDS.launch);
    assert.equal(ix.keys.length, accs, `op ${op} account count`);
    assert.equal(ix.data.length, len, `op ${op} data length`);
    assert.equal(ix.data[0], op);
  }
  const buy = buildG2.buy(IDS, USER, USER_Q, USER_S, c, 10_000_000n, 5n, 1, 2, 3);
  assert.equal(buy.data[17], 1);
  assert.equal(buy.data.readUInt16LE(18), 2);
  assert.equal(buy.data.readUInt16LE(20), 3);

  const recA = feedRecordFor(IDS, MINT, 1, POOL);
  const recB = feedRecordFor(IDS, MINT, 3, POOL);
  const fd = feedFor(IDS, MINT);
  assert.equal(buildG2.feedObserve(IDS, USER, recA).keys.length, 4);
  assert.equal(buildG2.feedAggregate(IDS, USER, fd, recA, recB).data[0], 1);
  assert.equal(buildG2.feedAggregate(IDS, USER, fd, recA, recB, [c.mintState], false).keys.length, 6);
  assert.equal(buildG2.feedAggregate(IDS, USER, fd, recA, recB, [], true).data[0], 2);
});

test('G2 math helpers conserve value and match Launch.lean', () => {
  const target = tierTargetV2(0);
  assert.equal(target, 500_000_000n);
  const bq = buyQuoteV2({ reserve: 0n, target, virtualQuote: 19n * target, virtualShares: 4000n * target }, 30_000_000n);
  assert.ok(bq.totalCost <= 30_000_000n && bq.minted > 0n);
  const sq = sellQuoteV2({ reserve: bq.spend, virtualQuote: 19n * target + bq.spend, virtualShares: 4000n * target - bq.minted }, bq.minted, bq.minted);
  assert.equal(sq.output, bq.spend);
  assert.equal(availableQuoteV2(500n, 400n, 90n), 0n);
  assert.equal(availableQuoteV2(500n, 600n, 50n), 350n);
  assert.equal(lotPaymentV2(0n, 3n, 10n, 101n) + lotPaymentV2(3n, 7n, 10n, 101n), 101n);
  assert.equal(resetRefundV2(3n, 10n, 101n) + resetRefundV2(7n, 7n, 101n - resetRefundV2(3n, 10n, 101n)), 101n);
  const f1 = feeSplitV2(123456n, 0n);
  assert.equal(f1.lpPart * 10000n + f1.nextCarry, 123456n * 8000n);
});

test('CLI parseG2Args and helpText cover G2 commands', () => {
  const parsed = parseG2Args(['buy', MINT, '1000000', '--send', '--tier', '1', '--epoch', '2']);
  assert.equal(parsed.command, 'buy');
  assert.deepEqual(parsed.args, [MINT, '1000000']);
  assert.equal(parsed.opts.send, true);
  assert.equal(parsed.opts.tier, '1');
  assert.equal(parsed.opts.epoch, '2');
  assert.match(helpText(), /request-deposit/);
  assert.match(helpText(), /refresh-capacity/);
  assert.match(helpText(), /refund-reset/);
});
