// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Offline tests of the market-journey builders (rehearse-market.mjs) against the layouts they are copied from:
// the FEED LiteSVM helpers (sources/feed/feed_tests.rs), the Launch tests and the fee-splitter tests.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { ED25519_PROGRAM, INSTRUCTIONS_SYSVAR, MSG_LEN, claimPayout, ed25519Data, feedSeeds, ix, observationMessage, poolOf, recordSeeds,
  splitFee, tradeFee } from './rehearse-market.mjs';
import { rehearsalMode, NOT_RUN } from './rehearse-lib.mjs';

const k = n => Buffer.alloc(32, n);
const obs = { genesis: k(1), program: k(2), mint: k(3), quote: k(4), venue: 0x0102, baseDecimals: 9, quoteDecimals: 6, dex: k(5), pool: k(6),
  price: 100_000_000n, conf: 100_000n, obsSlot: 300_000_010n, obsTime: 1_760_000_000n, signedSlot: 77n };

test('observation message: 256 bytes at the offsets of Feed.lean MsgOff (feed_tests.rs Obs::message)', () => {
  const m = observationMessage(obs);
  assert.equal(m.length, MSG_LEN);
  assert.equal(m.subarray(0, 16).toString(), 'PERPUP_FEED_OBS1');
  for (const [off, key] of [[16, 1], [48, 2], [80, 3], [112, 4], [152, 5], [184, 6]]) assert.deepEqual(m.subarray(off, off + 32), k(key));
  assert.equal(m.readUInt16LE(144), 0x0102); assert.equal(m[146], 9); assert.equal(m[147], 6); assert.equal(m.readUInt32LE(148), 0);
  assert.equal(m.readBigUInt64LE(216), 100_000_000n); assert.equal(m.readBigUInt64LE(224), 100_000n);
  assert.equal(m.readBigUInt64LE(232), 300_000_010n); assert.equal(m.readBigInt64LE(240), 1_760_000_000n); assert.equal(m.readBigUInt64LE(248), 77n);
});

test('Ed25519 data: one signature, every offset inside the instruction (ed25519_ix)', () => {
  const d = ed25519Data(k(7), Buffer.alloc(64, 8), Buffer.alloc(256, 9));
  assert.deepEqual([...d.subarray(0, 16)], [1, 0, 48, 0, 0xff, 0xff, 16, 0, 0xff, 0xff, 112, 0, 0, 1, 0xff, 0xff]);
  assert.deepEqual(d.subarray(16, 48), k(7)); assert.equal(d.length, 112 + 256);
  assert.equal(ix.ed25519(k(7), Buffer.alloc(64), Buffer.alloc(256)).programId, ED25519_PROGRAM);
});

test('PDA seeds and pools follow feed_tests.rs record_address, feed_address and pool_of', () => {
  assert.deepEqual(recordSeeds(k(3), 0x0201), [Buffer.from([0x65, 0x76, 0x01, 0x02]), k(3)]);
  assert.deepEqual(feedSeeds(k(3)), [Buffer.from('mfed'), k(3)]);
  const v = Buffer.alloc(2); v.writeUInt16LE(2);
  assert.deepEqual(poolOf(k(3), 2), createHash('sha256').update('pool').update(k(3)).update(v).digest());
});

test('instruction account lists match the LiteSVM builders', () => {
  const obsIx = ix.observe('F', 'P', 'R');
  assert.deepEqual(obsIx.keys.map(a => [a.pubkey, a.isSigner, a.isWritable]),
    [['P', true, true], ['R', false, true], [INSTRUCTIONS_SYSVAR, false, false], ['11111111111111111111111111111111', false, false], ['SysvarRent111111111111111111111111111111111', false, false]]);
  assert.deepEqual([...ix.aggregate('F', 'P', 'M', 'A', 'B').data], [1]);
  const P = { launch: 'L', core: 'C', adapter: 'AD', vault: 'V', matcher: 'MA', quoteMint: 'Q', dex: 'D', dexVault: 'DV', splitter: 'S' };
  const c = { curve: 'CU', escrow: 'E', shares: 'SH' };
  const m = { market: 'MK', oracle: 'O', adapter: 'MAD', vault: 'MV', portfolio: 'PF', vaultAuth: 'VA', vaultFee: 'VF', ctx: 'CTX', receipt: 'RC', splitEscrow: 'SE', recipient: 'RE' };
  const g = ix.graduate(P, 'X', c, m, { a: 'EA', b: 'EB', feed: 'FD' });
  assert.equal(g.keys.length, 27); assert.deepEqual([...g.data], [6]);
  assert.deepEqual(g.keys.slice(22, 25).map(a => a.pubkey), ['FD', 'EA', 'EB']);
  const cl = ix.claim(P, { owner: 'H', shares: 'HS', quote: 'HQ' }, c, m, 'T', 5n, 6n, 'FD');
  assert.equal(cl.keys.length, 22); assert.equal(cl.data.length, 18); assert.deepEqual(cl.keys.slice(20).map(a => a.pubkey), ['CTX', 'FD']);
  assert.equal(ix.claim(P, { owner: 'H', shares: 'HS', quote: 'HQ' }, c, m, 'T', 5n, 6n).keys.length, 20);
  const sc = ix.splitterCrank(P, m, 'T', 254);
  assert.equal(sc.keys.length, 11); assert.deepEqual([...sc.data], [0, 254]);
  const t = ix.trade(P, m, 'TP', 'TR', 'FD', { maxQty: 49_900n, limitPrice: 102_204_000n });
  assert.deepEqual([...t.data.subarray(0, 4)], [23, 1, 4, 1]); assert.equal(t.data.readBigUInt64LE(4), 49_900n); assert.equal(t.keys.length, 8);
});

test('fee, split and claim arithmetic follow the Launch and splitter tests', () => {
  assert.equal(tradeFee(49_900n, 100_200_000n, 30n), 2n * ((49_900n * 100_200_000n / 1_000_000n * 30n + 9_999n) / 10_000n));
  assert.deepEqual(splitFee(4_800_002n), { treasury: 960_000n, lp: 3_840_002n });
  assert.deepEqual(claimPayout({ shares: 10n, supply: 30n, held: 999n, totalShares: 1_000n, capital: 2_000n }), { burn: 333n, payout: 666n });
  assert.deepEqual(claimPayout({ shares: 30n, supply: 30n, held: 999n, totalShares: 1_000n, capital: 2_000n }), { burn: 999n, payout: 1_998n });
});

test('a draft or unbound receipt rehearses only with --draft-rehearsal and is labelled so deploy can never accept it', () => {
  assert.throws(() => rehearsalMode({ identityProfile: 'draft' }, false), /--draft-rehearsal/);
  assert.throws(() => rehearsalMode({ identityProfile: 'release' }, false), /configSha256/);
  const d = rehearsalMode({ identityProfile: 'draft' }, true);
  assert.equal(d.draft, true); assert.match(d.label('passed'), /^draft rehearsal \(never accepted by the release deployment tool\): passed$/);
  const r = rehearsalMode({ identityProfile: 'release', configSha256: 'a'.repeat(64) }, false);
  assert.equal(r.label('passed'), 'passed');
  assert.deepEqual(NOT_RUN, [], 'every journey is scripted');
});
