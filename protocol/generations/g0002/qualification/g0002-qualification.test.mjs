// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import { Keypair, decodeBase58, encodeBase58 } from '../../../../client/lib/solana.mjs';
import { decodeLbPairHeader, dlmmBinPriceE6, estimateDlmmDepthWithinBps } from './meteora-dlmm.mjs';
import {
  FEED_MSG_LEN,
  OBS_FLAG_TWO_HOP_WSOL,
  computePairDigest,
  computeTwoHopUsdc,
  encodeObservationV3,
  selectBestRoute,
  signObservationV3,
  verifyObservationV3,
} from './two-hop.mjs';
import { evaluateCircuitBreaker } from './circuit-breaker.mjs';

const key = byte => encodeBase58(Buffer.alloc(32, byte));

test('meteora-dlmm bin prices, ±2% depth aggregation and LbPair header decoding', () => {
  assert.equal(dlmmBinPriceE6(0, 10, 6, 6, 0), 1_000_000n);
  const up = dlmmBinPriceE6(100, 10, 6, 6, 0);
  assert.ok(up > 1_100_000n && up < 1_110_000n, `expected ~1.105e6, got ${up}`);
  const down = dlmmBinPriceE6(-100, 10, 6, 6, 0);
  assert.ok(down > 900_000n && down < 910_000n, `expected ~0.905e6, got ${down}`);
  assert.equal(dlmmBinPriceE6(0, 10, 9, 6, -3), 1_000_000n);

  const depth = estimateDlmmDepthWithinBps({
    activeId: 0,
    binStep: 50,
    bandBps: 200,
    baseDecimals: 6,
    quoteDecimals: 6,
    lotExp: 0,
    bins: [
      { binId: -2, amountX: 0n, amountY: 5_000_000n },
      { binId: 0, amountX: 2_000_000n, amountY: 3_000_000n },
      { binId: 2, amountX: 4_000_000n, amountY: 0n },
      { binId: 100, amountX: 99_000_000n, amountY: 0n }, // outside ±2% band
    ],
  });
  assert.equal(depth.activeBins, 3);
  assert.equal(depth.bidDepthAtoms, 8_000_000n);
  assert.ok(depth.askDepthAtoms > 6_000_000n && depth.askDepthAtoms < 6_100_000n);

  // 9-decimal WSOL quote depth must be normalized to E6 so bid and ask match scale.
  // activeId=0 means 1 base atom = 1 quote atom => 1 whole base (1e6 atoms) = 0.001 WSOL (1_000 E6 WSOL),
  // while 1 whole WSOL (1e9 lamports) = 1_000_000 E6 WSOL.
  const wsolDepth = estimateDlmmDepthWithinBps({
    activeId: 0,
    binStep: 50,
    bandBps: 200,
    baseDecimals: 6,
    quoteDecimals: 9,
    lotExp: 0,
    bins: [{ binId: 0, amountX: 1_000_000n, amountY: 1_000_000_000n }],
  });
  assert.equal(wsolDepth.bidDepthE6, 1_000_000n);
  assert.equal(wsolDepth.askDepthE6, 1_000n);
  assert.equal(wsolDepth.depthE6, 1_001_000n);

  const buf = Buffer.alloc(904);
  buf.writeInt32LE(-42, 76);
  buf.writeUInt16LE(25, 80);
  decodeBase58(key(1), 32).copy(buf, 88);
  decodeBase58(key(2), 32).copy(buf, 120);
  decodeBase58(key(3), 32).copy(buf, 152);
  decodeBase58(key(4), 32).copy(buf, 184);
  const hdr = decodeLbPairHeader(buf);
  assert.equal(hdr.activeId, -42);
  assert.equal(hdr.binStep, 25);
  assert.equal(hdr.tokenXMint, key(1));
  assert.equal(hdr.reserveY, key(4));
  assert.throws(() => decodeLbPairHeader(Buffer.alloc(100)), /invalid length/);
});

test('two-hop pairDigest symmetry, outward rounding, routing and OBS3 Ed25519 sign/verify', () => {
  const d1 = computePairDigest({
    obsSlot: 1000n,
    obsTime: 1_760_000_000n,
    lotExp: -9,
    venueA: 1,
    poolA: key(0x11),
    priceA: 10_000_000n,
    confA: 100_000n,
    depthA: 5_000_000_000n,
    venueB: 3,
    poolB: key(0x22),
    priceB: 10_050_000n,
    confB: 120_000n,
    depthB: 6_000_000_000n,
  });
  const d2 = computePairDigest({
    obsSlot: 1000n,
    obsTime: 1_760_000_000n,
    lotExp: -9,
    venueA: 3,
    poolA: key(0x22),
    priceA: 10_050_000n,
    confA: 120_000n,
    depthA: 6_000_000_000n,
    venueB: 1,
    poolB: key(0x11),
    priceB: 10_000_000n,
    confB: 100_000n,
    depthB: 5_000_000_000n,
  });
  const d3 = computePairDigest({
    obsSlot: 1001n,
    obsTime: 1_760_000_000n,
    lotExp: -9,
    venueA: 1,
    poolA: key(0x11),
    priceA: 10_000_000n,
    confA: 100_000n,
    depthA: 5_000_000_000n,
    venueB: 3,
    poolB: key(0x22),
    priceB: 10_050_000n,
    confB: 120_000n,
    depthB: 6_000_000_000n,
  });
  assert.equal(d1.length, 24);
  assert.deepEqual(d1, d2);
  assert.notDeepEqual(d1, d3);

  const two = computeTwoHopUsdc({ priceWsolE6: 50_000n, confWsolE6: 500n, depthWsolE6: 100_000_000n, solPriceE6: 200_000_000n, solConfE6: 2_000_000n });
  assert.equal(two.priceUsdcE6, 10_000_000n);
  assert.equal(two.depthUsdcAtoms, 19_800_000_000n);
  assert.equal(two.confUsdcE6, 201_000n);

  assert.equal(
    selectBestRoute({
      directQuotes: [{ venue: 1, depth: 10n }, { venue: 3, depth: 20n }],
      wsolQuotes: [{ venue: 1, depth: 99n }, { venue: 2, depth: 99n }],
      solRef: { fresh: true },
    }).mode,
    'direct-usdc',
  );
  assert.equal(
    selectBestRoute({
      directQuotes: [{ venue: 1, depth: 10n }, { venue: 1, depth: 20n }],
      wsolQuotes: [{ venue: 1, depth: 50n }, { venue: 3, depth: 60n }],
      solRef: { fresh: true },
    }).flags,
    OBS_FLAG_TWO_HOP_WSOL,
  );
  // Rejects duplicate pool, >1% price disagreement, stale/non-zero lotExp/far-slot solRef.
  assert.equal(
    selectBestRoute({
      directQuotes: [{ venue: 1, pool: key(0x11), depth: 100n, price: 1_000_000n }, { venue: 2, pool: key(0x11), depth: 100n, price: 1_000_000n }],
    }),
    null,
  );
  assert.equal(
    selectBestRoute({
      directQuotes: [{ venue: 1, pool: key(0x11), depth: 100n, price: 1_000_000n }, { venue: 2, pool: key(0x22), depth: 100n, price: 1_050_000n }],
    }),
    null,
  );
  assert.equal(
    selectBestRoute({
      wsolQuotes: [{ venue: 1, pool: key(0x11), depth: 50n }, { venue: 3, pool: key(0x22), depth: 60n }],
      solRef: { fresh: true, lotExp: 0, obsSlot: 1010n },
      obsSlot: 1000n,
    }),
    null,
  );
  assert.equal(
    selectBestRoute({
      wsolQuotes: [{ venue: 1, pool: key(0x11), depth: 50n }, { venue: 3, pool: key(0x22), depth: 60n }],
      solRef: { fresh: true, lotExp: -3, obsSlot: 1000n },
      obsSlot: 1000n,
    }),
    null,
  );

  const kp = Keypair.generate();
  const obs = {
    genesis: key(0x01),
    program: key(0x02),
    mint: key(0x33),
    pool: key(0x11),
    peerPool: key(0x22),
    venue: 1,
    peerVenue: 3,
    baseDecimals: 6,
    quoteDecimals: 6,
    lotExp: -9,
    flags: 0,
    price: 10_000_000n,
    conf: 100_000n,
    depth: 15_000_000_000n,
    obsSlot: 1000n,
    obsTime: 1_760_000_000n,
    signedSlot: 1000n,
    pairDigest: d1,
  };
  const { message, signature } = signObservationV3(obs, kp);
  assert.equal(message.length, FEED_MSG_LEN);
  assert.equal(encodeObservationV3(obs).subarray(0, 16).toString('ascii'), 'PERPUP_FEED_OBS3');
  assert.equal(verifyObservationV3(message, signature, kp.publicKey), true);
  message[200] ^= 1;
  assert.equal(verifyObservationV3(message, signature, kp.publicKey), false);
});

test('circuit-breaker state machine handles publish, arm, cooldown, confirm and expiry', () => {
  const base = { price: 10_000_000n, publishTime: 1_000n, breakerState: 0, pendingBreakerPrice: 0n, pendingBreakerTime: 0n };
  assert.equal(evaluateCircuitBreaker(base, 10_400_000n, 1_001n).action, 'publish');
  assert.equal(evaluateCircuitBreaker(base, 12_000_000n, 1_001n).action, 'arm');
  // Time-scaled cap opens up to 35% (20% move allowed after 200s).
  assert.equal(evaluateCircuitBreaker(base, 12_000_000n, 1_200n).action, 'publish');

  // +50% move exceeds the 35% hard window cap at any dt.
  assert.equal(evaluateCircuitBreaker(base, 15_000_000n, 1_001n).action, 'arm');
  assert.equal(evaluateCircuitBreaker(base, 10_400_000n, 1_000n).action, 'replayed');
  assert.equal(evaluateCircuitBreaker(base, 15_000_000n, 1_001n, { lotChanged: true }).action, 'lot_change_blocked');
  const armed = { ...base, breakerState: 1, pendingBreakerPrice: 15_000_000n, pendingBreakerTime: 1_001n };
  assert.equal(evaluateCircuitBreaker(armed, 15_000_000n, 1_200n).action, 'wait_cooldown');
  assert.equal(evaluateCircuitBreaker(armed, 15_050_000n, 1_350n).action, 'confirm');
  assert.equal(evaluateCircuitBreaker(armed, 16_000_000n, 1_350n).action, 'wait_expiry');
  assert.equal(evaluateCircuitBreaker(armed, 10_200_000n, 1_100n).action, 'publish');
  assert.equal(evaluateCircuitBreaker(armed, 15_000_000n, 2_202n).action, 'rearm_expired');
});
