// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Off-chain circuit-breaker planner matching `sources/feed/Feed.lean:695-747`
 * and `protocol/generations/g0002/spec/terms.json`. Zero external dependencies.
 */
import { readFileSync } from 'node:fs';

const TERMS = JSON.parse(readFileSync(new URL('../spec/terms.json', import.meta.url), 'utf8'));
const termBig = id => BigInt(TERMS.constants.find(c => c.id === id).value);

export const BPS = termBig('BPS');
export const PRICE_AGREEMENT_BPS = termBig('PRICE_AGREEMENT_BPS');
export const CIRCUIT_BASE_MOVE_BPS = termBig('CIRCUIT_BASE_MOVE_BPS');
export const CIRCUIT_MOVE_BPS_PER_SEC = termBig('CIRCUIT_MOVE_BPS_PER_SEC');
export const CIRCUIT_MAX_WINDOW_MOVE_BPS = termBig('CIRCUIT_MAX_WINDOW_MOVE_BPS');
export const CIRCUIT_COOLDOWN_SECONDS = termBig('CIRCUIT_COOLDOWN_SECONDS');
export const CIRCUIT_CONFIRM_WINDOW_SECONDS = termBig('CIRCUIT_CONFIRM_WINDOW_SECONDS');
export const CIRCUIT_MAX_AGE_SECONDS = CIRCUIT_COOLDOWN_SECONDS + CIRCUIT_CONFIRM_WINDOW_SECONDS;

export function circuitAllowedBps(dtSeconds) {
  const dt = BigInt(dtSeconds) > 0n ? BigInt(dtSeconds) : 0n;
  const clamped = dt < 1000n ? dt : 1000n;
  const allowed = CIRCUIT_BASE_MOVE_BPS + clamped * CIRCUIT_MOVE_BPS_PER_SEC;
  return allowed < CIRCUIT_MAX_WINDOW_MOVE_BPS ? allowed : CIRCUIT_MAX_WINDOW_MOVE_BPS;
}

/**
 * Evaluates a candidate aggregated price against the current on-chain FEED v2 state:
 * returns `{ action: 'publish' | 'arm' | 'wait_cooldown' | 'wait_expiry' | 'confirm' | 'rearm_expired' | 'replayed' | 'lot_change_blocked', waitSeconds, moveBps }`.
 */
export function evaluateCircuitBreaker(feedState, candidatePrice, nowSec, { lotChanged = false } = {}) {
  const price = BigInt(candidatePrice);
  const now = BigInt(nowSec);
  const prevPrice = BigInt(feedState?.price ?? 0n);
  if (prevPrice === 0n) return { action: 'publish', waitSeconds: 0n, moveBps: 0n };

  const prevTime = BigInt(feedState?.publishTime ?? now);
  if (feedState?.publishTime !== undefined && now <= prevTime) {
    return { action: 'replayed', waitSeconds: 0n, moveBps: 0n };
  }
  const dt = now - prevTime;
  const delta = price >= prevPrice ? price - prevPrice : prevPrice - price;
  const moveBps = (delta * BPS) / prevPrice;
  const maxDelta = (prevPrice * circuitAllowedBps(dt)) / BPS;
  if (delta <= maxDelta) return { action: 'publish', waitSeconds: 0n, moveBps };
  if (lotChanged) return { action: 'lot_change_blocked', waitSeconds: 0n, moveBps };

  const bState = Number(feedState?.breakerState ?? 0);
  if (bState !== 1) return { action: 'arm', waitSeconds: CIRCUIT_COOLDOWN_SECONDS, moveBps };

  const bTime = BigInt(feedState?.pendingBreakerTime ?? 0n);
  const bPrice = BigInt(feedState?.pendingBreakerPrice ?? 0n);
  const age = now > bTime ? now - bTime : 0n;
  if (age < CIRCUIT_COOLDOWN_SECONDS) {
    return { action: 'wait_cooldown', waitSeconds: CIRCUIT_COOLDOWN_SECONDS - age, moveBps };
  }
  if (age > CIRCUIT_MAX_AGE_SECONDS) {
    return { action: 'rearm_expired', waitSeconds: CIRCUIT_COOLDOWN_SECONDS, moveBps };
  }
  const lo = price < bPrice ? price : bPrice;
  const hi = price > bPrice ? price : bPrice;
  const band = (lo * PRICE_AGREEMENT_BPS) / BPS;
  if (hi - lo <= band) return { action: 'confirm', waitSeconds: 0n, moveBps };
  return { action: 'wait_expiry', waitSeconds: CIRCUIT_MAX_AGE_SECONDS - age + 1n, moveBps };
}
