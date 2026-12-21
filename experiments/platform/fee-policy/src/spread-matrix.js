// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
const BPS_DEN = 10_000; // Percolator/Layout.lean:25.
const MAX_LEGS = 8; // Percolator/Layout.lean:34.
const MAX_AMM_COOLDOWN = 1_512_000; // Percolator/OracleAmmMatcher.lean:73.

export const generation2 = Object.freeze({
  baseSpreadBps: 15,
  reduceSpreadBps: 3,
  maxSkewBps: 18,
  crossBetaBps: 0,
  impactBps: 10,
  maxMoveBps: 75,
  tradeFeeBps: 10,
  lpFeeShareBps: 8000,
});

// Generation 2 spec/terms.json:482–625. This package uses one allowed market.
export const matcherDefaults = Object.freeze({
  paused: 0,
  nMkts: 1,
  impactBps: generation2.impactBps,
  confMultBps: 20_000,
  maxUtilBps: 15_000,
  toxicFlowMaxBps: 50,
  basisSurchargeBps: 0,
  quadImpactBps: 0,
  volMultBps: 10_000,
  ewmaDecaySlots: 150,
  cooldownSlots: 2667,
});

export const policy = Object.freeze({
  baseSpreadBps: Object.freeze({ min: 5, max: 25 }),
  reduceSpreadBps: Object.freeze({ min: 0, max: 5 }),
  crossBetaBps: 0,
  skewCapBps: 18,
});

const wireWidths = {
  paused: 8, nMkts: 8,
  baseSpreadBps: 64, reduceSpreadBps: 64, maxSkewBps: 64,
  impactBps: 64, confMultBps: 64, maxUtilBps: 64,
  crossBetaBps: 16, toxicFlowMaxBps: 16, basisSurchargeBps: 16,
  quadImpactBps: 16, volMultBps: 16, ewmaDecaySlots: 16, cooldownSlots: 64,
};

function isUnsigned(value, width) {
  return (typeof value === 'bigint' || Number.isSafeInteger(value)) &&
    value >= 0 && BigInt(value) < (1n << BigInt(width));
}

export function matcherRejection(params) {
  // OracleAmmMatcher.lean:809–826, 842–843 decode these unsigned scalars.
  for (const [field, width] of Object.entries(wireWidths)) {
    if (!isUnsigned(params[field], width)) return field + '.encoding';
  }
  const p = params;
  // OracleAmmMatcher.lean:812.
  if (p.paused > 1) return 'paused';
  if (p.nMkts < 1 || p.nMkts > MAX_LEGS) return 'nMkts';
  // OracleAmmMatcher.lean:828–840. At the coupled check, earlier
  // bounds keep both UInt64 sums in range.
  if (p.baseSpreadBps < 1 || p.baseSpreadBps > BPS_DEN) return 'baseSpreadBps';
  if (p.reduceSpreadBps > p.baseSpreadBps) return 'reduceSpreadBps';
  if (p.crossBetaBps > p.baseSpreadBps) return 'crossBetaBps';
  if (p.maxSkewBps > BPS_DEN) return 'maxSkewBps';
  if (BigInt(p.maxSkewBps) + BigInt(p.crossBetaBps) >
      BigInt(p.baseSpreadBps) + BigInt(p.reduceSpreadBps)) return 'skewPlusCross';
  if (p.impactBps > BPS_DEN) return 'impactBps';
  if (p.quadImpactBps > BPS_DEN) return 'quadImpactBps';
  if (p.toxicFlowMaxBps > BPS_DEN) return 'toxicFlowMaxBps';
  if (p.basisSurchargeBps > 50_000) return 'basisSurchargeBps';
  if (p.volMultBps > 50_000) return 'volMultBps';
  if (p.confMultBps < 10_000 || p.confMultBps > 50_000) return 'confMultBps';
  if (p.maxUtilBps < 1 || p.maxUtilBps > 20_000) return 'maxUtilBps';
  // OracleAmmMatcher.lean:844. The caller supplies the decoded value (zero if absent).
  if (p.cooldownSlots > MAX_AMM_COOLDOWN) return 'cooldownSlots';
  return null;
}

function setting(baseSpreadBps, reduceSpreadBps) {
  return {
    baseSpreadBps,
    reduceSpreadBps,
    crossBetaBps: policy.crossBetaBps,
    maxSkewBps: Math.min(policy.skewCapBps, baseSpreadBps + reduceSpreadBps),
  };
}

export function acceptsSpreadPolicy(p) {
  const { baseSpreadBps: base, reduceSpreadBps: reduce } = p;
  return Number.isInteger(base) && base >= policy.baseSpreadBps.min && base <= policy.baseSpreadBps.max &&
    Number.isInteger(reduce) && reduce >= policy.reduceSpreadBps.min && reduce <= policy.reduceSpreadBps.max &&
    p.crossBetaBps === policy.crossBetaBps && p.maxSkewBps === setting(base, reduce).maxSkewBps;
}

export const boundaryBase = Object.freeze({ ...matcherDefaults, ...setting(15, 3) });

const boundaries = [
  ['minimum-spreads', setting(5, 0), true, null],
  ['minimum-base-equals-maximum-reduce', setting(5, 5), true, null],
  ['maximum-spreads', setting(25, 5), true, null],
  ['one-below-skew-cap-transition', setting(12, 5), true, null],
  ['exact-skew-cap-transition', setting(13, 5), true, null],
  ['one-above-skew-cap-transition', setting(14, 5), true, null],
  ['base-below-policy', setting(4, 0), false, null],
  ['base-above-policy', setting(26, 5), false, null],
  ['reduce-below-policy', setting(5, -1), false, 'reduceSpreadBps.encoding'],
  ['reduce-above-policy-only', setting(15, 6), false, null],
  ['reduce-above-base', setting(5, 6), false, 'reduceSpreadBps'],
  ['fractional-base', setting(5.5, 0), false, 'baseSpreadBps.encoding'],
  ['nonzero-cross-beta', { ...setting(25, 0), crossBetaBps: 1 }, false, null],
  ['skew-below-derived', { maxSkewBps: 17 }, false, null],
  ['skew-above-cap-within-budget', { ...setting(25, 0), maxSkewBps: 19 }, false, null],
  ['skew-over-budget', { maxSkewBps: 19 }, false, 'skewPlusCross'],
  ['skew-plus-cross-over-budget', { crossBetaBps: 1 }, false, 'skewPlusCross'],
  ['cross-above-base', { crossBetaBps: 16, maxSkewBps: 0 }, false, 'crossBetaBps'],
  ['cross-u16-overflow', { crossBetaBps: 65_536 }, false, 'crossBetaBps.encoding'],
  ['zero-base', setting(0, 0), false, 'baseSpreadBps'],
  ['base-at-upstream-limit', { baseSpreadBps: 10_000, reduceSpreadBps: 10_000, maxSkewBps: 10_000, crossBetaBps: 10_000 }, false, null],
  ['base-above-upstream-limit', { baseSpreadBps: 10_001 }, false, 'baseSpreadBps'],
  ['skew-above-upstream-limit', { maxSkewBps: 10_001 }, false, 'maxSkewBps'],
  ['frozen-scalars-at-upstream-limits', {
    paused: 1, nMkts: 8, impactBps: 10_000, quadImpactBps: 10_000,
    toxicFlowMaxBps: 10_000, basisSurchargeBps: 50_000, volMultBps: 50_000,
    confMultBps: 50_000, maxUtilBps: 20_000, cooldownSlots: 1_512_000,
    ewmaDecaySlots: 65_535,
  }, true, null],
  ['frozen-scalars-at-upstream-minima', {
    confMultBps: 10_000, maxUtilBps: 1, cooldownSlots: 0,
  }, true, null],
  ['bad-pause-flag', { paused: 2 }, true, 'paused'],
  ['no-markets', { nMkts: 0 }, true, 'nMkts'],
  ['too-many-markets', { nMkts: 9 }, true, 'nMkts'],
  ['impact-over-limit', { impactBps: 10_001 }, true, 'impactBps'],
  ['quad-impact-over-limit', { quadImpactBps: 10_001 }, true, 'quadImpactBps'],
  ['toxic-flow-over-limit', { toxicFlowMaxBps: 10_001 }, true, 'toxicFlowMaxBps'],
  ['basis-surcharge-over-limit', { basisSurchargeBps: 50_001 }, true, 'basisSurchargeBps'],
  ['volatility-over-limit', { volMultBps: 50_001 }, true, 'volMultBps'],
  ['confidence-below-minimum', { confMultBps: 9999 }, true, 'confMultBps'],
  ['confidence-over-limit', { confMultBps: 50_001 }, true, 'confMultBps'],
  ['zero-utilization', { maxUtilBps: 0 }, true, 'maxUtilBps'],
  ['utilization-over-limit', { maxUtilBps: 20_001 }, true, 'maxUtilBps'],
  ['cooldown-over-limit', { cooldownSlots: 1_512_001 }, true, 'cooldownSlots'],
];

export function spreadMatrix() {
  const combinations = [];
  const fixedSkewFailures = [];
  for (let base = policy.baseSpreadBps.min; base <= policy.baseSpreadBps.max; base++) {
    for (let reduce = policy.reduceSpreadBps.min; reduce <= policy.reduceSpreadBps.max; reduce++) {
      const row = setting(base, reduce);
      const params = { ...matcherDefaults, ...row };
      const rejection = matcherRejection(params);
      combinations.push({ ...row, matcherAccepts: rejection === null, matcherRejection: rejection });
      const fixedSkewRejection = matcherRejection({ ...params, maxSkewBps: policy.skewCapBps });
      if (fixedSkewRejection !== null) {
        fixedSkewFailures.push({
          ...row, maxSkewBps: policy.skewCapBps, matcherRejection: fixedSkewRejection,
        });
      }
    }
  }
  return {
    generation2, policy, matcherDefaults, combinations, fixedSkewFailures, boundaryBase,
    boundaryCases: boundaries.map(([id, overrides, spreadPolicyAccepts, matcherRejection]) => ({
      id, overrides, spreadPolicyAccepts, matcherAccepts: matcherRejection === null, matcherRejection,
      accepted: spreadPolicyAccepts && matcherRejection === null,
    })),
  };
}
