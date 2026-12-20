// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';

const TERMS = JSON.parse(
  readFileSync(new URL('../../protocol/generations/g0002/spec/terms.json', import.meta.url), 'utf8'),
);
const term = id => TERMS.constants.find(c => c.id === id)?.value;

const MODELS = [
  [
    'G2SettlePositionedModel.antt',
    ['test_positioned_happy', 'test_reserve_protected', 'test_residual_pending', 'test_zero_rounded_residual'],
    [
      'settleLocked_zero_locked_refused',
      'availableQuote_zero_of_im_exceeds',
      'availableQuote_le_capital',
      'availableQuote_preserves_reserve',
      'settleLocked_preserves_reserve',
      'settleLocked_residual_nonzero_refused',
      'settleLocked_non_dilutive',
    ],
  ],
  [
    'G2ForwardPricingModel.antt',
    [
      'test_exec_same_round_refused',
      'test_exec_newer_round_allowed',
      'test_cancel_early_refused',
      'test_cancel_ready_blocked_until_expiry',
      'test_cancel_breaker_blocked_until_expiry',
      'test_cancel_non_owner_before_expiry_refused',
      'test_cancel_expired_permissionless',
      'test_cancel_resolved_immediate',
    ],
    [
      'execute_not_ready_refused',
      'execute_same_slot_refused',
      'execute_same_time_refused',
      'cancel_resolved_always_allowed',
      'cancel_early_always_refused',
      'cancel_ready_blocked_before_expiry',
      'cancel_breaker_blocked_before_expiry',
      'cancel_non_owner_blocked_before_expiry',
      'cancel_expired_permissionless',
    ],
  ],
  [
    'G2TwoHopAggregateModel.antt',
    [
      'test_two_hop_price',
      'test_two_hop_conf',
      'test_two_hop_depth',
      'test_pair_digest_match',
      'test_pair_digest_zero_refused',
      'test_agg_normal_publish',
      'test_agg_exact_replay_noop',
      'test_agg_replayed_refused',
      'test_agg_obs_slot_regression_refused',
      'test_agg_unarmed_refused',
      'test_arm_large_move',
      'test_arm_obs_slot_regression_refused',
      'test_arm_idempotent_noop',
      'test_arm_expired_rearm',
      'test_agg_confirm_in_window',
      'test_agg_expired_refused',
    ],
    [
      'pairDigest_zero_always_false',
      'evalAggregate_first_round_publishes',
      'evalAggregate_exact_replay_noop',
      'evalArm_no_data_refused',
      'evalArm_lotChanged_refused',
      'circuitAllowedBps_bounded',
      'twoHop_depth_monotone',
      'twoHop_interval_containment',
    ],
  ],
  [
    'G2UnderfundedResetModel.antt',
    [
      'test_reset_before_grace_refused',
      'test_reset_negative_clock_refused',
      'test_reset_nonce_exhausted_refused',
      'test_reset_at_threshold_refused',
      'test_reset_underfunded_allowed',
      'test_refund_partial',
      'test_refund_final_zero_dust',
    ],
    [
      'reset_nonzero_phase_refused',
      'reset_before_grace_refused',
      'reset_nonce_exhausted_refused',
      'reset_at_or_above_threshold_refused',
      'reset_underfunded_allowed',
      'refundDue_final_holder_exact',
      'refundDue_bounded',
    ],
  ],
];

test('G2 AnTT models carry SPDX headers, use Rattle std.Path/std.Bool, contain no holes/axioms, and define refl + universal proofs', () => {
  for (const [file, tests, theorems] of MODELS) {
    const src = readFileSync(new URL(`../antt/${file}`, import.meta.url), 'utf8');
    assert.match(src, /SPDX-License-Identifier: Apache-2\.0/, file);
    assert.match(src, /SPDX-FileCopyrightText: 2026 The PerpUp Authors/, file);
    assert.match(src, /from std\.Path use .*refl.*◌≡◌/, `${file} must import std.Path`);
    assert.doesNotMatch(src, /from std\.Eq\b/, `${file} must not import std.Eq`);
    assert.doesNotMatch(src, /from native\.Bool use .*\b(andb|orb)\b/, `${file} must import boolean connectives from std.Bool`);
    assert.doesNotMatch(src, /\b(sorry|hole|axiom|postulate)\b/i, `${file} must contain no holes/axioms`);
    for (const name of tests) {
      assert.match(src, new RegExp(`pub ${name}\\s*:`), `${file} missing ${name}`);
      assert.match(src, new RegExp(`^${name}\\s*=\\s*refl$`, 'm'), `${file} ${name} must be refl`);
    }
    for (const name of theorems) {
      assert.match(src, new RegExp(`pub ${name}\\s*:`), `${file} missing universal theorem ${name}`);
    }
  }
});

test('G2 AnTT model constants match g0002/spec/terms.json', () => {
  const exact = (src, name, value) =>
    assert.match(src, new RegExp(`^${name} = ${value}$`, 'm'), `${name} must equal ${value}`);

  const settle = readFileSync(new URL('../antt/G2SettlePositionedModel.antt', import.meta.url), 'utf8');
  const reserveMult = term('RESERVE_MULTIPLE');
  assert.match(settle, new RegExp(`\\(ltb \\(equity / ${reserveMult}\\) initialMargin\\)`));
  assert.match(settle, new RegExp(`\\(equity - ${reserveMult} \\* initialMargin\\)`));

  const fwd = readFileSync(new URL('../antt/G2ForwardPricingModel.antt', import.meta.url), 'utf8');
  exact(fwd, 'requestMinCancelSlots', term('REQUEST_MIN_CANCEL_SLOTS'));
  exact(fwd, 'requestExpirySlots', term('REQUEST_EXPIRY_SLOTS'));

  const two = readFileSync(new URL('../antt/G2TwoHopAggregateModel.antt', import.meta.url), 'utf8');
  exact(two, 'scaleE6', term('POS_SCALE'));
  exact(two, 'bpsDen', term('BPS'));
  exact(two, 'circuitBaseMoveBps', term('CIRCUIT_BASE_MOVE_BPS'));
  exact(two, 'circuitMoveBpsPerSec', term('CIRCUIT_MOVE_BPS_PER_SEC'));
  exact(two, 'circuitMaxWindowMoveBps', term('CIRCUIT_MAX_WINDOW_MOVE_BPS'));
  exact(two, 'circuitCooldownSeconds', term('CIRCUIT_COOLDOWN_SECONDS'));
  exact(two, 'circuitConfirmWindowSeconds', term('CIRCUIT_CONFIRM_WINDOW_SECONDS'));
  exact(two, 'priceAgreementBps', term('PRICE_AGREEMENT_BPS'));
  assert.match(two, /\(minNat dt 1000\)/, 'circuitAllowedBps must clamp elapsed seconds at 1000');

  const rst = readFileSync(new URL('../antt/G2UnderfundedResetModel.antt', import.meta.url), 'utf8');
  exact(rst, 'bpsDen', term('BPS'));
  exact(rst, 'curveResetMaxBps', term('CURVE_RESET_MAX_BPS'));
  exact(rst, 'curveResetGraceSeconds', term('CURVE_RESET_GRACE_SECONDS'));
  exact(rst, 'resetNonceMax', '65535');
});
