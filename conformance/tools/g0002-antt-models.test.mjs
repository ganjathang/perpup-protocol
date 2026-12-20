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
  ['G2SettlePositionedModel.antt', ['test_positioned_happy', 'test_reserve_protected', 'test_residual_pending', 'test_zero_rounded_residual']],
  ['G2ForwardPricingModel.antt', ['test_exec_same_round_refused', 'test_exec_newer_round_allowed', 'test_cancel_early_refused', 'test_cancel_ready_blocked_until_expiry', 'test_cancel_breaker_blocked_until_expiry', 'test_cancel_non_owner_before_expiry_refused', 'test_cancel_expired_permissionless', 'test_cancel_resolved_immediate']],
  ['G2TwoHopAggregateModel.antt', ['test_two_hop_price', 'test_two_hop_conf', 'test_two_hop_depth', 'test_pair_digest_match', 'test_pair_digest_zero_refused', 'test_agg_normal_publish', 'test_agg_replayed_refused', 'test_agg_unarmed_refused', 'test_arm_large_move', 'test_arm_idempotent_noop', 'test_arm_expired_rearm', 'test_agg_confirm_in_window', 'test_agg_expired_refused']],
  ['G2UnderfundedResetModel.antt', ['test_reset_before_grace_refused', 'test_reset_at_threshold_refused', 'test_reset_underfunded_allowed', 'test_refund_partial', 'test_refund_final_zero_dust']],
];

test('G2 AnTT models carry SPDX headers, use Rattle std.Path/std.Bool, contain no holes/axioms, and define refl checks', () => {
  for (const [file, tests] of MODELS) {
    const src = readFileSync(new URL(`../antt/${file}`, import.meta.url), 'utf8');
    assert.match(src, /SPDX-License-Identifier: Apache-2\.0/, file);
    assert.match(src, /SPDX-FileCopyrightText: 2026 The PerpUp Authors/, file);
    assert.match(src, /from std\.Path use refl, ◌≡◌/, `${file} must import std.Path`);
    assert.doesNotMatch(src, /from std\.Eq\b/, `${file} must not import std.Eq`);
    assert.doesNotMatch(src, /from native\.Bool use .*\b(andb|orb)\b/, `${file} must import boolean connectives from std.Bool`);
    assert.doesNotMatch(src, /\b(sorry|hole|axiom|postulate)\b/i, `${file} must contain no holes/axioms`);
    for (const name of tests) {
      assert.match(src, new RegExp(`pub ${name}\\s*:`), `${file} missing ${name}`);
      assert.match(src, new RegExp(`^${name}\\s*=\\s*refl$`, 'm'), `${file} ${name} must be refl`);
    }
  }
});

test('G2 AnTT model constants match g0002/spec/terms.json', () => {
  const fwd = readFileSync(new URL('../antt/G2ForwardPricingModel.antt', import.meta.url), 'utf8');
  assert.match(fwd, new RegExp(`requestMinCancelSlots = ${term('REQUEST_MIN_CANCEL_SLOTS')}`));
  assert.match(fwd, new RegExp(`requestExpirySlots = ${term('REQUEST_EXPIRY_SLOTS')}`));

  const two = readFileSync(new URL('../antt/G2TwoHopAggregateModel.antt', import.meta.url), 'utf8');
  assert.match(two, new RegExp(`circuitBaseMoveBps = ${term('CIRCUIT_BASE_MOVE_BPS')}`));
  assert.match(two, new RegExp(`circuitMoveBpsPerSec = ${term('CIRCUIT_MOVE_BPS_PER_SEC')}`));
  assert.match(two, new RegExp(`circuitMaxWindowMoveBps = ${term('CIRCUIT_MAX_WINDOW_MOVE_BPS')}`));
  assert.match(two, new RegExp(`circuitCooldownSeconds = ${term('CIRCUIT_COOLDOWN_SECONDS')}`));
  assert.match(two, new RegExp(`circuitConfirmWindowSeconds = ${term('CIRCUIT_CONFIRM_WINDOW_SECONDS')}`));
  assert.match(two, new RegExp(`priceAgreementBps = ${term('PRICE_AGREEMENT_BPS')}`));

  const rst = readFileSync(new URL('../antt/G2UnderfundedResetModel.antt', import.meta.url), 'utf8');
  assert.match(rst, new RegExp(`curveResetMaxBps = ${term('CURVE_RESET_MAX_BPS')}`));
  assert.match(rst, new RegExp(`curveResetGraceSeconds = ${term('CURVE_RESET_GRACE_SECONDS')}`));
});
