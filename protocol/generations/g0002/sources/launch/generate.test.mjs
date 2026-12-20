// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import { renderLaunchConfig } from './generate.mjs';

test('Launch v2 draft codegen renders G2 constants, identities and collect23', () => {
  const { termsLean, accountsLean, rust } = renderLaunchConfig('draft');
  assert.match(termsLean, /namespace PerpUpG0002\.Launch/);
  assert.match(termsLean, /abbrev MARKET_MAX_STALENESS_SLOTS : UInt64 := 9000/);
  assert.match(termsLean, /abbrev CURVE_RESET_MAX_BPS : UInt64 := 500/);
  assert.match(termsLean, /abbrev REQUEST_MIN_CANCEL_SLOTS : UInt64 := 150/);
  assert.match(termsLean, /abbrev REQUEST_EXPIRY_SLOTS : UInt64 := 1800/);
  assert.match(termsLean, /abbrev DEPOSIT_MAX_PENDING_PROFIT_BPS : UInt64 := 500/);
  assert.match(termsLean, /abbrev CAPACITY_REFRESH_MIN_DELTA_BPS : UInt64 := 1000/);
  assert.match(termsLean, /def tierTarget \(tier : UInt8\) : UInt64 := if tier == 0 then 500000000/);
  assert.match(accountsLean, /def collect23 \(a0 arr : Ptr\)/);
  assert.match(accountsLean, /def collect20 \(a0 arr : Ptr\)/);
  assert.match(accountsLean, /def collect2 \(a0 arr : Ptr\)/);
  assert.match(rust, /pub const LAUNCH_CORE_PROGRAM: \[u8; 32\] = \[/);
  assert.match(rust, /pub const LAUNCH_FEED_PROGRAM: \[u8; 32\] = \[/);
});

test('Launch v2 release codegen rejects invalid profiles, missing inputs and placeholders', () => {
  assert.throws(() => renderLaunchConfig('draft', {}), /fixture keys only/);
  assert.throws(() => renderLaunchConfig('staging'), /expected draft or release/);
  assert.throws(() => renderLaunchConfig('release'), /release build input required/);
  assert.throws(() => renderLaunchConfig('release', { profile: 'draft', feedProfile: 'release' }), /explicit release profiles/);
  assert.throws(
    () => renderLaunchConfig('release', {
      profile: 'release',
      feedProfile: 'release',
      quoteMint: '11111111111111111111111111111111',
      identities: {},
    }),
    /./,
  );
});
