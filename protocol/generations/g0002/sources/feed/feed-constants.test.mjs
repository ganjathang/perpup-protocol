// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {encodeBase58} from '../../../../../client/lib/solana.mjs';
import {renderFeedConfig, terms} from './feed-constants.mjs';

const draft = renderFeedConfig('draft');
const extractBytes = (rust, name) =>
  encodeBase58(Buffer.from(rust.match(new RegExp(`${name}:.* = \\[([^\\]]+)\\]`))[1].split(', ').map(Number)));
const pubFixture = extractBytes(draft.rust, 'FEED_PUBLISHER');
const launchFixture = extractBytes(draft.rust, 'FEED_LAUNCH_PROGRAM');

const input = {
  profile: 'release', feedProfile: 'release', upstream: terms.upstream,
  identities: Object.fromEntries(['LAUNCH_PROGRAM', 'CORE_PROGRAM', 'FEED_PROGRAM', 'ADAPTER_PROGRAM',
    'MATCHER_PROGRAM', 'DEX', 'TREASURY_OWNER'].map((id, i) => [id, encodeBase58(Buffer.alloc(32, i + 1))])),
  cluster: 'devnet',
  genesisHash: terms.releaseProfile.genesis,
  quoteMint: encodeBase58(Buffer.alloc(32, 0x71)),
  publisher: encodeBase58(Buffer.alloc(32, 0x72)),
};

test('FEED v2 config renders G2 constants, WSOL_MINT, LAUNCH_PROGRAM and venues', () => {
  assert.equal(terms.generation, 'g0002');
  assert.match(draft.lean, /namespace PerpUpG0002\.FeedConfig/);
  assert.match(draft.lean, /LAUNCH_PROGRAM_W0 : UInt64 := 0x/);
  assert.match(draft.lean, /WSOL_MINT_W0 : UInt64 := 0x/);
  assert.match(draft.lean, /LOT_EXP_MIN : UInt8 := 247/);
  assert.match(draft.lean, /LOT_EXP_MAX : UInt8 := 18/);
  assert.match(draft.lean, /MAX_REF_SLOT_DELTA : UInt64 := 2/);
  assert.match(draft.lean, /CIRCUIT_BASE_MOVE_BPS : UInt64 := 500/);
  assert.match(draft.lean, /CIRCUIT_MOVE_BPS_PER_SEC : UInt64 := 50/);
  assert.match(draft.lean, /CIRCUIT_MAX_WINDOW_MOVE_BPS : UInt64 := 3500/);
  assert.match(draft.lean, /CIRCUIT_COOLDOWN_SECONDS : UInt64 := 300/);
  assert.match(draft.lean, /venue == 1 \|\| venue == 2 \|\| venue == 3/);
  const release = renderFeedConfig('release', input);
  assert.notEqual(release.rust, draft.rust);
  assert.match(release.rust, /FEED_PUBLISHER: \[u8; 32\] = \[114, 114, /);
  assert.match(release.rust, /FEED_LAUNCH_PROGRAM: \[u8; 32\] = \[1, 1, /);
  assert.throws(() => renderFeedConfig('draft', input), /fixture keys only/);
});

test('release FEED v2 configuration refuses draft, placeholder and forbidden inputs', () => {
  for (const field of ['profile', 'feedProfile']) {
    for (const value of ['draft', undefined])
      assert.throws(() => renderFeedConfig('release', {...input, [field]: value}), /explicit release profiles/);
  }
  assert.throws(() => renderFeedConfig('release'), /release build input required/);
  assert.throws(() => renderFeedConfig('release', {...input, identities: {}}), /LAUNCH_PROGRAM/);
  assert.throws(() => renderFeedConfig('release', {
    ...input, identities: {...input.identities, LAUNCH_PROGRAM: launchFixture},
  }), /draft fixture LAUNCH_PROGRAM/);
  assert.throws(() => renderFeedConfig('release', {
    ...input, identities: {...input.identities, LAUNCH_PROGRAM: '11111111111111111111111111111111'},
  }), /non-placeholder/);
  assert.throws(() => renderFeedConfig('release', {...input, cluster: 'mainnet-beta'}), /cluster/);
  assert.throws(() => renderFeedConfig('release', {...input, genesisHash: terms.releaseProfile.forbiddenGenesis[0].hash}), /genesis/);
  for (const {mint} of terms.releaseProfile.forbiddenCollateral) {
    assert.throws(() => renderFeedConfig('release', {...input, quoteMint: mint}), /real collateral/);
  }
  assert.throws(() => renderFeedConfig('release', {...input, publisher: pubFixture}), /draft fixture publisher/);
  assert.throws(() => renderFeedConfig('release', {...input, publisher: '11111111111111111111111111111111'}), /non-placeholder/);
});

test('Feed.lean does not lift eager memory binds before hasData short-circuit', () => {
  const src = readFileSync(new URL('./Feed.lean', import.meta.url), 'utf8');
  assert.doesNotMatch(src, /hasData\s*&&[^\n]*←/, 'eager Lean do-bind in hasData && reads uninitialized account data under sBPF direct mapping');
  assert.match(src, /let lotChanged ←\s*\n\s*if hasData then\s*\n\s*let curLotExp ← loadU8 f FeedSrc\.lotExp/);
});
