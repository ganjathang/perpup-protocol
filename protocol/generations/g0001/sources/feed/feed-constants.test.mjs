// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import {encodeBase58} from '../../../../../client/lib/solana.mjs';
import {renderFeedConfig, terms} from './feed-constants.mjs';

const draft = renderFeedConfig('draft');
const fixture = encodeBase58(Buffer.from(draft.rust.match(/FEED_PUBLISHER:.* = \[([^\]]+)\]/)[1].split(', ').map(Number)));
const input = {
  profile: 'release', feedProfile: 'release', upstream: terms.upstream,
  identities: Object.fromEntries(['LAUNCH_PROGRAM','CORE_PROGRAM','FEED_PROGRAM','ADAPTER_PROGRAM',
    'MATCHER_PROGRAM','DEX','TREASURY_OWNER'].map((id,i) => [id,encodeBase58(Buffer.alloc(32,i+1))])),
  cluster: 'devnet',
  genesisHash: terms.releaseProfile.genesis,
  quoteMint: encodeBase58(Buffer.alloc(32, 0x71)),
  publisher: encodeBase58(Buffer.alloc(32, 0x72)),
};

test('FEED config renders the signed exponent bytes and registered venues from the specification', () => {
  assert.match(draft.lean, /LOT_EXP_MIN : UInt8 := 247/);
  assert.match(draft.lean, /LOT_EXP_MAX : UInt8 := 18/);
  assert.match(draft.lean, /venue == 1 \|\| venue == 2 \|\| venue == 3/);
  assert.match(draft.lean, /MAX_DEPTH : UInt64 := 100000000000000000/);
  const release = renderFeedConfig('release', input);
  assert.notEqual(release.rust, draft.rust);
  assert.match(release.rust, /FEED_PUBLISHER: \[u8; 32\] = \[114, 114, /);
  assert.throws(() => renderFeedConfig('draft', input), /fixture publisher only/);
});

test('release FEED configuration refuses forbidden inputs before producing source', () => {
  for (const field of ['profile','feedProfile']) {
    for (const value of ['draft',undefined])
      assert.throws(() => renderFeedConfig('release', {...input, [field]:value}), /explicit release profiles/);
  }
  assert.throws(() => renderFeedConfig('release', {...input, identities:{}}), /CORE_PROGRAM/);
  assert.throws(() => renderFeedConfig('release'), /release build input required/);
  assert.throws(() => renderFeedConfig('release', {...input, cluster: 'mainnet-beta'}), /cluster/);
  assert.throws(() => renderFeedConfig('release', {...input, genesisHash: terms.releaseProfile.forbiddenGenesis[0].hash}), /genesis/);
  for (const {mint} of terms.releaseProfile.forbiddenCollateral) {
    assert.throws(() => renderFeedConfig('release', {...input, quoteMint: mint}), /real collateral/);
  }
  assert.throws(() => renderFeedConfig('release', {...input, publisher: fixture}), /draft fixture publisher/);
  assert.throws(() => renderFeedConfig('release', {...input, publisher: '11111111111111111111111111111111'}), /non-placeholder/);
});
