// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Opus F-1 regression. Run with the G1 release and qualified upstream directories.
//   AUDIT_RELEASE_DIR=<release-elf-dir> AUDIT_UPSTREAM_DIR=<upstream-elf-dir> \
//   node --test protocol/generations/g0001/audit-opus/release-upstream-bytes.test.mjs
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {checkReleaseManifest} from '../../../../tools/spec/check-spec.mjs';

const terms = JSON.parse(readFileSync(new URL('../spec/terms.json', import.meta.url), 'utf8'));
import {verifyCurrentPin} from '../../../../tools/spec/g1-pins.mjs';
const rel = process.env.AUDIT_RELEASE_DIR, up = process.env.AUDIT_UPSTREAM_DIR;
const sha = b => createHash('sha256').update(b).digest('hex');

test('a release with non-qualified upstream bytes fails the manifest verifier', {skip: !rel || !up}, () => {
  const build = JSON.parse(readFileSync(rel + '/input.json', 'utf8'));
  const elf = {
    launch: readFileSync(rel + '/launch.so'),
    feed: readFileSync(rel + '/feed/perpup_feed.so'),
    adapter: readFileSync(up + '/OracleAdapter.so'),
    matcher: readFileSync(up + '/OracleAmmMatcher.so'),
    core: Buffer.from(readFileSync(up + '/Core.so')),
  };
  const hashes = verifyCurrentPin();
  for (const role of Object.keys(hashes)) assert.equal(sha(elf[role]), hashes[role]);
  for (const changed of [null, ...Object.keys(hashes)]) {
    const original = changed && elf[changed];
    if (changed) {
      elf[changed] = Buffer.from(original);
      elf[changed][original.length-1] ^= 0xff;
    }
    build.sha256 = Object.fromEntries(Object.entries(elf).map(([k, v]) => [k, sha(v)]));
    const programs = {core: 'CORE_PROGRAM', adapter: 'ADAPTER_PROGRAM', matcher: 'MATCHER_PROGRAM',
      launch: 'LAUNCH_PROGRAM', feed: 'FEED_PROGRAM'};
    const manifest = {generation: 'g0001', profile: 'release', feedProfile: 'release',
      cluster: build.cluster, genesisHash: build.genesisHash, quoteMint: build.quoteMint,
      upstream: build.upstream, sha256: build.sha256, dex: build.identities.DEX,
      treasuryOwner: build.identities.TREASURY_OWNER, feedPublisher: build.publisher,
      programs: Object.fromEntries(Object.entries(programs).map(([r, id]) => [r, build.identities[id]]))};
    const observed = {genesisHash: build.genesisHash, dexQuoteMint: build.quoteMint, rentExemptionThreshold: 2,
      executables: Object.fromEntries(Object.entries(programs).map(([r, id]) =>
        [r, {programId: build.identities[id], elfBase64: elf[r].toString('base64')}]))};
    const errors = checkReleaseManifest(terms, build, manifest, observed);
    assert.deepEqual(errors, changed ? [changed + ' executable differs from the qualified G1 candidate'] : []);
    if (changed) elf[changed] = original;
  }
});
