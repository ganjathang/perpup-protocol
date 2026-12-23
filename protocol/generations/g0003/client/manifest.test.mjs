// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {decodeAccount} from './accounts.mjs';
import {releaseAddress} from './addresses.mjs';
import {encodeBase58} from '../../../../client/lib/solana.mjs';
import {loadSuite, manifestParts, manifestVector} from './fixtures/load.mjs';
import {executableDigest, manifestDigest, parseManifest, releaseDifferences, sharedAccounts} from './manifest.mjs';

const base58 = hex => encodeBase58(Buffer.from(hex, 'hex'));
const {identities, find} = loadSuite('graduation');
const record = decodeAccount('release', find('graduation').before.get(releaseAddress(identities.register, 1)).data);
const parts = manifestParts(identities, record);
const manifest = {version: 1, clusterGenesisHash: base58('11'.repeat(32)), ...parts, digest: manifestDigest(parts), lookupTable: null};

test('the digest is the one the real Register stored for the real programs', () => {
  assert.equal(manifest.digest, record.manifest.toString('hex'));
  assert.deepEqual(releaseDifferences(record, manifest), []);
});

test('the digest is that of the vector in the harness, whose executables are small', () => {
  const v = manifestVector();
  const at = (from, size) => v.manifestInput.slice(2 * from, 2 * (from + size));
  const [wrapper, verifier, feedProgram, ...components] = v.programs;
  // Preimage: domain, sequence, five numbers, count, then predecessor and seven keys of 32 bytes.
  const keyAt = index => base58(at(29 + 32 * index, 32));
  const digest = manifestDigest({
    platform: {quoteMint: keyAt(4), tokenProgram: keyAt(5)},
    release: {sequence: String(v.sequence), predecessor: keyAt(0), handoverIface: 1, verifierIface: 1, evidenceTimeOffset: 93, evidenceSlotOffset: 125, evidenceMinSize: 304,
      schemaId: v.schemaId, wrapper: base58(wrapper.program), verifier: base58(verifier.program), feedProgram: base58(feedProgram.program),
      components: components.map(c => base58(c.program)), vault: keyAt(6), preState: keyAt(7), policy: at(29 + 32 * (8 + components.length), 32), qualification: v.qualification},
    executables: {wrapper: executableDigest(Buffer.from(wrapper.programData, 'hex')), verifier: executableDigest(Buffer.from(verifier.programData, 'hex')),
      feedProgram: executableDigest(Buffer.from(feedProgram.programData, 'hex')), components: components.map(c => executableDigest(Buffer.from(c.programData, 'hex')))},
  });
  assert.equal(digest, v.manifest);
});

test('a manifest is refused when a field is missing, unknown, malformed or not covered by the digest', () => {
  assert.deepEqual(parseManifest(manifest), manifest);
  const edited = change => { const copy = structuredClone(manifest); change(copy); return () => parseManifest(copy); };
  assert.throws(edited(m => { m.version = 2; }), /unknown version/);
  assert.throws(edited(m => { delete m.release.vault; }), /release\.vault/);
  assert.throws(edited(m => { m.release.note = 'x'; }), /unknown field release\.note/);
  assert.throws(edited(m => { m.extra = {}; }), /unknown field manifest\.extra/);
  assert.throws(edited(m => { delete m.platform; }), /platform is missing/);
  assert.throws(edited(m => { m.release.sequence = 1; }), /release\.sequence/);
  assert.throws(edited(m => { m.executables.components.pop(); }), /executables\.components/);
  assert.throws(edited(m => { m.release.vault = identities.wrapper; }), /digest does not belong/);
  assert.throws(edited(m => { delete m.clusterGenesisHash; }), /clusterGenesisHash/);
  assert.throws(edited(m => { delete m.lookupTable; }), /lookupTable/);
  assert.throws(edited(m => { delete m.executables.curve; }), /executables\.curve/);
  assert.throws(() => parseManifest(null), /unknown version/);
});

test('inherited names and values that only look like addresses are refused', () => {
  const edited = change => { const copy = structuredClone(manifest); change(copy); return () => parseManifest(copy); };
  for (const name of ['constructor', 'toString', 'hasOwnProperty']) {
    assert.throws(edited(m => { m.release[name] = 'x'; }), new RegExp(`unknown field release\\.${name}`));
    assert.throws(edited(m => { m[name] = {}; }), new RegExp(`unknown field manifest\\.${name}`));
  }
  assert.throws(edited(m => { m.release.vault = [m.release.vault]; }), /release\.vault/);
  assert.throws(edited(m => { m.clusterGenesisHash = [m.clusterGenesisHash]; }), /clusterGenesisHash/);
});

test('a parsed manifest cannot be changed, also not through the value it was read from', () => {
  const source = structuredClone(manifest);
  const parsed = parseManifest(source);
  source.release.qualification = '00'.repeat(32);
  assert.equal(parsed.release.qualification, manifest.release.qualification);
  assert.throws(() => { parsed.release.qualification = '00'.repeat(32); }, TypeError);
  assert.throws(() => { parsed.release.components[0] = parsed.release.vault; }, TypeError);
  assert.throws(() => { parsed.digest = '00'.repeat(32); }, TypeError);
});

test('the lookup table is pinned with exactly the thirteen shared accounts', () => {
  const addresses = sharedAccounts(manifest);
  assert.equal(new Set(addresses).size, 13);
  const table = {address: identities.dex, addresses};
  const withTable = lookupTable => () => parseManifest({...manifest, lookupTable});
  assert.deepEqual(withTable({...table, addresses: addresses.toReversed()})().lookupTable.addresses, addresses.toReversed());
  assert.throws(withTable({...table, addresses: [...addresses, identities.register]}), /thirteen/);
  assert.throws(withTable({...table, addresses: addresses.slice(1)}), /thirteen/);
  assert.throws(withTable({...table, addresses: addresses.with(0, addresses[1])}), /thirteen/);
  assert.throws(withTable(identities.dex), /lookupTable/);
  assert.throws(withTable({...table, authority: identities.dex}), /lookupTable/);
});

test('a bundle has three different components, and no two of the thirteen shared accounts are the same', () => {
  const edited = change => {
    const {platform, release, executables, collateral, feed} = structuredClone(manifest);
    const changed = {platform, release, executables, collateral};
    change(changed);
    const sealed = {...manifest, ...changed, digest: manifestDigest(changed)};
    return () => parseManifest({...sealed, lookupTable: {address: identities.dex, addresses: [...new Set([...sharedAccounts(changed), identities.wrapper])].slice(0, 13)}});
  };
  assert.throws(edited(m => { m.release.components[1] = m.release.components[0]; }), /release\.components/);
  for (const change of [c => c.pop(), c => c.push(identities.wrapper)]) assert.throws(edited(m => { change(m.release.components); }), /release\.components/);
  assert.throws(edited(m => { m.executables.components.pop(); }), /executables\.components/);
  assert.throws(edited(m => { m.release.vault = m.release.preState; }), /thirteen different/);
  assert.throws(edited(m => { m.release.verifier = m.platform.register; }), /thirteen different/);
});

test('the source quote mint and the freeze setting of the collateral are pinned', () => {
  const edited = change => { const copy = structuredClone(manifest); change(copy); return () => parseManifest(copy); };
  assert.throws(edited(m => { delete m.platform.sourceQuoteMint; }), /platform\.sourceQuoteMint/);
  assert.throws(edited(m => { delete m.collateral; }), /collateral is missing/);
  for (const value of [2, true, '1', undefined]) assert.throws(edited(m => { m.collateral.dexAllowFreeze = value; }), /collateral\.dexAllowFreeze/);
});

test('differences between a record and the manifest are named', () => {
  assert.deepEqual(releaseDifferences({...record, wrapper: record.vault, sequence: 2n}, manifest), ['sequence', 'wrapper']);
});

test('the predecessor compiled into the FEED is named, or null, and is never the FEED itself', () => {
  const edited = predecessorFeed => () => parseManifest({...manifest, feed: {predecessorFeed}});
  assert.equal(edited(manifest.platform.register)().feed.predecessorFeed, manifest.platform.register);
  assert.throws(edited(undefined), /feed\.predecessorFeed/);
  assert.throws(edited('11111111111111111111111111111111'), /feed\.predecessorFeed/);
  assert.throws(edited(manifest.release.feedProgram), /its own predecessor/);
  const {feed, ...without} = manifest;
  assert.throws(() => parseManifest(without), /feed/);
});
