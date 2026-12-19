// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {decodeBase58} from '../../client/lib/solana.mjs';
import {compare} from './compare-build.mjs';
import {verify} from './verify-devnet.mjs';

const manifest = JSON.parse(readFileSync(new URL('../../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json', import.meta.url), 'utf8'));
const generation = JSON.parse(readFileSync(new URL('../../protocol/generations/curve-first-1/generation.json', import.meta.url), 'utf8'));

test('a receipt with the release hashes, configuration and pins passes; any other hash fails', () => {
  const receipt = {identityProfile: 'release', configSha256: manifest.verification.configSha256, percolatorLean: manifest.upstream.line.percolatorLean,
    leanSvm: manifest.upstream.line.leanSvm, upstreamProofs: {status: 'replayed'}, proofCoverage: {complete: true},
    programs: Object.fromEntries(Object.entries({core: 'core', vault: 'vault', matcher: 'matcher', oracleAdapter: 'adapter', feeSplitter: 'feeSplitter', launch: 'launch', feed: 'feed'})
      .map(([r, k]) => [r, {sha256: manifest.sha256[k]}]))};
  assert.ok(compare(receipt, manifest).every(r => r.ok));
  receipt.programs.launch.sha256 = '0'.repeat(64);
  assert.deepEqual(compare(receipt, manifest).filter(r => !r.ok).map(r => r.name), ['launch SHA-256 equals the deployed executable']);
});

test('the frozen generation.json names the same seven executables as the manifest', () => {
  const map = {core: 'core', vault: 'vault', matcher: 'matcher', oracleAdapter: 'adapter', feeSplitter: 'feeSplitter', launch: 'launch', feed: 'feed'};
  for (const [g, m] of Object.entries(map)) {
    assert.equal(generation.programs[g].elfSha256, manifest.sha256[m], g);
    assert.equal(generation.programs[g].id, manifest.programs[m], g);
  }
});

/** A fake RPC serving accounts whose program data hold an ELF with the manifest's hash: the verifier's logic, offline. */
test('the Devnet verifier accepts matching accounts and reports a byte mismatch', async () => {
  const elfFor = role => Buffer.from(`elf-${role}`);
  const fakeManifest = structuredClone(manifest);
  for (const role of Object.keys(manifest.programs)) {
    fakeManifest.sha256[role] = createHash('sha256').update(elfFor(role)).digest('hex');
    fakeManifest.verification.elfBytes[role] = elfFor(role).length;
  }
  const accounts = new Map();
  for (const role of Object.keys(manifest.programs)) {
    const program = Buffer.alloc(36); program.writeUInt32LE(2, 0); decodeBase58(manifest.programData[role], 32).copy(program, 4);
    accounts.set(manifest.programs[role], {owner: 'BPFLoaderUpgradeab1e11111111111111111111111', executable: true, data: program});
    const pd = Buffer.alloc(45 + elfFor(role).length + 16); pd.writeUInt32LE(3, 0); elfFor(role).copy(pd, 45);
    accounts.set(manifest.programData[role], {owner: 'BPFLoaderUpgradeab1e11111111111111111111111', executable: false, data: pd});
  }
  const conn = {
    getGenesisHash: async () => manifest.genesisHash,
    getMultipleAccounts: async keys => ({value: keys.map(k => accounts.get(k) ?? null)}),
  };
  const rows = await verify(conn, {manifest: fakeManifest});
  const programRows = rows.filter(r => /^[A-Za-z]+: /.test(r.name));
  assert.ok(programRows.length >= 35 && programRows.every(r => r.ok), JSON.stringify(programRows.filter(r => !r.ok)));
  assert.ok(rows.filter(r => /^(DEX|treasury|lookup)/.test(r.name)).every(r => !r.ok), 'missing accounts fail');
  assert.ok(rows.filter(r => r.name.startsWith('bring-up record')).every(r => r.ok), 'the published bring-up record is consistent');
  accounts.get(manifest.programData.launch).data[45] ^= 1;
  const broken = await verify(conn, {manifest: fakeManifest});
  assert.equal(broken.find(r => r.name === 'launch: on-chain bytes hash to the manifest SHA-256').ok, false);
});
