// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {decodeBase58, encodeBase58} from '../../client/lib/solana.mjs';
import {LOADER, TOKEN_PROGRAM, dexVaultOf} from '../../client/lib/perpup.mjs';
import {G1_ELF_NAMES, G1_IDENTITY_KEYS, parseCliArgs, verifyG1} from './verify-g1-devnet.mjs';

const manifest = JSON.parse(readFileSync(new URL('../../protocol/devnet/releases/2026-12-19-g0001-devnet.json', import.meta.url), 'utf8'));

function buildSyntheticFixture({authority = null} = {}) {
  const fakeManifest = structuredClone(manifest);
  const fakeElfBytes = {};
  const accounts = new Map();
  const elfs = {};

  Object.entries(G1_IDENTITY_KEYS).forEach(([role, key], i) => {
    const programId = fakeManifest.identities[key];
    const pdKey = Buffer.alloc(32, 0x20 + i);
    const pdAddress = encodeBase58(pdKey);
    const elf = Buffer.from(`synthetic-g1-${role}-elf`);
    elfs[role] = elf;
    fakeManifest.sha256[role] = createHash('sha256').update(elf).digest('hex');
    fakeElfBytes[role] = elf.length;

    const program = Buffer.alloc(36);
    program.writeUInt32LE(2, 0);
    pdKey.copy(program, 4);
    accounts.set(programId, {owner: LOADER, executable: true, data: program});

    const pd = Buffer.alloc(45 + elf.length + 16);
    pd.writeUInt32LE(3, 0);
    if (authority) {
      pd[12] = 1;
      decodeBase58(authority, 32).copy(pd, 13);
    }
    elf.copy(pd, 45);
    accounts.set(pdAddress, {owner: LOADER, executable: false, data: pd});
  });

  const vaultId = dexVaultOf({core: fakeManifest.identities.CORE_PROGRAM, dex: fakeManifest.identities.DEX});
  const vaultKey = decodeBase58(vaultId, 32);

  const dex = Buffer.alloc(136);
  dex.write('PDEX', 0, 'latin1');
  dex[6] = 6;
  decodeBase58(fakeManifest.quoteMint, 32).copy(dex, 8);
  vaultKey.copy(dex, 40);
  accounts.set(fakeManifest.identities.DEX, {owner: fakeManifest.identities.CORE_PROGRAM, executable: false, data: dex});

  const vault = Buffer.alloc(165);
  decodeBase58(fakeManifest.quoteMint, 32).copy(vault, 0);
  vaultKey.copy(vault, 32);
  vault[108] = 1;
  accounts.set(vaultId, {owner: TOKEN_PROGRAM, executable: false, data: vault});

  const conn = {
    getGenesisHash: async () => fakeManifest.genesisHash,
    getMultipleAccounts: async keys => ({value: keys.map(k => accounts.get(k) ?? null)}),
  };
  return {conn, fakeManifest, fakeElfBytes, accounts, elfs, vaultId};
}

test('G1 verifier passes matching immutable programs, DEX and vault', async () => {
  const {conn, fakeManifest, fakeElfBytes} = buildSyntheticFixture();
  const rows = await verifyG1(conn, {manifest: fakeManifest, elfBytes: fakeElfBytes});
  assert.equal(rows.length, 23);
  assert.ok(rows.every(r => r.ok), JSON.stringify(rows.filter(r => !r.ok)));
});

test('G1 verifier catches flipped bytes, padding, authority, bad owners, truncated buffers and bad genesis', async () => {
  const {conn, fakeManifest, fakeElfBytes, accounts, vaultId} = buildSyntheticFixture();
  const launchProgram = accounts.get(fakeManifest.identities.LAUNCH_PROGRAM);
  const launchPdAddress = encodeBase58(launchProgram.data.subarray(4, 36));
  const launchPd = accounts.get(launchPdAddress);

  // Flipped ELF byte and non-zero trailing padding byte
  launchPd.data[45] ^= 1;
  launchPd.data[launchPd.data.length - 1] = 1;
  const flipped = await verifyG1(conn, {manifest: fakeManifest, elfBytes: fakeElfBytes});
  assert.equal(flipped.find(r => r.name === 'launch: on-chain bytes hash to the manifest SHA-256').ok, false);
  assert.equal(flipped.find(r => r.name === 'launch: bytes after the ELF are zero').ok, false);

  // Non-null upgrade authority
  const authFixture = buildSyntheticFixture({authority: fakeManifest.identities.TREASURY_OWNER});
  const upgraded = await verifyG1(authFixture.conn, {manifest: authFixture.fakeManifest, elfBytes: authFixture.fakeElfBytes});
  assert.ok(upgraded.filter(r => r.name.endsWith('upgrade authority none')).every(r => !r.ok));

  // Non-loader program data owner and corrupt option tag fail without throwing
  const badOwner = buildSyntheticFixture();
  const coreProg = badOwner.accounts.get(badOwner.fakeManifest.identities.CORE_PROGRAM);
  const corePdAddr = encodeBase58(coreProg.data.subarray(4, 36));
  badOwner.accounts.get(corePdAddr).owner = TOKEN_PROGRAM;
  const adapterProg = badOwner.accounts.get(badOwner.fakeManifest.identities.ADAPTER_PROGRAM);
  const adapterPdAddr = encodeBase58(adapterProg.data.subarray(4, 36));
  badOwner.accounts.get(adapterPdAddr).data[12] = 2;
  const matcherProg = badOwner.accounts.get(badOwner.fakeManifest.identities.MATCHER_PROGRAM);
  matcherProg.data = Buffer.alloc(10);
  const malformed = await verifyG1(badOwner.conn, {manifest: badOwner.fakeManifest, elfBytes: badOwner.fakeElfBytes});
  assert.equal(malformed.find(r => r.name === 'core: upgrade authority none').ok, false);
  assert.equal(malformed.find(r => r.name === 'adapter: upgrade authority none').ok, false);
  assert.equal(malformed.find(r => r.name === 'matcher: program account owned by the upgradeable loader and executable').ok, false);

  // Wrong genesis, truncated ELF, invalid DEX magic and frozen vault
  const badDex = buildSyntheticFixture();
  badDex.accounts.get(badDex.fakeManifest.identities.DEX).data[0] = 0;
  badDex.accounts.get(badDex.vaultId).data[108] = 2;
  badDex.fakeElfBytes.feed = 99999;
  const badGenesisConn = {...badDex.conn, getGenesisHash: async () => 'wrong'};
  const badRows = await verifyG1(badGenesisConn, {manifest: badDex.fakeManifest, elfBytes: badDex.fakeElfBytes});
  assert.equal(badRows.find(r => r.name === 'cluster genesis is Devnet').ok, false);
  assert.equal(badRows.find(r => r.name === 'feed: on-chain bytes hash to the manifest SHA-256').ok, false);
  assert.equal(badRows.find(r => r.name.startsWith('DEX account')).ok, false);
  assert.equal(badRows.find(r => r.name.startsWith('DEX vault')).ok, false);
  assert.equal(vaultId.length > 0, true);
});

test('G1 verifier compares local ELF directory bytes and handles missing or directory entries', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'perpup-g1-verify-'));
  try {
    const {conn, fakeManifest, fakeElfBytes, elfs} = buildSyntheticFixture();
    for (const [role, name] of Object.entries(G1_ELF_NAMES)) {
      writeFileSync(join(dir, name), elfs[role]);
    }
    const matching = await verifyG1(conn, {manifest: fakeManifest, elfBytes: fakeElfBytes, elfDir: dir});
    assert.ok(matching.every(r => r.ok), JSON.stringify(matching.filter(r => !r.ok)));

    writeFileSync(join(dir, G1_ELF_NAMES.feed), Buffer.from('wrong-feed-bytes'));
    rmSync(join(dir, G1_ELF_NAMES.adapter));
    mkdirSync(join(dir, G1_ELF_NAMES.adapter));
    const mismatched = await verifyG1(conn, {manifest: fakeManifest, elfBytes: fakeElfBytes, elfDir: dir});
    assert.equal(mismatched.find(r => r.name === 'feed: equals your local build perpup_feed.so').ok, false);
    assert.equal(mismatched.find(r => r.name === 'adapter: equals your local build adapter.so').ok, false);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
});

test('parseCliArgs accepts valid flags and rejects missing values or unknown flags', () => {
  assert.deepEqual(parseCliArgs([]), {url: 'https://api.devnet.solana.com', elfDir: null});
  assert.deepEqual(parseCliArgs(['--url', 'https://rpc.example', '--elf-dir', '/tmp/elf']), {url: 'https://rpc.example', elfDir: '/tmp/elf'});
  assert.throws(() => parseCliArgs(['--elf-dir']), /Missing value/);
  assert.throws(() => parseCliArgs(['--elf-dir', '']), /Missing value/);
  assert.throws(() => parseCliArgs(['--url', '--elf-dir', '/tmp/elf']), /Missing value/);
  assert.throws(() => parseCliArgs(['--elfdir', '/tmp/elf']), /Unknown argument/);
  assert.throws(() => parseCliArgs(['--elf-dir=/tmp/elf']), /Unknown argument/);
});
