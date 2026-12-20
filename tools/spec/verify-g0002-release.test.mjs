// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import { createHash, createPrivateKey, createPublicKey } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import test from 'node:test';
import { encodeBase58 } from '../../client/lib/solana.mjs';
import {
  BPF_LOADER_UPGRADEABLE,
  CORE_MAGIC_DEX,
  G2_DRAFT_FIXTURE_KEYS,
  G2_UPSTREAM_PINS,
  bytesMatchElf,
  containsRawKeyWords,
  readG2KeyCalls,
  verifyG2ElfIdentities,
  verifyG2ReleaseInput,
  verifyG2ReleaseManifest,
} from './verify-g0002-release.mjs';

const TERMS = JSON.parse(
  readFileSync(new URL('../../protocol/generations/g0002/spec/terms.json', import.meta.url), 'utf8'),
);

const syntheticKey = (label) => {
  const seed = createHash('sha256').update(`test-g2-release:${label}`).digest();
  const pkcs8 = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]);
  return encodeBase58(
    createPublicKey(createPrivateKey({ key: pkcs8, format: 'der', type: 'pkcs8' }))
      .export({ format: 'der', type: 'spki' })
      .subarray(-32),
  );
};

function makeValidInput() {
  return {
    profile: 'release',
    feedProfile: 'release',
    cluster: 'devnet',
    genesisHash: TERMS.releaseProfile.genesis,
    quoteMint: '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU',
    publisher: syntheticKey('publisher'),
    upstream: {
      percolatorLean: G2_UPSTREAM_PINS.percolatorLean,
      leanSvm: G2_UPSTREAM_PINS.leanSvm,
    },
    identities: {
      CORE_PROGRAM: syntheticKey('core'),
      ADAPTER_PROGRAM: syntheticKey('adapter'),
      MATCHER_PROGRAM: syntheticKey('matcher'),
      FEED_PROGRAM: syntheticKey('feed'),
      LAUNCH_PROGRAM: syntheticKey('launch'),
      DEX: syntheticKey('dex'),
      TREASURY_OWNER: syntheticKey('treasury'),
    },
  };
}

test('verifyG2ReleaseInput accepts valid input and rejects fixtures, duplicates, fixed collisions, and bad pins', () => {
  const ok = makeValidInput();
  assert.deepEqual(verifyG2ReleaseInput(TERMS, ok), []);

  const [fixtureKey] = [...G2_DRAFT_FIXTURE_KEYS];
  const withFixture = makeValidInput();
  withFixture.identities.LAUNCH_PROGRAM = fixtureKey;
  assert.ok(verifyG2ReleaseInput(TERMS, withFixture).some((e) => e.includes('draft fixture')));

  const withDup = makeValidInput();
  withDup.identities.DEX = withDup.identities.CORE_PROGRAM;
  assert.ok(verifyG2ReleaseInput(TERMS, withDup).some((e) => /duplicate|distinct/i.test(e)));

  const withFixed = makeValidInput();
  withFixed.identities.CORE_PROGRAM = '1nc1nerator11111111111111111111111111111111';
  assert.ok(verifyG2ReleaseInput(TERMS, withFixed).some((e) => e.includes('fixed protocol identity')));

  const badPin = makeValidInput();
  badPin.upstream.leanSvm = '0'.repeat(40);
  assert.ok(verifyG2ReleaseInput(TERMS, badPin).some((e) => e.includes('leanSvm')));
});

test('bytesMatchElf allows trailing zero padding and rejects non-zero trailing bytes', () => {
  const elf = Buffer.from([1, 2, 3, 4, 5]);
  const padded = Buffer.concat([elf, Buffer.alloc(12, 0)]);
  const dirty = Buffer.concat([elf, Buffer.from([0, 0, 1, 0])]);
  assert.equal(bytesMatchElf(elf, elf), true);
  assert.equal(bytesMatchElf(padded, elf), true);
  assert.equal(bytesMatchElf(dirty, elf), false);
  assert.equal(bytesMatchElf(elf.subarray(0, 4), elf), false);
});

test('readG2KeyCalls decodes MOV32 INCINERATOR and stack-materialized LAUNCH_PROGRAM in draft ELFs', () => {
  const feedDraftPath = resolve('protocol/.build/g0002-feed-draft/perpup_feed.so');
  const launchDraftPath = resolve('protocol/.build/g0002-launch-draft/perpup_launch.so');
  if (!existsSync(feedDraftPath) || !existsSync(launchDraftPath)) return;

  const feedElf = readFileSync(feedDraftPath);
  const launchElf = readFileSync(launchDraftPath);
  const launchKeys = readG2KeyCalls(launchElf);
  assert.ok(
    launchKeys.includes('1nc1nerator11111111111111111111111111111111'),
    'must decode MOV32 (0xb4) INCINERATOR key in Launch v2 ELF',
  );
  assert.ok(containsRawKeyWords(launchElf, '1nc1nerator11111111111111111111111111111111'));
  assert.equal(containsRawKeyWords(launchElf, syntheticKey('absent')), false);

  const input = makeValidInput();
  const feedErrors = verifyG2ElfIdentities(TERMS, input, 'feed', feedElf);
  assert.ok(feedErrors.some((e) => e.includes('draft fixture')), `expected draft fixture rejection in feed: ${feedErrors}`);
  assert.ok(feedErrors.some((e) => e.includes('LAUNCH_PROGRAM')), `expected LAUNCH_PROGRAM check in feed: ${feedErrors}`);

  const launchErrors = verifyG2ElfIdentities(TERMS, input, 'launch', launchElf);
  assert.ok(launchErrors.some((e) => e.includes('draft fixture')), `expected draft fixture rejection in launch: ${launchErrors}`);
});

test('verifyG2ReleaseManifest requires localElfBase64 and catches authority, owner, hash, and dex mismatches', () => {
  const build = makeValidInput();
  const fakeElf = Buffer.alloc(128, 0);
  fakeElf.writeUInt32LE(0x464c457f, 0);
  fakeElf.writeUInt16LE(247, 18);
  const fakeHash = createHash('sha256').update(fakeElf).digest('hex');
  build.sha256 = { core: fakeHash, adapter: fakeHash, matcher: fakeHash, feed: fakeHash, launch: fakeHash };

  const manifest = {
    generation: 'g0002',
    profile: 'release',
    feedProfile: 'release',
    upgradeAuthority: null,
    cluster: 'devnet',
    genesisHash: build.genesisHash,
    quoteMint: build.quoteMint,
    dex: build.identities.DEX,
    treasuryOwner: build.identities.TREASURY_OWNER,
    feedPublisher: build.publisher,
    upstream: build.upstream,
    programs: {
      core: build.identities.CORE_PROGRAM,
      adapter: build.identities.ADAPTER_PROGRAM,
      matcher: build.identities.MATCHER_PROGRAM,
      feed: build.identities.FEED_PROGRAM,
      launch: build.identities.LAUNCH_PROGRAM,
    },
    programData: Object.fromEntries(['core', 'adapter', 'matcher', 'feed', 'launch'].map((r) => [r, syntheticKey(`pd-${r}`)])),
    signatures: Object.fromEntries(['core', 'adapter', 'matcher', 'feed', 'launch'].map((r) => [r, { deploy: 'sig1', removeAuthority: 'sig2' }])),
    sha256: build.sha256,
    verification: { commitment: 'finalized', rpc: 'https://rb.example', deployRpc: 'https://dep.example', minimumSlot: 100, contextSlot: { core: 101 } },
  };
  const b64 = fakeElf.toString('base64');
  const observed = {
    genesisHash: build.genesisHash,
    dexQuoteMint: build.quoteMint,
    dexMagic: CORE_MAGIC_DEX,
    executables: Object.fromEntries(
      ['core', 'adapter', 'matcher', 'feed', 'launch'].map((role) => [
        role,
        { programId: manifest.programs[role], owner: BPF_LOADER_UPGRADEABLE, executable: true, upgradeAuthority: null, elfBase64: b64, localElfBase64: b64 },
      ]),
    ),
  };
  const errs = verifyG2ReleaseManifest(TERMS, build, manifest, observed);
  assert.ok(errs.some((e) => e.includes('core: upstream executable hash')));

  delete observed.executables.core.localElfBase64;
  assert.ok(verifyG2ReleaseManifest(TERMS, build, manifest, observed).some((e) => e.includes('missing elfBase64 or localElfBase64')));
  observed.executables.core.localElfBase64 = b64;
  observed.executables.core.upgradeAuthority = syntheticKey('attacker');
  assert.ok(verifyG2ReleaseManifest(TERMS, build, manifest, observed).some((e) => e.includes('upgradeAuthority must be null')));
  observed.executables.core.owner = syntheticKey('fake-loader');
  assert.ok(verifyG2ReleaseManifest(TERMS, build, manifest, observed).some((e) => e.includes('BPFLoaderUpgradeable')));
  observed.dexMagic = 0x12345678;
  assert.ok(verifyG2ReleaseManifest(TERMS, build, manifest, observed).some((e) => e.includes('PDEX')));
});
