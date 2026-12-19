// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {draftFrom} from './curve-first-1/draft-manifest.fixture.mjs';
import {validate} from './validate.mjs';

const PINS = {next: {percolatorLean: 'b'.repeat(40), leanSvm: 'c'.repeat(40)}};
const pub = n => `${'1'.repeat(31)}${String.fromCharCode(65 + n)}`;
const ROLES = ['core', 'vault', 'matcher', 'launch', 'feed', 'feeSplitter'];
const TREASURY_PLACEHOLDER = 'DevnetTreasuryP1aceho1der1111111111111111111';
const VAULT_PLACEHOLDER = 'DevnetVau1tProgramP1aceho1der111111111111111';
const PUBLISHER_PLACEHOLDER = 'DevnetFeedPub1isherP1aceho1der11111111111111';
const feedTerms = () => ({publishers: [pub(10)], genesisHash: pub(11), quoteMint: pub(12), quoteDecimals: 6,
  venues: [{id: 1, dexProgram: pub(13)}, {id: 2, dexProgram: pub(16)}]});
const real = () => ({
  schemaVersion: 1, id: 'curve-first-1', label: 'Curve first, generation 1', status: 'built',
  sourceCommit: 'a'.repeat(40),
  upstream: {pinsFile: 'protocol/upstream-pins.json', pinsLine: 'next', percolatorLean: 'b'.repeat(40), leanSvm: 'c'.repeat(40)},
  toolchain: {lean: 'v4.36.0', rust: 'nightly-2026-11-19', agave: '4.3.2'},
  programs: Object.fromEntries(ROLES.map((role, i) => [role, {id: pub(i), elfSha256: 'd'.repeat(64)}])),
  terms: {fundingTargetUsdc: 500, maxStalenessSlots: 2667, reopenDelaySlots: 2667, fees: {curveFeeBps: 95,
    tradeFeeSplit: {lpBps: 8000, treasuryBps: 2000, treasuryOwner: pub(9), vaultProgram: pub(1)}}, feed: feedTerms()},
  deployment: {cluster: 'devnet'},
});
const draft = () => {
  const m = real();
  m.status = 'draft';
  m.sourceCommit = 'PLACEHOLDER: set at source freeze';
  for (const role of ROLES) m.programs[role].id = 'PLACEHOLDER: assigned at deployment';
  m.programs.launch.elfSha256 = 'PLACEHOLDER: not built yet';
  Object.assign(m.terms.fees.tradeFeeSplit, {
    treasuryOwner: TREASURY_PLACEHOLDER, treasuryOwnerStatus: 'PLACEHOLDER: Devnet placeholder',
    vaultProgram: VAULT_PLACEHOLDER, vaultProgramStatus: 'PLACEHOLDER: Devnet placeholder',
  });
  Object.assign(m.terms.feed, {publishers: [PUBLISHER_PLACEHOLDER], publishersStatus: 'PLACEHOLDER: Devnet placeholder'});
  return m;
};
const receipt = () => ({
  generation: 'curve-first-1', identityProfile: 'release', percolatorLean: 'b'.repeat(40), leanSvm: 'c'.repeat(40),
  upstreamProofs: {status: 'replayed'}, proofCoverage: {complete: true},
  programs: {feed: {sha256: 'd'.repeat(64)}},
});
const check = (m, mode, r = receipt()) => validate(m, {mode, pins: PINS, receipt: r});
const has = (errors, fragment) => assert.ok(errors.some(e => e.startsWith(fragment)), `expected ${fragment} in ${JSON.stringify(errors)}`);

test('draft mode accepts placeholders for source commit, program IDs and ELF hashes', () => {
  assert.deepEqual(check(draft(), 'draft'), []);
});

test('release mode rejects the same draft', () => {
  const errors = check(draft(), 'release');
  has(errors, '$.sourceCommit');
  has(errors, '$.programs.core.id');
  has(errors, '$.programs.launch.elfSha256');
  has(errors, '$.status');
});

test('release mode accepts a complete built manifest', () => {
  assert.deepEqual(check(real(), 'release'), []);
});

for (const [name, mutate, fragment] of [
  ['a placeholder outside the allowed paths', m => { m.toolchain.rust = 'PLACEHOLDER: later'; }, '$.toolchain.rust'],
  ['a placeholder target', m => { m.terms.fundingTargetUsdc = 'PLACEHOLDER: later'; }, '$.terms.fundingTargetUsdc'],
  ['a missing role even in a draft', m => { delete m.programs.feed; }, '$.programs.feed'],
  ['an invalid non-placeholder value', m => { m.programs.core.elfSha256 = 'xyz'; }, '$.programs.core.elfSha256'],
  ['an upstream commit that differs from the pins line', m => { m.upstream.percolatorLean = 'e'.repeat(40); }, '$.upstream.percolatorLean'],
  ['a different pins file', m => { m.upstream.pinsFile = 'protocol/upstream/target.json'; }, '$.upstream.pinsFile'],
  ['a missing pins line', m => { delete m.upstream.pinsLine; }, '$.upstream.pinsLine'],
  ['a status other than draft', m => { m.status = 'built'; }, '$.status'],
  ['an empty placeholder', m => { m.programs.core.id = 'PLACEHOLDER:'; }, '$.programs.core.id'],
]) {
  test(`draft mode rejects ${name}`, () => has(check((() => { const m = draft(); mutate(m); return m; })(), 'draft'), fragment));
}

test('release mode rejects the placeholder status annotations', () => {
  const r = real();
  Object.assign(r.terms.fees.tradeFeeSplit, {treasuryOwnerStatus: 'PLACEHOLDER: x', vaultProgramStatus: 'PLACEHOLDER: x'});
  const errors = check(r, 'release');
  has(errors, '$.terms.fees.tradeFeeSplit.treasuryOwnerStatus');
  has(errors, '$.terms.fees.tradeFeeSplit.vaultProgramStatus');
});

// Each case is an otherwise complete release manifest; none carries a PLACEHOLDER annotation.
const split = m => m.terms.fees.tradeFeeSplit;
for (const [name, mutate, fragment] of [
  ['the placeholder treasury owner without its annotation', m => { split(m).treasuryOwner = TREASURY_PLACEHOLDER; }, '$.terms.fees.tradeFeeSplit.treasuryOwner'],
  ['the placeholder Vault program without its annotation', m => { split(m).vaultProgram = VAULT_PLACEHOLDER; m.programs.vault.id = VAULT_PLACEHOLDER; }, '$.terms.fees.tradeFeeSplit.vaultProgram'],
  ['the zero key as treasury owner', m => { split(m).treasuryOwner = '11111111111111111111111111111111'; }, '$.terms.fees.tradeFeeSplit.treasuryOwner'],
  ['a missing treasury owner', m => { delete split(m).treasuryOwner; }, '$.terms.fees.tradeFeeSplit.treasuryOwner'],
  ['a Vault program other than the Vault role', m => { split(m).vaultProgram = pub(7); }, '$.terms.fees.tradeFeeSplit.vaultProgram'],
  ['a missing fee splitter role', m => { delete m.programs.feeSplitter; }, '$.programs.feeSplitter'],
  ['a fee splitter without ELF hash', m => { delete m.programs.feeSplitter.elfSha256; }, '$.programs.feeSplitter.elfSha256'],
  ['missing split terms', m => { delete m.terms.fees.tradeFeeSplit; }, '$.terms.fees.tradeFeeSplit'],
  ['a 90/10 split', m => { Object.assign(split(m), {lpBps: 9000, treasuryBps: 1000}); }, '$.terms.fees.tradeFeeSplit.lpBps'],
  ['a missing treasury share', m => { delete split(m).treasuryBps; }, '$.terms.fees.tradeFeeSplit.treasuryBps'],
]) {
  test(`release mode rejects ${name}`, () => has(check((() => { const m = real(); mutate(m); return m; })(), 'release'), fragment));
}

for (const [name, mutate, fragment] of [
  ['a missing fee splitter role', m => { delete m.programs.feeSplitter; }, '$.programs.feeSplitter'],
  ['missing split terms', m => { delete m.terms.fees.tradeFeeSplit; }, '$.terms.fees.tradeFeeSplit'],
  ['an 80/20 split stated as 75/25', m => { Object.assign(split(m), {lpBps: 7500, treasuryBps: 2500}); }, '$.terms.fees.tradeFeeSplit.treasuryBps'],
  ['a real Vault ID that differs from the compiled Vault program', m => { m.programs.vault.id = pub(3); }, '$.terms.fees.tradeFeeSplit.vaultProgram'],
]) {
  test(`draft mode rejects ${name}`, () => has(check((() => { const m = draft(); mutate(m); return m; })(), 'draft'), fragment));
}

const feed = m => m.terms.feed;
for (const [name, mutate, fragment] of [
  ['the placeholder publisher without its annotation', m => { feed(m).publishers = [PUBLISHER_PLACEHOLDER]; }, '$.terms.feed.publishers[0]'],
  ['the publisher status annotation', m => { feed(m).publishersStatus = 'PLACEHOLDER: x'; }, '$.terms.feed.publishersStatus'],
  ['two publishers', m => { feed(m).publishers = [pub(10), pub(15)]; }, '$.terms.feed.publishers'],
  ['the draft fixture publisher', m => { feed(m).publishers = ['61QZZ1YDRCEgXcJKdve5EqWuhxTDDvuPr2gQaiFvC5zn']; }, '$.terms.feed.publishers[0]'],
  ['missing FEED terms', m => { delete m.terms.feed; }, '$.terms.feed'],
  ['a missing FEED role', m => { delete m.programs.feed; }, '$.programs.feed'],
  ['a FEED without ELF hash', m => { delete m.programs.feed.elfSha256; }, '$.programs.feed.elfSha256'],
  ['a single venue', m => { feed(m).venues = [feed(m).venues[0]]; }, '$.terms.feed.venues'],
  ['two venues on one DEX program', m => { feed(m).venues[1].dexProgram = feed(m).venues[0].dexProgram; }, '$.terms.feed.venues'],
  ['a venue id of 0', m => { feed(m).venues[0].id = 0; }, '$.terms.feed.venues[0].id'],
  ['a missing genesis hash', m => { delete feed(m).genesisHash; }, '$.terms.feed.genesisHash'],
]) {
  test(`release mode rejects ${name}`, () => has(check((() => { const m = real(); mutate(m); return m; })(), 'release'), fragment));
}

test('draft mode accepts the placeholder publisher but not two venues on one DEX', () => {
  assert.deepEqual(check(draft(), 'draft'), []);
  const m = draft();
  feed(m).venues[1].dexProgram = feed(m).venues[0].dexProgram;
  has(check(m, 'draft'), '$.terms.feed.venues');
});

for (const [name, r, fragment] of [
  ['a draft build that skipped the upstream proofs', {...receipt(), upstreamProofs: {status: 'skipped'}}, 'receipt.upstreamProofs.status'],
  ['incomplete proof coverage', {...receipt(), proofCoverage: {complete: false}}, 'receipt.proofCoverage.complete'],
  ['a receipt built at other pins', {...receipt(), percolatorLean: 'e'.repeat(40)}, 'receipt.percolatorLean'],
  ['a receipt of another generation', {...receipt(), generation: 'other'}, 'receipt.generation'],
  ['a draft-profile build', {...receipt(), identityProfile: 'draft'}, 'receipt.identityProfile'],
  ['a receipt whose FEED ELF differs from the manifest', {...receipt(), programs: {feed: {sha256: 'e'.repeat(64)}}}, 'receipt.programs.feed.sha256'],
  ['a receipt without FEED', {...receipt(), programs: {}}, 'receipt.programs.feed.sha256'],
]) {
  test(`release mode rejects ${name}`, () => has(check(real(), 'release', r), fragment));
}

test('release mode rejects a complete manifest without a build receipt', () => {
  has(validate(real(), {mode: 'release', pins: PINS}), 'receipt:');
});

test('release mode before the build checks the manifest only', () => {
  assert.deepEqual(validate(real(), {mode: 'release', pins: PINS, beforeBuild: true}), []);
  has(validate(draft(), {mode: 'release', pins: PINS, beforeBuild: true}), '$.status');
});

test('release mode before the build tolerates placeholder ELF hashes only; after the build it does not', () => {
  const m = real();
  m.programs.launch.elfSha256 = 'PLACEHOLDER: set from the release receipt';
  assert.deepEqual(validate(m, {mode: 'release', pins: PINS, beforeBuild: true}), []);
  has(validate(m, {mode: 'release', pins: PINS, receipt: receipt()}), '$.programs.launch.elfSha256');
  m.programs.launch.id = 'PLACEHOLDER: not assigned';
  has(validate(m, {mode: 'release', pins: PINS, beforeBuild: true}), '$.programs.launch.id');
  const bad = real();
  bad.programs.core.elfSha256 = 'xyz';
  has(validate(bad, {mode: 'release', pins: PINS, beforeBuild: true}), '$.programs.core.elfSha256');
});

test('draft mode needs no build receipt', () => {
  assert.deepEqual(validate(draft(), {mode: 'draft', pins: PINS}), []);
});

test('another generation id carries no fee splitter requirement', () => {
  const m = real();
  m.id = 'other-generation';
  delete m.programs.feeSplitter;
  delete m.terms.fees.tradeFeeSplit;
  delete m.terms.feed;
  assert.deepEqual(check(m, 'release'), []);
});

test('an unknown mode is refused', () => {
  assert.deepEqual(check(draft(), 'lenient'), ['mode: must be draft or release, got lenient']);
});

test('the curve-first-1 draft passes draft mode and fails release mode against the real pins file', () => {
  const live = JSON.parse(readFileSync(new URL('./curve-first-1/generation.json', import.meta.url), 'utf8'));
  const manifest = draftFrom(live);
  assert.deepEqual(validate(manifest, {mode: 'draft'}), []);
  assert.ok(validate(manifest, {mode: 'release'}).length > 0);
});

test('the live curve-first-1 manifest is in draft mode exactly when its status is draft', () => {
  const live = JSON.parse(readFileSync(new URL('./curve-first-1/generation.json', import.meta.url), 'utf8'));
  const errors = validate(live, {mode: 'draft'});
  if (live.status === 'draft') assert.deepEqual(errors, []);
  else assert.ok(errors.includes('$.status: draft mode accepts only status "draft"'), errors.join());
});
