// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Release identity resolution: one source, placeholders and cross-mismatches are fatal.
// Run: node --test protocol/generations/curve-first-1/sources/launch/gen-terms.test.mjs
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync, readdirSync, statSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {test} from 'node:test';
import {draftFrom} from '../../draft-manifest.fixture.mjs';
import {KNOWN_PLACEHOLDER_KEYS, PROGRAM_ROLES, base58Decode, base58Encode, draftIdentities, rejectedAddressReason,
  resolveIdentities} from './gen-terms.mjs';

const manifest = JSON.parse(readFileSync(new URL('../../generation.json', import.meta.url), 'utf8'));
const identities = JSON.parse(readFileSync(new URL('./identities.json', import.meta.url), 'utf8'));
const key = label => base58Encode(createHash('sha256').update(`gen-terms test ${label}`).digest());

function releaseReady() {
  const m = structuredClone(manifest);
  for (const name of Object.values(PROGRAM_ROLES)) m.programs[name].id = key(name);
  const split = m.terms.fees.tradeFeeSplit;
  split.treasuryOwner = key('treasury');
  split.vaultProgram = m.programs.vault.id;
  split.treasuryOwnerStatus = 'real';
  split.vaultProgramStatus = 'real';
  const ids = structuredClone(identities);
  ids.release = {dex: key('dex'), quoteMint: key('quote')};
  return {m, ids};
}

test('base58 round trip', () => {
  const k = key('x');
  assert.equal(base58Encode(base58Decode(k)), k);
});

test('a draft manifest (placeholders) cannot produce a release', () => {
  assert.throws(() => resolveIdentities('release', draftFrom(manifest)), /placeholder/);
});

test('the live manifest in either state: a release resolves from it exactly when it holds no placeholder', () => {
  let resolved = null;
  try { resolved = resolveIdentities('release'); } catch (error) { assert.match(error.message, /placeholder|a draft fixture|well-known|uniform/); }
  if (resolved) for (const bytes of Object.values(resolved)) assert.equal(bytes.length, 32);
});

test('a consistent release manifest resolves every role from one source', () => {
  const {m, ids} = releaseReady();
  const r = resolveIdentities('release', m, ids);
  assert.equal(base58Encode(r.splitter), m.programs.feeSplitter.id);
  assert.equal(base58Encode(r.feed), m.programs.feed.id);
  assert.equal(base58Encode(r.vault), m.terms.fees.tradeFeeSplit.vaultProgram);
  assert.equal(base58Encode(r.treasuryOwner), m.terms.fees.tradeFeeSplit.treasuryOwner);
});

test('the splitter Vault program must equal programs.vault.id', () => {
  const {m, ids} = releaseReady();
  m.terms.fees.tradeFeeSplit.vaultProgram = key('other vault');
  assert.throws(() => resolveIdentities('release', m, ids), /differs from programs.vault.id/);
});

test('every placeholder is fatal', () => {
  for (const name of Object.values(PROGRAM_ROLES)) {
    const {m, ids} = releaseReady();
    m.programs[name].id = 'PLACEHOLDER: later';
    assert.throws(() => resolveIdentities('release', m, ids), /placeholder/, name);
  }
  for (const field of ['treasuryOwnerStatus', 'vaultProgramStatus']) {
    const {m, ids} = releaseReady();
    m.terms.fees.tradeFeeSplit[field] = 'PLACEHOLDER: Devnet';
    assert.throws(() => resolveIdentities('release', m, ids), /placeholder/, field);
  }
  for (const role of ['dex', 'quoteMint']) {
    const {m, ids} = releaseReady();
    ids.release[role] = 'PLACEHOLDER: later';
    assert.throws(() => resolveIdentities('release', m, ids), /placeholder/, role);
  }
});

test('two identity roles may not share an address, the Launch included', () => {
  for (const [a, b] of [['feed', 'core'], ['launch', 'core'], ['launch', 'feeSplitter']]) {
    const {m, ids} = releaseReady();
    m.programs[a].id = m.programs[b].id;
    assert.throws(() => resolveIdentities('release', m, ids), /share one address/, `${a}=${b}`);
  }
  const {m, ids} = releaseReady();
  ids.release.dex = m.programs.vault.id;
  assert.throws(() => resolveIdentities('release', m, ids), /share one address/, 'dex = vault program');
});

// Cases the third review found accepted although wrong.
test('the complete draft fixture identity set is rejected as a release', () => {
  const {m, ids} = releaseReady();
  const draft = draftIdentities(ids);
  for (const [role, key] of Object.entries(PROGRAM_ROLES)) m.programs[key].id = base58Encode(draft[role]);
  m.terms.fees.tradeFeeSplit.treasuryOwner = base58Encode(draft.treasuryOwner);
  m.terms.fees.tradeFeeSplit.vaultProgram = base58Encode(draft.vault);
  ids.release = {dex: base58Encode(draft.dex), quoteMint: base58Encode(draft.quoteMint)};
  assert.throws(() => resolveIdentities('release', m, ids), /draft fixture/);
  for (const role of ['treasuryOwner', 'dex', 'quoteMint']) {
    const r = releaseReady();
    if (role === 'treasuryOwner') r.m.terms.fees.tradeFeeSplit.treasuryOwner = base58Encode(draft.treasuryOwner);
    else r.ids.release[role] = base58Encode(draft[role]);
    assert.throws(() => resolveIdentities('release', r.m, r.ids), /draft fixture/, role);
  }
});

test('an unresolved Launch ID is rejected', () => {
  const {m, ids} = releaseReady();
  m.programs.launch.id = 'PLACEHOLDER: new immutable program ID, assigned at deployment';
  assert.throws(() => resolveIdentities('release', m, ids), /programs.launch.id is a placeholder/);
});

test('the known splitter placeholder keys are rejected by value, without status fields', () => {
  for (const [field, value] of [['treasuryOwner', KNOWN_PLACEHOLDER_KEYS[0]], ['vaultProgram', KNOWN_PLACEHOLDER_KEYS[1]]]) {
    const {m, ids} = releaseReady();
    delete m.terms.fees.tradeFeeSplit.treasuryOwnerStatus;
    delete m.terms.fees.tradeFeeSplit.vaultProgramStatus;
    m.terms.fees.tradeFeeSplit[field] = value;
    if (field === 'vaultProgram') m.programs.vault.id = value;
    assert.throws(() => resolveIdentities('release', m, ids), /placeholder/, field);
  }
});

test('the Rust harness fixture [0x4c; 32] is rejected as Launch ID and as treasury owner', () => {
  const fixture = base58Encode(Buffer.alloc(32, 0x4c));
  let {m, ids} = releaseReady();
  m.programs.launch.id = fixture;
  assert.throws(() => resolveIdentities('release', m, ids), /uniform test fixture/);
  ({m, ids} = releaseReady());
  m.terms.fees.tradeFeeSplit.treasuryOwner = fixture;
  assert.throws(() => resolveIdentities('release', m, ids), /uniform test fixture/);
});

// Every 32-byte identity literal in the generation's Rust and node sources ([n; 32] arrays and quoted base58
// addresses) must be in the set release validation rejects by value.
test('every literal identity in the test sources is rejected for a release', () => {
  const root = fileURLToPath(new URL('../..', import.meta.url));
  const files = [];
  const walk = dir => {
    for (const name of readdirSync(dir)) {
      const path = join(dir, name);
      if (name === 'node_modules' || name.startsWith('.')) continue;
      if (statSync(path).isDirectory()) walk(path);
      else if (/\.(rs|mjs)$/.test(name)) files.push(path);
    }
  };
  walk(root);
  let checked = 0;
  for (const file of files) {
    const text = readFileSync(file, 'utf8');
    for (const match of text.matchAll(/\[(0x[0-9a-fA-F]+|[0-9]+)(?:u8)?;\s*32\]/g)) {
      const bytes = Buffer.alloc(32, Number(match[1]));
      assert.ok(rejectedAddressReason(bytes), `${file}: ${match[0]} would be accepted as a release identity`);
      checked += 1;
    }
    for (const match of text.matchAll(/['"]([1-9A-HJ-NP-Za-km-z]{32,44})['"]/g)) {
      let bytes;
      try { bytes = base58Decode(match[1]); } catch { continue; }
      assert.ok(rejectedAddressReason(bytes), `${file}: ${match[1]} would be accepted as a release identity`);
      checked += 1;
    }
  }
  assert.ok(checked >= 30, `scanned ${checked} literals in ${files.length} files`);
});

test('the generated config.sha256 binds every compiled constant and identity', async () => {
  const {configDigest, render} = await import('./gen-terms.mjs');
  const {execFileSync} = await import('node:child_process');
  const {mkdtempSync} = await import('node:fs');
  const {tmpdir} = await import('node:os');
  const out = mkdtempSync(join(tmpdir(), 'cf1-terms-'));
  execFileSync(process.execPath, [fileURLToPath(new URL('./gen-terms.mjs', import.meta.url)), '--profile', 'draft', out]);
  const written = readFileSync(join(out, 'config.sha256'), 'utf8').trim();
  assert.equal(written, configDigest(render('draft')));
  const changed = structuredClone(manifest);
  changed.terms.fees.curveFeeBps += 1;
  assert.notEqual(configDigest(render('draft', [], {manifest: changed})), written);
});

// One frozen configuration per build (review finding 4): build.sh copies generation.json and identities.json once and
// every generator reads only those copies through CURVE_FIRST_FROZEN_*.
test('the generators read only the frozen copies when build.sh provides them', async () => {
  const {spawnSync} = await import('node:child_process');
  const {mkdtempSync, writeFileSync: write} = await import('node:fs');
  const {tmpdir} = await import('node:os');
  const genTerms = fileURLToPath(new URL('./gen-terms.mjs', import.meta.url));
  const feedConstants = fileURLToPath(new URL('../feed/feed-constants.mjs', import.meta.url));
  const dir = mkdtempSync(join(tmpdir(), 'cf1-frozen-'));
  const clean = {...process.env};
  for (const k of ['CURVE_FIRST_FROZEN_GENERATION_JSON', 'CURVE_FIRST_FROZEN_IDENTITIES_JSON', 'CURVE_FIRST_GENERATION_JSON']) delete clean[k];
  const run = (script, out, env = {}) => {
    const r = spawnSync(process.execPath, [script, '--profile', 'draft', join(dir, out)], {env: {...clean, ...env}, encoding: 'utf8'});
    assert.equal(r.status, 0, r.stderr);
    return file => readFileSync(join(dir, out, file), 'utf8');
  };
  const frozen = (name, value) => { const p = join(dir, name); write(p, typeof value === 'string' ? value : JSON.stringify(value, null, 2)); return p; };
  const base = run(genTerms, 'base');
  const same = run(genTerms, 'same', {CURVE_FIRST_FROZEN_GENERATION_JSON: frozen('g.json', readFileSync(new URL('../../generation.json', import.meta.url), 'utf8')),
    CURVE_FIRST_FROZEN_IDENTITIES_JSON: frozen('i.json', readFileSync(new URL('./identities.json', import.meta.url), 'utf8'))});
  assert.equal(same('config.sha256'), base('config.sha256'));
  const m999 = structuredClone(manifest); m999.terms.fundingTargetUsdc = 999;
  const target = run(genTerms, 'target', {CURVE_FIRST_FROZEN_GENERATION_JSON: frozen('g999.json', m999), CURVE_FIRST_GENERATION_JSON: join(dir, 'g.json')});
  assert.match(target('PerpUpCurveFirst/LaunchTerms.lean'), /abbrev TARGET_NET : UInt64 := 999000000\n/, 'the frozen copy wins over the fixture override');
  assert.notEqual(target('config.sha256'), base('config.sha256'));
  const otherIds = {...identities, testLabelPrefix: 'frozen copy test '};
  const ids = run(genTerms, 'ids', {CURVE_FIRST_FROZEN_IDENTITIES_JSON: frozen('i2.json', otherIds)});
  assert.notEqual(ids('identities.resolved.json'), base('identities.resolved.json'));
  assert.notEqual(ids('PerpUpCurveFirst/FeedConfig.lean'), base('PerpUpCurveFirst/FeedConfig.lean'), 'the FEED fixture publisher follows the frozen identities');
  const feed = run(feedConstants, 'feed', {CURVE_FIRST_FROZEN_IDENTITIES_JSON: join(dir, 'i2.json')});
  assert.equal(feed('PerpUpCurveFirst/FeedConfig.lean'), ids('PerpUpCurveFirst/FeedConfig.lean'));
  assert.deepEqual(JSON.parse(readFileSync(new URL('../../generation.json', import.meta.url), 'utf8')), manifest, 'the checkout is untouched');
});
