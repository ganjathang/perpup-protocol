// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Offline tests of rebuild.mjs: what is read from the manifest, what is refused and how the comparison judges. Nothing is compiled here.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdirSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {fileURLToPath} from 'node:url';
import {decodeBase58, encodeBase58} from '../../client/lib/solana.mjs';
import {LOADER} from '../../client/lib/perpup.mjs';
import {FILES, MANIFEST, OWN, SOURCES, UPSTREAM, buildInputs, checkCommitments, checkPins, checkPrograms, checkSources, compare, newFolder, report} from './rebuild.mjs';

const root = fileURLToPath(new URL('../../', import.meta.url));
const json = file => JSON.parse(readFileSync(join(root, file), 'utf8'));
const manifest = () => json(MANIFEST);
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const fresh = () => mkdtempSync(join(tmpdir(), 'rebuild-'));

test('the eight programs of the manifest are the five built here and the three of upstream', () => {
  assert.deepEqual([...OWN, ...Object.keys(UPSTREAM)].sort(), Object.keys(manifest().programs).sort());
  assert.deepEqual(Object.keys(FILES).sort(), Object.keys(manifest().programs).sort());
});

test('the inputs built from the manifest give the commitments of the release', async () => {
  const release = manifest();
  const inputs = buildInputs(release);
  assert.equal(inputs.wrapper.vault, release.dexVault);
  assert.equal(inputs.register.noticeMinSeconds, 0);
  assert.equal(inputs.feed.predecessorFeed, null);
  assert.deepEqual(await checkCommitments(join(root, SOURCES), inputs, release.build.commitments), release.build.commitments);
});

test('another identity gives other commitments and is refused', async () => {
  const release = manifest();
  release.programs.core = encodeBase58(createHash('sha256').update('another core').digest());
  assert.throws(() => buildInputs(release), /DEX vault/);
  const inputs = buildInputs(manifest());
  inputs.wrapper.matcherProgram = release.programs.core;
  await assert.rejects(checkCommitments(join(root, SOURCES), inputs, release.build.commitments), /bundle commitment/);
  assert.throws(() => buildInputs({...manifest(), cluster: 'mainnet'}), /Devnet/);
});

test('the pins of the manifest have to be those of the pins file', () => {
  const pins = json('protocol/upstream-pins.json');
  assert.equal(checkPins(manifest(), pins).lean, '4.36.0');
  for (const name of ['percolatorLean', 'leanSvm', 'leanCommit']) {
    const release = manifest();
    release.upstream[name] = '0'.repeat(40);
    assert.throws(() => checkPins(release, pins), new RegExp(`pin ${name}`));
  }
});

test('the program sources have to be those of the release commit', () => {
  const git = ({known = 0, diff = 0, status = ''} = {}) => (_, args) => ({status: {'cat-file': known, diff}[args[2]] ?? 0, stdout: status});
  assert.doesNotThrow(() => checkSources('.', 'a'.repeat(40), git()));
  assert.throws(() => checkSources('.', 'a'.repeat(40), git({known: 1})), /history/);
  assert.throws(() => checkSources('.', 'a'.repeat(40), git({diff: 1})), /differs from commit/);
  assert.throws(() => checkSources('.', 'a'.repeat(40), git({status: '?? new.lean'})), /differs from commit/);
});

test('a changed or added program file is refused; proofs, documentation and tests beside it are not', () => {
  const repo = fresh();
  const git = (...args) => assert.equal(spawnSync('git', ['-C', repo, '-c', 'user.name=t', '-c', 'user.email=t@t', '-c', 'commit.gpgsign=false', ...args]).status, 0);
  const write = (file, text) => { mkdirSync(join(repo, SOURCES, file, '..'), {recursive: true}); writeFileSync(join(repo, SOURCES, file), text); };
  git('init', '-q');
  write('feed/Feed.lean', 'a');
  git('add', '.'); git('commit', '-qm', 'release');
  const commit = spawnSync('git', ['-C', repo, 'rev-parse', 'HEAD'], {encoding: 'utf8'}).stdout.trim();
  for (const beside of ['feed/proofs/New.lean', 'feed/README.md', 'feed/layout.test.mjs', 'tools/check.py']) write(beside, 'b');
  assert.doesNotThrow(() => checkSources(repo, commit));
  git('add', '.'); git('commit', '-qm', 'proofs');
  assert.doesNotThrow(() => checkSources(repo, commit));
  write('feed/Extra.lean', 'c');
  assert.throws(() => checkSources(repo, commit), /differs from commit/);
  git('add', '.'); git('commit', '-qm', 'extra');
  assert.throws(() => checkSources(repo, commit), /differs from commit/);
});

// Without the history (a ZIP download, a shallow clone) the release commit is missing and nothing can be compared.
const releaseCommit = manifest().sourceCommit;
const hasRelease = spawnSync('git', ['-C', root, 'cat-file', '-e', `${releaseCommit}^{commit}`]).status === 0;
test('the program sources of this checkout are those of the current release', {skip: !hasRelease && 'the release commit is not in this checkout'}, () => {
  assert.doesNotThrow(() => checkSources(root, releaseCommit));
});

test('the build folder is new or empty and outside the repository', () => {
  assert.throws(() => newFolder(join(root, 'out'), root), /outside/);
  assert.throws(() => newFolder(root, root), /outside/);
  const used = fresh();
  writeFileSync(join(used, 'file'), '');
  assert.throws(() => newFolder(used, root), /not empty/);
  assert.doesNotThrow(() => newFolder(join(fresh(), 'new'), root));
});

test('a manifest without exactly the eight programs is refused, to build and to compare', async () => {
  const maps = release => [release.programs, release.programData, release.sha256, release.verification.elfBytes];
  for (let i = 0; i < 4; i += 1) {
    const shorter = manifest();
    delete maps(shorter)[i].wrapper;
    const longer = manifest();
    maps(longer)[i].extra = maps(longer)[i].wrapper;
    const empty = manifest();
    for (const name of Object.keys(maps(empty)[i])) delete maps(empty)[i][name];
    for (const release of [shorter, longer, empty]) {
      assert.throws(() => checkPrograms(release), /has to name exactly/);
      assert.throws(() => buildInputs(release), /has to name exactly/);
      await assert.rejects(compare(fresh(), {manifest: release}), /has to name exactly/);
    }
  }
  assert.doesNotThrow(() => checkPrograms(manifest()));
});

/** A release of made-up programs, its local files and a cluster that serves them. */
function deployment(change = () => {}) {
  const release = manifest();
  const folder = fresh();
  const accounts = new Map();
  const chain = {};
  for (const name of Object.keys(release.programs)) {
    const bytes = Buffer.from(`program ${name}`);
    writeFileSync(join(folder, FILES[name]), bytes);
    release.sha256[name] = sha256(bytes);
    release.verification.elfBytes[name] = bytes.length;
    chain[name] = {authority: null, bytes, executable: true};
  }
  change(chain, folder, release);
  for (const [name, {authority, bytes, executable}] of Object.entries(chain)) {
    const program = Buffer.alloc(36);
    program.writeUInt32LE(2);
    decodeBase58(release.programData[name], 32).copy(program, 4);
    const data = Buffer.alloc(45);
    data.writeUInt32LE(3);
    if (authority) { data[12] = 1; decodeBase58(authority, 32).copy(data, 13); }
    accounts.set(release.programs[name], {owner: LOADER, executable, data: program});
    accounts.set(release.programData[name], {owner: LOADER, executable: false, data: Buffer.concat([data, bytes])});
  }
  const connection = {getGenesisHash: async () => release.genesisHash, getMultipleAccounts: async keys => ({value: keys.map(key => accounts.get(key))})};
  return {folder, manifest: release, connection};
}
const judge = async change => { const {folder, ...options} = deployment(change); return report(await compare(folder, options)); };

test('equal bytes match the manifest and the chain', async () => {
  const {ok, text} = await judge();
  assert.ok(ok);
  assert.match(text, /all 8 programs match the release manifest and Solana Devnet, byte for byte/);
});

test('one other byte, a missing file, an authority, trailing zeros or another length on chain are differences', async () => {
  const changes = [
    (_, folder) => writeFileSync(join(folder, FILES.core), 'program c0re'),
    chain => { chain.core.bytes = Buffer.from('program corE'); },
    chain => { chain.core.bytes = Buffer.from('program core\0\0\0'); },
    chain => { chain.core.bytes = Buffer.from('program cor'); },
    chain => { chain.core.authority = manifest().operator; },
    (_, folder, release) => { release.verification.elfBytes.core += 1; },
  ];
  for (const change of changes) {
    const {ok, text} = await judge(change);
    assert.equal(ok, false);
    assert.match(text, /1 of 8 programs differ/);
  }
  const {folder, manifest: release} = deployment();
  writeFileSync(join(folder, FILES.feed), '');
  assert.equal(report(await compare(folder, {manifest: release})).ok, false);
});

test('without a connection only the manifest is compared and the report says so', async () => {
  const {folder, manifest: release} = deployment();
  const {ok, text} = report(await compare(folder, {manifest: release}));
  assert.ok(ok);
  assert.match(text, /chain: not checked/);
  assert.match(text, /match the release manifest, byte for byte/);
});

test('an endpoint of another cluster or a program that is not executable stops the comparison', async () => {
  const other = deployment();
  other.connection.getGenesisHash = async () => 'another';
  await assert.rejects(compare(other.folder, other), /cluster/);
  const dead = deployment(chain => { chain.wrapper.executable = false; });
  await assert.rejects(compare(dead.folder, dead), /wrapper: no executable program/);
});
