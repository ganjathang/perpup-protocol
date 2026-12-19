// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, describe, it} from 'node:test';
import {REPO_ROOT, assertInside, assertNoLinks, buildEnv, canonicalPath, checkOutputPath, checkWorkDir, checkoutProblem, ensureCheckout, inputsSha256, protectedFiles, protectedHashes, repoFiles, resolveCommit, scrubDeep, scrubPaths} from './subject.mjs';

const scratch = mkdtempSync(join(realpathSync(tmpdir()), 'qualify-subject-'));
after(() => rmSync(scratch, {recursive: true, force: true}));
const git = (cwd, ...args) => { const r = spawnSync('git', ['-c', 'user.name=t', '-c', 'user.email=ganjathang@users.noreply.github.com', ...args], {cwd, encoding: 'utf8'}); assert.equal(r.status, 0, r.stderr); return r.stdout.trim(); };

describe('checkWorkDir', () => {
  it('accepts a directory outside the repository and one below protocol/.build', () => {
    assert.doesNotThrow(() => checkWorkDir(join(scratch, 'w')));
    assert.doesNotThrow(() => checkWorkDir(join(REPO_ROOT, 'protocol/.build/qualify/abc')));
  });
  it('refuses the repository itself and any directory in it outside protocol/.build', () => {
    for (const bad of [REPO_ROOT, join(REPO_ROOT, 'protocol'), join(REPO_ROOT, 'protocol/generations/curve-first-1'), join(REPO_ROOT, 'tools/out')]) {
      assert.throws(() => checkWorkDir(bad), /inside the repository/, bad);
    }
  });
});

describe('symbolic links and output files', () => {
  it('resolves a work directory through a symbolic link into the repository and refuses it', () => {
    const link = join(scratch, 'sneaky');
    symlinkSync(join(REPO_ROOT, 'protocol'), link, 'dir');
    assert.throws(() => checkWorkDir(join(link, 'generations')), /inside the repository/);
    assert.equal(canonicalPath(join(link, 'not', 'yet')), join(realpathSync(join(REPO_ROOT, 'protocol')), 'not', 'yet'));
  });
  it('refuses a subject directory that resolves outside the work directory', () => {
    const work = join(scratch, 'wk');
    mkdirSync(work);
    symlinkSync(tmpdir(), join(work, 'escape'), 'dir');
    assert.throws(() => assertInside(work, join(work, 'escape', 'x')), /outside the work directory/);
    assert.doesNotThrow(() => assertInside(work, join(work, 'ok', 'x')));
  });
  it('allows an output file outside the repository and the work directory, or below protocol/.build, and nothing else', () => {
    const work = join(scratch, 'work-out');
    assert.doesNotThrow(() => checkOutputPath(join(scratch, 'report.json'), work));
    assert.doesNotThrow(() => checkOutputPath(join(REPO_ROOT, 'protocol/.build/reports/r.json'), join(scratch, 'elsewhere')));
    for (const bad of ['protocol/generations/curve-first-1/generation.json', 'protocol/upstream-pins.json', 'protocol/qualification/abc.json', 'README.md', 'tools/qualify/x.json']) {
      assert.throws(() => checkOutputPath(join(REPO_ROOT, bad), work), /inside the repository/, bad);
    }
    assert.throws(() => checkOutputPath(join(work, 'repo/protocol/x.json'), work), /inside the work directory/);
  });
  it('refuses a subject directory whose fixed entries are symbolic links', () => {
    const dir = join(scratch, 'subject-links');
    mkdirSync(join(dir, 'repo'), {recursive: true});
    assert.doesNotThrow(() => assertNoLinks(dir));
    symlinkSync(join(REPO_ROOT, 'protocol'), join(dir, 'repo/protocol'), 'dir');
    assert.throws(() => assertNoLinks(dir), /symbolic link/);
    symlinkSync(tmpdir(), join(dir, 'steps'), 'dir');
    assert.throws(() => assertNoLinks(dir, ['steps']), /symbolic link/);
  });
  it('removes inherited overrides of the build, cargo output and Lean paths from the child environment', () => {
    const saved = {...process.env};
    Object.assign(process.env, {CARGO_TARGET_DIR: '/x', CARGO_BUILD_TARGET_DIR: '/x', RUSTFLAGS: '-C x', CURVE_FIRST_WORK_DIR: '/x', LEAN_PATH: '/x', PERPUP_THING: '1', KEEP_ME: 'yes'});
    try {
      const env = buildEnv('/lean/bin');
      for (const k of ['CARGO_TARGET_DIR', 'CARGO_BUILD_TARGET_DIR', 'RUSTFLAGS', 'CURVE_FIRST_WORK_DIR', 'LEAN_PATH', 'PERPUP_THING']) assert.equal(env[k], undefined, k);
      assert.equal(env.KEEP_ME, 'yes');
      assert.ok(env.PATH.startsWith('/lean/bin:'));
    } finally { for (const k of Object.keys(process.env)) if (!(k in saved)) delete process.env[k]; Object.assign(process.env, saved); }
  });
});

describe('protected files', () => {
  it('cover everything below protocol/ and rehearsal/: pins, generation.json, identities, Lean sources, scripts and release records', () => {
    const files = protectedFiles();
    for (const f of ['protocol/upstream-pins.json', 'protocol/generations/curve-first-1/generation.json', 'protocol/generations/curve-first-1/sources/launch/identities.json',
      'protocol/generations/curve-first-1/sources/launch/Launch.lean', 'protocol/generations/curve-first-1/sources/feed/Feed.lean', 'protocol/generations/curve-first-1/build.sh',
      'rehearsal/draft-manifest.mjs']) assert.ok(files.includes(f), f);
    assert.ok(files.some(f => f.startsWith('protocol/devnet/releases/')));
    assert.ok(!files.some(f => f.startsWith('protocol/.build/')));
    assert.ok(Object.values(protectedHashes()).every(h => /^[0-9a-f]{64}$/.test(h)));
  });
  it('a file change or an added file changes the protected hashes of a repository', () => {
    const repo = join(scratch, 'prot');
    mkdirSync(join(repo, 'protocol'), {recursive: true});
    git(repo, 'init', '-q');
    writeFileSync(join(repo, 'protocol/a.txt'), 'a');
    git(repo, 'add', '.');
    const before = JSON.stringify(protectedHashes(repo));
    writeFileSync(join(repo, 'protocol/a.txt'), 'b');
    assert.notEqual(JSON.stringify(protectedHashes(repo)), before);
    writeFileSync(join(repo, 'protocol/a.txt'), 'a');
    assert.equal(JSON.stringify(protectedHashes(repo)), before);
    writeFileSync(join(repo, 'protocol/new.txt'), 'n');
    assert.ok(repoFiles(repo, ['protocol']).includes('protocol/new.txt'));
    assert.notEqual(JSON.stringify(protectedHashes(repo)), before);
  });
});

describe('inputsSha256', () => {
  it('covers protocol/ and rehearsal/ files except the pins file and changes with any of them', () => {
    const dir = join(scratch, 'snap');
    for (const f of ['protocol/x.sh', 'protocol/upstream-pins.json', 'rehearsal/r.mjs', 'docs/d.md']) { mkdirSync(join(dir, f, '..'), {recursive: true}); writeFileSync(join(dir, f), f); }
    const files = ['protocol/x.sh', 'protocol/upstream-pins.json', 'rehearsal/r.mjs', 'docs/d.md'];
    const base = inputsSha256(dir, files);
    writeFileSync(join(dir, 'protocol/upstream-pins.json'), 'other');
    writeFileSync(join(dir, 'docs/d.md'), 'other');
    assert.equal(inputsSha256(dir, files), base);
    writeFileSync(join(dir, 'rehearsal/r.mjs'), 'other');
    assert.notEqual(inputsSha256(dir, files), base);
  });
});

describe('scrubPaths', () => {
  it('replaces absolute local paths, also inside nested values', () => {
    const home = ['', 'Users', 'someone', 'proj', 'x.lean'].join('/');
    const tmp = ['', 'private', 'tmp', 'w', 'log'].join('/');
    assert.equal(scrubPaths(`error in ${home}:3 and "${tmp}"`), 'error in <path> and "<path>"');
    assert.deepEqual(scrubDeep({a: [`${home}`], n: 1}), {a: ['<path>'], n: 1});
  });
});

describe('checkouts', () => {
  const origin = join(scratch, 'origin');
  mkdirSync(origin);
  git(origin, 'init', '-q', '-b', 'main');
  writeFileSync(join(origin, 'f.txt'), 'one');
  git(origin, 'add', '.');
  git(origin, 'commit', '-q', '-m', 'one');
  const commit = git(origin, 'rev-parse', 'HEAD');

  it('resolves a branch to its commit and passes a full commit through', () => {
    assert.equal(resolveCommit(origin, 'main'), commit);
    assert.equal(resolveCommit(origin, commit), commit);
    assert.throws(() => resolveCommit(origin, 'no-such-branch'), /not a ref/);
  });
  it('fetches a clean checkout, reuses it and refuses a dirty or moved one', () => {
    const dest = join(scratch, 'co');
    assert.equal(ensureCheckout(origin, commit, dest).reused, false);
    assert.equal(checkoutProblem(dest, commit), null);
    assert.equal(ensureCheckout(origin, commit, dest).reused, true);
    writeFileSync(join(dest, 'stray.txt'), 'x');
    assert.match(checkoutProblem(dest, commit), /differs/);
    assert.throws(() => ensureCheckout(origin, commit, dest), /Remove it/);
    rmSync(join(dest, 'stray.txt'));
    writeFileSync(join(dest, 'f.txt'), 'changed');
    assert.throws(() => ensureCheckout(origin, commit, dest), /Remove it/);
    assert.match(checkoutProblem(dest, 'f'.repeat(40)), /expected/);
  });
  it('the real tool files are not modified by reading them', () => assert.ok(readFileSync(join(REPO_ROOT, 'protocol/upstream-pins.json'), 'utf8').includes('"next"')));
});
