// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {basename, dirname} from 'node:path';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {draftFrom} from './curve-first-1/draft-manifest.fixture.mjs';

const LIB = fileURLToPath(new URL('./verify-checkout.sh', import.meta.url));
const ABSOLUTE = fileURLToPath(new URL('./absolute-path.sh', import.meta.url));
const BUILD = fileURLToPath(new URL('./curve-first-1/build.sh', import.meta.url));
const ENV = {...process.env, GIT_AUTHOR_NAME: 'test', GIT_AUTHOR_EMAIL: '', GIT_COMMITTER_NAME: 'test', GIT_COMMITTER_EMAIL: '',
  GIT_CONFIG_GLOBAL: '/dev/null', GIT_CONFIG_NOSYSTEM: '1'};

const git = (dir, ...args) => {
  const r = spawnSync('git', ['-C', dir, ...args], {env: ENV, encoding: 'utf8'});
  assert.equal(r.status, 0, r.stderr);
  return r.stdout.trim();
};
const tmp = () => realpathSync(mkdtempSync(join(tmpdir(), 'verify-checkout-')));

// A repository with one tracked file, an ignore rule, and two commits; returns [dir, first, head].
function repo(dir) {
  mkdirSync(dir, {recursive: true});
  git(dir, 'init', '-q');
  writeFileSync(join(dir, '.gitignore'), '/build/\n');
  writeFileSync(join(dir, 'Source.lean'), 'def a := 1\n');
  git(dir, 'add', '.');
  git(dir, 'commit', '-q', '-m', 'one');
  const first = git(dir, 'rev-parse', 'HEAD');
  writeFileSync(join(dir, 'Source.lean'), 'def a := 2\n');
  git(dir, 'commit', '-q', '-am', 'two');
  return [dir, first, git(dir, 'rev-parse', 'HEAD')];
}

const run = script => spawnSync('bash', ['-c', `source "${LIB}"; ${script}`], {env: ENV, encoding: 'utf8'});

test('accepts a clean checkout at the pin, with ignored outputs present', () => {
  const [dir, , head] = repo(join(tmp(), 'r'));
  mkdirSync(join(dir, 'build'));
  writeFileSync(join(dir, 'build', 'out.so'), 'x');
  assert.equal(run(`verify_checkout "${dir}" ${head} r`).status, 0);
});

for (const [name, tamper, expected] of [
  ['a checkout at another commit', (dir, first) => git(dir, 'checkout', '-q', '--detach', first), 'the pin is'],
  ['a modified tracked file', dir => writeFileSync(join(dir, 'Source.lean'), 'def a := 3\n'), 'differs from'],
  ['a staged change', dir => { writeFileSync(join(dir, 'Source.lean'), 'def a := 4\n'); git(dir, 'add', 'Source.lean'); }, 'differs from'],
  ['an untracked file', dir => writeFileSync(join(dir, 'Extra.lean'), 'def b := 1\n'), 'differs from'],
]) {
  test(`refuses ${name}`, () => {
    const [dir, first, head] = repo(join(tmp(), 'r'));
    tamper(dir, first);
    const r = run(`verify_checkout "${dir}" ${head} r`);
    assert.equal(r.status, 1);
    assert.match(r.stderr, new RegExp(expected));
  });
}

test('refuses a directory that is not a checkout', () => {
  const r = run(`verify_checkout "${tmp()}" ${'a'.repeat(40)} r`);
  assert.equal(r.status, 1);
  assert.match(r.stderr, /not a git checkout/);
});

function lakeWorkspace() {
  const root = tmp();
  const [pkg, , rev] = repo(join(root, '.lake', 'packages', 'lean-svm'));
  writeFileSync(join(root, 'lake-manifest.json'), JSON.stringify({packages: [{name: '«lean-svm»', type: 'git', rev}]}));
  return [root, pkg];
}

test('verify_lake_packages accepts every package at its manifest revision', () => {
  const [root] = lakeWorkspace();
  assert.equal(run(`verify_lake_packages "${root}"`).status, 0);
});

test('verify_lake_packages refuses a tampered cached package', () => {
  const [root, pkg] = lakeWorkspace();
  writeFileSync(join(pkg, 'Source.lean'), 'def a := 99\n');
  const r = run(`verify_lake_packages "${root}"`);
  assert.equal(r.status, 1);
  assert.match(r.stderr, /lake package lean-svm/);
});

test('verify_lake_packages refuses a missing package or an unpinned revision', () => {
  const [root, pkg] = lakeWorkspace();
  rmSync(pkg, {recursive: true});
  assert.equal(run(`verify_lake_packages "${root}"`).status, 1);
  writeFileSync(join(root, 'lake-manifest.json'), JSON.stringify({packages: [{name: 'x', type: 'git', rev: 'main'}]}));
  assert.match(run(`verify_lake_packages "${root}"`).stderr, /without an exact git revision/);
});

test('build.sh refuses a tampered cached percolator-lean checkout before building anything', () => {
  const work = tmp();
  repo(join(work, 'percolator-lean'));
  // The draft profile validates a draft manifest; the live file may already be a built or release manifest, so the
  // test builds its own draft copy of it instead of depending on the live state.
  const manifestDir = tmp();
  const manifest = join(manifestDir, 'generation.json');
  writeFileSync(manifest, JSON.stringify(draftFrom(JSON.parse(readFileSync(new URL('./curve-first-1/generation.json', import.meta.url), 'utf8')))));
  const r = spawnSync('bash', [BUILD], {env: {...ENV, CURVE_FIRST_WORK_DIR: work, CURVE_FIRST_GENERATION_JSON: manifest}, encoding: 'utf8'});
  assert.equal(r.status, 1, r.stderr);
  assert.match(r.stderr, /percolator-lean: .* the pin is [0-9a-f]{40}/);
  assert.equal(existsSync(join(work, 'elf')), false);
});

const draftManifestAt = path => writeFileSync(path, JSON.stringify(draftFrom(JSON.parse(readFileSync(new URL('./curve-first-1/generation.json', import.meta.url), 'utf8')))));

test('build.sh accepts a relative CURVE_FIRST_GENERATION_JSON and CURVE_FIRST_WORK_DIR', () => {
  const base = tmp();
  mkdirSync(join(base, 'in'));
  repo(join(base, 'work', 'percolator-lean'));
  draftManifestAt(join(base, 'in', 'generation.json'));
  const r = spawnSync('bash', [BUILD], {cwd: base, env: {...ENV, CURVE_FIRST_WORK_DIR: 'work', CURVE_FIRST_GENERATION_JSON: 'in/generation.json'}, encoding: 'utf8'});
  assert.equal(r.status, 1, r.stderr);
  assert.match(r.stderr, /percolator-lean: .* the pin is [0-9a-f]{40}/, 'both relative paths resolved; the build got as far as the checkout check');
  assert.doesNotMatch(r.stderr, /No such file|not a regular file/);
});

test('build.sh refuses a missing manifest override with a clear message and creates nothing', () => {
  const base = tmp();
  const r = spawnSync('bash', [BUILD], {cwd: base, env: {...ENV, CURVE_FIRST_WORK_DIR: 'work', CURVE_FIRST_GENERATION_JSON: 'nope/generation.json'}, encoding: 'utf8'});
  assert.equal(r.status, 1);
  assert.match(r.stderr, /absolute_path: nope\/generation\.json is not a regular file/);
  assert.equal(existsSync(join(base, 'work')), false);
});

test('build.sh removes a receipt left in the shared work directory before it builds anything', () => {
  const work = tmp();
  repo(join(work, 'percolator-lean'));
  writeFileSync(join(work, 'build-receipt.json'), '{"generation":"curve-first-1","identityProfile":"release"}\n');
  const manifest = join(tmp(), 'generation.json');
  draftManifestAt(manifest);
  const r = spawnSync('bash', [BUILD], {env: {...ENV, CURVE_FIRST_WORK_DIR: work, CURVE_FIRST_GENERATION_JSON: manifest}, encoding: 'utf8'});
  assert.equal(r.status, 1, r.stderr);
  assert.equal(existsSync(join(work, 'build-receipt.json')), false, 'a failed build leaves no receipt that describes other ELFs');
});

test('absolute_path resolves a relative file from any working directory and refuses a missing one', () => {
  const base = tmp();
  mkdirSync(join(base, 'a', 'b'), {recursive: true});
  writeFileSync(join(base, 'a', 'b', 'generation.json'), '{}');
  const at = (cwd, arg) => spawnSync('bash', ['-c', `source "${ABSOLUTE}"; absolute_path "${arg}"`], {cwd, encoding: 'utf8'});
  const viaRelative = at(join(base, 'a'), 'b/generation.json');
  assert.equal(viaRelative.status, 0, viaRelative.stderr);
  assert.equal(viaRelative.stdout.trim(), join(base, 'a', 'b', 'generation.json'));
  assert.equal(at(join(base, 'a', 'b'), 'generation.json').stdout.trim(), join(base, 'a', 'b', 'generation.json'));
  assert.equal(at(base, join(base, 'a', 'b', '..', 'b', 'generation.json')).stdout.trim(), join(base, 'a', 'b', 'generation.json'));
  assert.equal(at(base, 'a/missing.json').status, 1);
  assert.equal(basename(dirname(viaRelative.stdout.trim())), 'b');
});

test('absolute_path prints one line when the caller exports CDPATH', () => {
  const base = tmp();
  mkdirSync(join(base, 'sub'));
  writeFileSync(join(base, 'sub', 'generation.json'), '{}');
  const r = spawnSync('bash', ['-c', `source "${ABSOLUTE}"; absolute_path sub/generation.json`],
    {cwd: base, encoding: 'utf8', env: {...process.env, CDPATH: base}});
  assert.equal(r.status, 0, r.stderr);
  assert.equal(r.stdout, `${join(base, 'sub', 'generation.json')}\n`);
});

test('the resolved path still names the file after the build changes directory (the defect this fixes)', () => {
  const base = tmp();
  mkdirSync(join(base, 'sub'));
  mkdirSync(join(base, 'elsewhere'));
  writeFileSync(join(base, 'sub', 'generation.json'), '{}');
  const script = `source "${ABSOLUTE}"; relative=sub/generation.json; resolved="$(absolute_path "$relative")"; cd elsewhere; `
    + 'cmp -s "$resolved" "$resolved" && echo resolved-ok; cmp -s "$relative" "$relative" 2>/dev/null || echo relative-broken';
  const r = spawnSync('bash', ['-c', script], {cwd: base, encoding: 'utf8'});
  assert.deepEqual(r.stdout.trim().split('\n'), ['resolved-ok', 'relative-broken']);
});

test('absolute_target makes a not yet existing path absolute without creating it', () => {
  const base = tmp();
  const r = spawnSync('bash', ['-c', `source "${ABSOLUTE}"; absolute_target work/x/; absolute_target /already/absolute`], {cwd: base, encoding: 'utf8'});
  assert.deepEqual(r.stdout.trim().split('\n'), [join(base, 'work', 'x'), '/already/absolute']);
  assert.equal(existsSync(join(base, 'work')), false);
});
