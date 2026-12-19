// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * A subject is one upstream commit built in its own directory tree: a private copy of this repository's tracked
 * files (so build.sh runs unmodified, with its pins file rewritten in the copy only) and the upstream checkout that
 * build.sh expects below it. Nothing in the real repository is written; its released-generation files are hashed
 * before and after the run to prove it.
 */
import {cpSync, existsSync, lstatSync, mkdirSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, relative, resolve, sep} from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {fileSha256, git, listFiles, sha256Hex} from './run.mjs';
import {readManifest} from './manifest-diff.mjs';

export const REPO_ROOT = fileURLToPath(new URL('../../../', import.meta.url));
export const GENERATION = 'protocol/generations/curve-first-1';
const GEN_WORK = 'protocol/.build/generations/curve-first-1';
const GEN_WORK_REL = `repo/${GEN_WORK}`;
export const UPSTREAM_URL = 'https://github.com/aeyakovenko/percolator-lean.git';

/** Tracked and unignored untracked files below `dirs` of `root`, as sorted POSIX paths of existing regular files. */
export function repoFiles(root, dirs) {
  const listed = git(root, 'ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', ...dirs).split('\0').filter(Boolean);
  return [...new Set(listed)].filter(f => { try { return lstatSync(join(root, f)).isFile(); } catch { return false; } }).sort();
}

/** The released generation and everything the build reads from the repository: the run must leave these byte-identical. */
export const protectedFiles = (root = REPO_ROOT) => repoFiles(root, ['protocol', 'rehearsal']);

/** `{path -> sha256}` of the protected files. */
export const protectedHashes = (root = REPO_ROOT) => Object.fromEntries(protectedFiles(root).map(p => [p, fileSha256(join(root, p))]));

/**
 * SHA-256 over the PerpUp build and test inputs of a snapshot: every file below `protocol/` and `rehearsal/` except
 * the pins file, which differs per subject by design.
 */
export function inputsSha256(snapshotRoot, files) {
  const inputs = files.filter(f => (f.startsWith('protocol/') || f.startsWith('rehearsal/')) && f !== 'protocol/upstream-pins.json');
  return sha256Hex(inputs.map(f => `${f}\0${fileSha256(join(snapshotRoot, f))}`).join('\n'));
}

/** The nearest existing ancestor of `path`, resolved through symbolic links, with the missing remainder appended. */
export function canonicalPath(path) {
  const parts = [];
  let current = resolve(path);
  while (!existsSync(current)) { parts.unshift(current.slice(dirname(current).length).replace(/^[\\/]/, '')); current = dirname(current); }
  return join(realpathSync(current), ...parts);
}

/** Refuses a work directory that is inside the repository outside its git-ignored build directory (after symbolic links). */
export function checkWorkDir(work, root = REPO_ROOT) {
  const base = canonicalPath(root);
  const rel = relative(base, canonicalPath(work));
  const inside = rel === '' || (!rel.startsWith('..') && !rel.startsWith(sep) && !/^[A-Za-z]:/.test(rel));
  if (inside && !(rel === `protocol${sep}.build` || rel.startsWith(`protocol${sep}.build${sep}`))) {
    throw new Error(`work directory ${work} is inside the repository outside protocol/.build/; use a directory outside the tree or below protocol/.build/`);
  }
}

/**
 * Refuses an output file inside the repository except below the git-ignored protocol/.build/, and any file inside the work
 * directory (checkouts, snapshots and evidence live there). Copy a finished report into protocol/qualification/ by hand.
 */
export function checkOutputPath(file, work, root = REPO_ROOT) {
  const target = canonicalPath(file);
  const within = (base, path) => { const rel = relative(base, path); return rel === '' || (!rel.startsWith('..') && !rel.startsWith(sep) && !/^[A-Za-z]:/.test(rel)); };
  if (within(canonicalPath(root), target) && !within(join(canonicalPath(root), 'protocol', '.build'), target)) throw new Error(`output file ${file} is inside the repository outside protocol/.build/`);
  if (work && within(canonicalPath(work), target)) throw new Error(`output file ${file} is inside the work directory`);
}

/** The fixed top-level entries of a subject directory must be real files and directories, never symbolic links. */
export function assertNoLinks(dir, names = ['steps', 'results', 'logs', 'repo', 'elf-upstream', 'upstream-build-check', 'repo-files.json', 'draft-generation.json', 'repo/protocol', 'repo/protocol/.build',
  'repo/protocol/.build/generations', GEN_WORK_REL]) {
  for (const name of names) {
    let stat = null;
    try { stat = lstatSync(join(dir, name)); } catch { continue; }
    if (stat.isSymbolicLink()) throw new Error(`${join(dir, name)} is a symbolic link`);
  }
}

/** The directory `path` created below `work` must resolve inside it: a symbolic link must not lead elsewhere. */
export function assertInside(work, path) {
  const rel = relative(canonicalPath(work), canonicalPath(path));
  if (rel.startsWith('..') || rel.startsWith(sep)) throw new Error(`${path} resolves outside the work directory`);
}

/** Resolves a ref or commit of the upstream repository to a 40-hex commit with `git ls-remote` (or the commit itself). */
export function resolveCommit(url, ref) {
  if (/^[0-9a-f]{40}$/.test(ref)) return ref;
  const r = spawnSync('git', ['ls-remote', url, ref, `refs/heads/${ref}`], {encoding: 'utf8'});
  if (r.status !== 0) throw new Error(`git ls-remote ${url} ${ref} failed: ${r.stderr.trim()}`);
  const hit = r.stdout.split('\n').map(l => l.split('\t')).find(([sha, name]) => /^[0-9a-f]{40}$/.test(sha) && (name === ref || name === `refs/heads/${ref}`));
  if (!hit) throw new Error(`${ref} is not a ref of ${url}`);
  return hit[0];
}

/** HEAD is `commit` and the tree has no staged, modified or untracked file. Returns the problem text or null. */
export function checkoutProblem(dir, commit) {
  let head;
  try { head = git(dir, 'rev-parse', '--verify', 'HEAD'); } catch { return `${dir} is not a git checkout`; }
  if (head !== commit) return `HEAD is ${head}, expected ${commit}`;
  const status = git(dir, 'status', '--porcelain', '--untracked-files=all');
  return status === '' ? null : `the tree differs from ${commit}:\n${status}`;
}

/** Fetches `commit` of `url` into `dest` unless a clean checkout of it is already there. */
export function ensureCheckout(url, commit, dest) {
  if (existsSync(join(dest, '.git'))) {
    const problem = checkoutProblem(dest, commit);
    if (problem) throw new Error(`cached checkout ${dest}: ${problem}. Remove it before retrying.`);
    return {reused: true};
  }
  mkdirSync(dirname(dest), {recursive: true});
  const staged = `${dest}.staged`;
  rmSync(staged, {recursive: true, force: true});
  mkdirSync(staged);
  git(staged, 'init', '-q');
  try { git(staged, 'fetch', '-q', '--depth', '1', url, commit); } catch { git(staged, 'fetch', '-q', url, commit); }
  git(staged, 'checkout', '-q', '--detach', 'FETCH_HEAD');
  renameSync(staged, dest);
  const problem = checkoutProblem(dest, commit);
  if (problem) throw new Error(`fresh checkout is not clean: ${problem}`);
  return {reused: false};
}

/** Pins and toolchain of an upstream checkout, read from its own files. */
export function readPins(checkout, commit) {
  const m = readManifest(readFileSync(join(checkout, 'lake-manifest.json'), 'utf8'), readFileSync(join(checkout, 'lean-toolchain'), 'utf8'));
  const svm = m.packages.find(p => p.name === 'lean-svm');
  if (!svm) throw new Error('lake-manifest.json has no lean-svm package');
  return {commit, committedAt: git(checkout, 'log', '-1', '--format=%cI'), leanSvm: svm.rev, toolchain: m.toolchain, leanVersion: m.leanVersion, packages: m.packages};
}

/**
 * Builds the private repository snapshot of a subject: the tracked and unignored untracked files of `root` (what a
 * build from this working tree would see), exactly: files of an earlier snapshot that no longer exist are removed.
 * `next` of the snapshot's pins file is set to the subject's pins, and the draft manifest for those pins is written.
 * Returns the paths build.sh and the tests use and the SHA-256 of the PerpUp inputs of the snapshot.
 */
export function prepareRepo(subjectDir, pins, root = REPO_ROOT) {
  const repo = join(subjectDir, 'repo');
  const listFile = join(subjectDir, 'repo-files.json');
  const files = repoFiles(root, ['.']);
  let previous = [];
  try { previous = JSON.parse(readFileSync(listFile, 'utf8')); } catch { /* first snapshot */ }
  for (const f of previous) if (!files.includes(f)) rmSync(join(repo, f), {force: true});
  assertNoLinks(subjectDir);
  const checkedDirs = new Set();
  for (const f of files) {
    const dir = dirname(join(repo, f));
    mkdirSync(dir, {recursive: true});
    if (!checkedDirs.has(dir)) { assertInside(subjectDir, dir); checkedDirs.add(dir); }
    cpSync(join(root, f), join(repo, f));
  }
  writeFileSync(listFile, `${JSON.stringify(files)}\n`);
  const pinsFile = join(repo, 'protocol/upstream-pins.json');
  const file = JSON.parse(readFileSync(pinsFile, 'utf8'));
  file.next = {...file.next, percolatorLean: pins.commit, leanSvm: pins.leanSvm, toolchain: {...file.next.toolchain, lean: pins.leanVersion}};
  writeFileSync(pinsFile, `${JSON.stringify(file, null, 2)}\n`);
  const draft = spawnSync(process.execPath, [join(repo, 'rehearsal/draft-manifest.mjs')], {cwd: repo, encoding: 'utf8'});
  if (draft.status !== 0) throw new Error(`rehearsal/draft-manifest.mjs failed: ${draft.stderr.trim()}`);
  const manifest = JSON.parse(draft.stdout);
  manifest.upstream = {...manifest.upstream, pinsLine: 'next', percolatorLean: pins.commit, leanSvm: pins.leanSvm};
  if (manifest.toolchain) manifest.toolchain = {...manifest.toolchain, lean: `v${pins.leanVersion}`};
  const draftFile = join(subjectDir, 'draft-generation.json');
  writeFileSync(draftFile, `${JSON.stringify(manifest, null, 2)}\n`);
  const work = join(repo, GEN_WORK);
  return {repo, draftFile, work, checkout: join(work, 'percolator-lean'), generation: join(repo, GENERATION), inputsSha256: inputsSha256(repo, files)};
}

/** Every git package of the checkout's lake manifest is at its pinned revision with a clean tree: the list of problems. */
export function packageProblems(checkout) {
  const m = JSON.parse(readFileSync(join(checkout, 'lake-manifest.json'), 'utf8'));
  const problems = [];
  for (const p of m.packages) {
    const dir = join(checkout, '.lake/packages', String(p.name).replace(/^«|»$/g, ''));
    if (!existsSync(dir)) continue;
    const problem = checkoutProblem(dir, p.rev);
    if (problem) problems.push(`package ${p.name}: ${problem}`);
  }
  return problems;
}

/** Problems with the upstream sources of a subject: the checkout at its commit and the materialised packages, clean. */
export function treeProblems(checkout, commit) {
  const own = checkoutProblem(checkout, commit);
  return own ? [own] : packageProblems(checkout);
}

/** Copies an existing build directory (APFS clone when possible) into the subject unless it already has one. */
export function seedWorkDir(seed, work) {
  if (!seed || existsSync(work)) return false;
  mkdirSync(dirname(work), {recursive: true});
  const clone = spawnSync('cp', ['-cR', seed, work]);
  if (clone.status !== 0) { rmSync(work, {recursive: true, force: true}); cpSync(seed, work, {recursive: true}); }
  return true;
}

/** Process environment for builds: the given Lean directory first on PATH, no inherited generation overrides. */
export function buildEnv(leanBin) {
  const env = {...process.env};
  for (const k of Object.keys(env)) if (/^(CURVE_FIRST_|PERPUP_|LEAN_PATH$|RUSTUP_TOOLCHAIN$|CARGO_(BUILD_)?TARGET_DIR$|RUSTFLAGS$|CARGO_ENCODED_RUSTFLAGS$)/.test(k)) delete env[k];
  if (leanBin) env.PATH = `${leanBin}:${env.PATH}`;
  return env;
}

/** Replaces absolute local paths in text so a report carries none. */
export function scrubPaths(text) {
  return String(text).replace(/(?:\/(?:Users|home|private|tmp|var|opt|root)\/[^\s"'`)\]},;]*)/g, '<path>');
}

/** Deep copy of a JSON value with every string scrubbed. */
export function scrubDeep(value) {
  if (typeof value === 'string') return scrubPaths(value);
  if (Array.isArray(value)) return value.map(scrubDeep);
  if (value !== null && typeof value === 'object') return Object.fromEntries(Object.entries(value).map(([k, v]) => [k, scrubDeep(v)]));
  return value;
}
