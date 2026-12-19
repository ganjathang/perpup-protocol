// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * The steps that build and run things: upstream's proof replay, the certified compile of the four upstream
 * programs, the PerpUp build and tests, and upstream's own LiteSVM suite. Each takes a subject context and returns
 * `{details, evidence}` (paths relative to the subject directory) or throws a `StepFailure` that carries the same.
 * The commands and target lists are read from the repository's own `build.sh` and from the checkout, so they follow
 * those files instead of a second copy kept here.
 */
import {copyFileSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync} from 'node:fs';
import {join, relative} from 'node:path';
import {evidenceOf, git, run, sha256Hex} from './run.mjs';
import {checkoutProblem, packageProblems} from './subject.mjs';

export class StepFailure extends Error {
  constructor(message, {details = {}, evidence = []} = {}) { super(message); this.details = details; this.evidence = evidence; }
}

const rel = (ctx, path) => relative(ctx.dir, path);
const logOf = (ctx, name) => join(ctx.dir, 'logs', `${name}.log`);
/** A log path with any earlier content removed, so what a step parses is only what this run printed. */
export const freshLog = (ctx, name) => { const p = logOf(ctx, name); rmSync(p, {force: true}); return p; };
const need = (condition, message, extra) => { if (!condition) throw new StepFailure(message, extra); };

/** The lines of a bash array `name=( ... )` in `text`. */
export function bashArray(text, name) {
  const m = new RegExp(`^\\s*${name}=\\(\\n([\\s\\S]*?)\\n\\s*\\)`, 'm').exec(text);
  if (!m) throw new StepFailure(`build.sh has no ${name} array: the qualification cannot follow it`);
  return m[1].split('\n').map(l => l.trim()).filter(l => l !== '' && !l.startsWith('#'));
}

/** The four upstream targets of build.sh: `[{role, certified, module, entry, file}]`. */
export function upstreamTargets(buildSh) {
  const rows = bashArray(buildSh, 'targets').map(l => l.split(':'));
  need(rows.length === 4 && rows.every(r => r.length === 5), `build.sh targets array is not four role:certified:module:entry:file rows (${rows.length})`);
  return rows.map(([role, certified, module, entry, file]) => ({role, certified, module, entry, file}));
}

/** The upstream proof targets of build.sh (`upstream_proof_targets`), words across lines. */
export const proofTargets = buildSh => bashArray(buildSh, 'upstream_proof_targets').join(' ').split(/\s+/).filter(Boolean);

/** The expected digest of `certified` in upstream's `TypedCertifiedIndex.lean` (the same extraction as build.sh). */
export function expectedDigest(indexText, certified) {
  const start = indexText.indexOf('def CertifiedTarget.expectedDigest');
  if (start === -1) return '';
  const block = indexText.slice(start).split(/\n\s*\n/)[0] ?? '';
  const m = new RegExp(`^  \\| \\.${certified} => "([0-9a-f]*)"$`, 'm').exec(block);
  return m ? m[1] : '';
}

export function lake(ctx, args, log) {
  const before = existsSync(log) ? readFileSync(log, 'utf8').length : 0;
  const r = run('lake', args, {cwd: ctx.checkout, env: ctx.env, log});
  const out = readFileSync(log, 'utf8').slice(before);
  const completed = /Build completed successfully/.test(out);
  return {...r, ok: r.ok && completed, completed};
}

/** Lets Lake materialise the dependencies and verifies every package, lean-svm included, is at its pinned commit and clean. */
export function materialisePackages(ctx) {
  const log = freshLog(ctx, 'lake-setup');
  const r = run('lake', ['env', 'true'], {cwd: ctx.checkout, env: ctx.env, log});
  need(r.ok, `lake env true failed (exit ${r.code ?? r.signal ?? r.error}): ${r.tail.slice(-1500)}`, {evidence: [evidenceOf(ctx.dir, rel(ctx, log))]});
  const problems = packageProblems(ctx.checkout);
  need(problems.length === 0, `lake packages are not at their pins: ${problems.join('; ')}`);
}

/** Removes the Lake build outputs of the checkout and of every package, so the next build elaborates every proof again. */
export function coldReset(ctx) {
  const dirs = [join(ctx.checkout, '.lake/build')];
  const packages = join(ctx.checkout, '.lake/packages');
  if (existsSync(packages)) for (const name of readdirSync(packages)) dirs.push(join(packages, name, '.lake/build'));
  for (const d of dirs) rmSync(d, {recursive: true, force: true});
  return dirs.length;
}

/** Step (b): upstream's own full check at the commit, exactly the commands of `build.sh --verify-upstream`. */
export function proofsStep(ctx) {
  const buildSh = readFileSync(join(ctx.repo, 'protocol/generations/curve-first-1/build.sh'), 'utf8');
  const targets = upstreamTargets(buildSh);
  const proofs = proofTargets(buildSh);
  need(proofs.length >= 10, `build.sh lists only ${proofs.length} upstream proof targets`);
  const py = run('python3', ['-c', 'import sys; sys.exit(sys.version_info < (3, 10))'], {cwd: ctx.checkout, env: ctx.env, log: freshLog(ctx, 'python-check')});
  need(py.ok, 'Python 3.10 or newer is required for upstream checks');
  materialisePackages(ctx);
  const coldDirs = ctx.cold ? coldReset(ctx) : 0;
  const log = freshLog(ctx, 'proofs');
  const started = Date.now();
  const modules = targets.map(t => t.module);
  const evidenceBase = [rel(ctx, log)];
  const fail = (what, r) => { throw new StepFailure(`${what} failed (exit ${r.code ?? r.signal ?? r.error ?? 'no completion line'}): ${r.tail.slice(-2500)}`, {evidence: evidenceBase.map(p => evidenceOf(ctx.dir, p))}); };
  let r = lake(ctx, ['build', ...modules], log); if (!r.ok) fail('lake build of the four upstream modules', r);
  const orphans = join(ctx.dir, 'logs', 'upstream-orphans.txt');
  rmSync(orphans, {force: true});
  r = run('python3', ['-I', '-B', 'scripts/check_orphans.py'], {cwd: ctx.checkout, env: ctx.env, log: orphans}); if (!r.ok) fail('scripts/check_orphans.py', r);
  const orphanLines = readFileSync(orphans, 'utf8').split('\n').filter(l => l.trim() !== '' && !l.startsWith('$ '));
  need(orphanLines.length > 0, 'scripts/check_orphans.py printed nothing', {evidence: [evidenceOf(ctx.dir, rel(ctx, orphans))]});
  r = run('python3', ['-I', '-B', 'scripts/check_certified_artifacts.py'], {cwd: ctx.checkout, env: ctx.env, log}); if (!r.ok) fail('scripts/check_certified_artifacts.py', r);
  r = lake(ctx, ['build', '--wfail', ...proofs], log); if (!r.ok) fail('lake build --wfail of the upstream proof targets', r);
  const coverage = join(ctx.repo, 'protocol/generations/curve-first-1/proof-coverage.mjs');
  const leavesLog = freshLog(ctx, 'proof-leaves');
  const gen = join(ctx.repo, 'protocol/generations/curve-first-1');
  const leavesRun = run('node', [coverage, '--checkout', ctx.checkout, '--generation', gen, '--lean-svm-main', '--roots', proofs.join(','), '--leaves'], {cwd: ctx.repo, env: ctx.env, log: leavesLog});
  need(leavesRun.ok, `proof-coverage.mjs --leaves failed: ${leavesRun.tail.slice(-1500)}`);
  const leaves = readFileSync(leavesLog, 'utf8').split('\n').filter(l => l.trim() !== '' && !l.startsWith('$ '));
  need(leaves.length > 0, 'proof-coverage.mjs --leaves listed no lean-svm regression leaf: the replay would not cover the compiler checks');
  r = lake(ctx, ['build', '--wfail', ...leaves], log); if (!r.ok) fail('lake build --wfail of the lean-svm leaves', r);
  const dirty = checkoutProblem(ctx.checkout, ctx.pins.commit);
  need(dirty === null, `the replay changed the checkout: ${dirty}`);
  need(existsSync(join(ctx.checkout, '.lake/build/lib/lean/Percolator/Verify/TypedCertifiedIndex.olean')), 'TypedCertifiedIndex was not elaborated (no .olean)');
  return {
    details: {cold: Boolean(ctx.cold), coldResetDirs: coldDirs, commands: ['lake build <four modules>', 'check_orphans.py', 'check_certified_artifacts.py', `lake build --wfail ${proofs.length} proof targets`, `lake build --wfail ${leaves.length} lean-svm leaves`],
      proofTargets: proofs.length, lean4svmLeaves: leaves.length, orphanCheck: orphanLines[orphanLines.length - 1], seconds: Math.round((Date.now() - started) / 1000)},
    evidence: [evidenceOf(ctx.dir, rel(ctx, log)), evidenceOf(ctx.dir, rel(ctx, orphans)), evidenceOf(ctx.dir, rel(ctx, leavesLog))],
  };
}

/** Step (c): the four upstream programs compiled with --certify and compared with upstream's certified index. */
export function certifyStep(ctx) {
  const buildSh = readFileSync(join(ctx.repo, 'protocol/generations/curve-first-1/build.sh'), 'utf8');
  const targets = upstreamTargets(buildSh);
  materialisePackages(ctx);
  const log = freshLog(ctx, 'certify');
  let r = lake(ctx, ['build', ...targets.map(t => t.module)], log);
  need(r.ok, `lake build of the four upstream modules failed: ${r.tail.slice(-2000)}`);
  r = lake(ctx, ['build', 'lean-svm:lean-svm'], log);
  need(r.ok, `lake build lean-svm:lean-svm failed: ${r.tail.slice(-2000)}`);
  const svm = join(ctx.checkout, '.lake/packages/lean-svm');
  const compiler = join(svm, '.lake/build/bin/lean-svm');
  need(existsSync(compiler), 'the lean-svm compiler was not built');
  const index = readFileSync(join(ctx.checkout, 'Percolator/Verify/TypedCertifiedIndex.lean'), 'utf8');
  const outDir = join(ctx.dir, 'elf-upstream');
  mkdirSync(outDir, {recursive: true});
  const programs = {};
  const evidence = [rel(ctx, log)];
  for (const t of targets) {
    const out = join(outDir, t.file);
    const certifyLog = join(outDir, `${t.file.replace(/\.so$/, '')}.certify.log`);
    const c = run(compiler, ['build', t.module, t.entry, '-o', out, '--certify'], {cwd: ctx.checkout, log: certifyLog,
      env: {...ctx.env, LEAN_PATH: `${join(ctx.checkout, '.lake/build/lib/lean')}:${join(svm, '.lake/build/lib/lean')}`}});
    need(c.ok && existsSync(out), `compile --certify of ${t.role} failed (exit ${c.code ?? c.signal ?? c.error}): ${c.tail.slice(-2000)}`, {evidence: [evidenceOf(ctx.dir, rel(ctx, certifyLog))]});
    const bytes = readFileSync(out);
    const expected = expectedDigest(index, t.certified);
    need(/^[0-9a-f]{64}$/.test(expected), `no certified digest for ${t.certified} in TypedCertifiedIndex.lean`);
    programs[t.role] = {file: t.file, module: t.module, sha256: sha256Hex(bytes), size: bytes.length, indexDigest: expected, matchesIndex: sha256Hex(bytes) === expected};
    evidence.push(rel(ctx, out), rel(ctx, certifyLog));
  }
  const wrong = Object.entries(programs).filter(([, p]) => !p.matchesIndex).map(([role]) => role);
  const result = {details: {compilerRevision: git(svm, 'rev-parse', 'HEAD'), programs}, evidence: evidence.map(p => evidenceOf(ctx.dir, p))};
  if (wrong.length > 0) throw new StepFailure(`the compiled executable of ${wrong.join(', ')} does not equal upstream's certified digest`, result);
  return result;
}

/**
 * `build.sh --profile draft [--verify-upstream] --test` in the subject copy. Returns the receipt (or null when none was
 * written, which means the build itself did not finish) and the process result. The receipt is written before the
 * test phase, so its presence separates a failed build from failed tests.
 */
export function runBuildSh(ctx, {verifyUpstream, withTests}) {
  const log = freshLog(ctx, 'build');
  const args = [join(ctx.generation, 'build.sh'), '--profile', 'draft', ...(verifyUpstream ? ['--verify-upstream'] : []), ...(withTests ? ['--test'] : [])];
  const receiptPath = join(ctx.work, 'build-receipt.json');
  const result = run('bash', args, {cwd: ctx.repo, env: {...ctx.env, CURVE_FIRST_GENERATION_JSON: ctx.draftFile}, log});
  let receipt = null;
  try { receipt = JSON.parse(readFileSync(receiptPath, 'utf8')); } catch { /* not written */ }
  return {result, receipt, log, receiptPath};
}

/** Problems of a build receipt against the subject's pins (empty = the build and its checks are complete). */
export function receiptProblems(receipt, pins, {verifyUpstream}) {
  const problems = [];
  if (receipt.identityProfile !== 'draft') problems.push(`identity profile ${receipt.identityProfile}, not draft`);
  if (receipt.percolatorLean !== pins.commit) problems.push(`receipt percolatorLean ${receipt.percolatorLean} is not ${pins.commit}`);
  if (receipt.leanSvm !== pins.leanSvm) problems.push(`receipt leanSvm ${receipt.leanSvm} is not ${pins.leanSvm}`);
  if (verifyUpstream) {
    if (receipt.upstreamProofs?.status !== 'replayed') problems.push(`upstream proofs status ${receipt.upstreamProofs?.status}`);
    if (receipt.proofCoverage?.complete !== true) problems.push('proof coverage is not complete');
  }
  const programs = receipt.programs ?? {};
  for (const role of ['core', 'vault', 'matcher', 'oracleAdapter']) {
    const p = programs[role];
    if (!p) problems.push(`no ${role} row`);
    else if (p.matchesUpstreamCertified !== true) problems.push(`${role} does not equal upstream's certified digest`);
    else if (verifyUpstream && p.upstreamCertifiedProved !== true) problems.push(`${role} digest was not proved in the run`);
  }
  for (const role of ['feeSplitter', 'launch', 'feed']) {
    const p = programs[role];
    if (!p || !/^[0-9a-f]{64}$/.test(p.sha256 ?? '') || !(p.size > 0)) problems.push(`no built ${role} program`);
    else if (role !== 'feeSplitter' && p.certified !== true) problems.push(`${role} is not certified`);
  }
  return problems;
}

/** `{role -> {size, sha256}}` of the seven programs of a receipt. */
export const executablesOf = receipt => Object.fromEntries(Object.entries(receipt.programs).map(([role, p]) => [role, {size: p.size, sha256: p.sha256}]));

/** PerpUp's own LiteSVM tests (feed, launch, audit repro) against the ELFs of the receipt: `feed/test.sh`. */
export function runPerpUpTests(ctx) {
  const log = freshLog(ctx, 'perpup-tests');
  const result = run('bash', [join(ctx.generation, 'sources/feed/test.sh')], {cwd: ctx.repo, env: ctx.env, log});
  return {result, log};
}

/** Step (e), third part: upstream's svm-runner suite against the candidate executables (`scripts/build-and-test.sh` step 3). */
export function suiteStep(ctx, expectedElfs, expectedSuites = null) {
  const script = readFileSync(join(ctx.checkout, 'scripts/build-and-test.sh'), 'utf8');
  const m = /cargo run --manifest-path svm-runner\/Cargo\.toml --release -- \\\n([\s\S]*?)\n\n/.exec(script);
  need(m, 'scripts/build-and-test.sh has no `cargo run ... -- <elfs>` step: the suite command cannot be followed');
  const elfs = m[1].split(/\s+/).filter(w => w.endsWith('.so'));
  need(elfs.length >= 4, `the suite command lists only ${elfs.length} executables`);
  const missing = elfs.filter(e => !existsSync(join(ctx.checkout, e)));
  need(missing.length === 0, `executables of the suite are missing: ${missing.join(', ')}`);
  const hashes = Object.fromEntries(elfs.map(e => [e, sha256Hex(readFileSync(join(ctx.checkout, e)))]));
  for (const [role, sha] of Object.entries(expectedElfs)) {
    const file = ctx.fileOfRole[role];
    const args = elfs.filter(e => e.split('/').pop() === file);
    need(args.length === 1, `the suite command names ${file} ${args.length} times, expected once`);
    need(hashes[args[0]] === sha, `${args[0]}, as the suite command passes it, is not the certified ${role} executable`);
  }
  const buildCheck = join(ctx.dir, 'upstream-build-check');
  mkdirSync(buildCheck, {recursive: true});
  for (const f of readdirSync(join(ctx.checkout, 'build'))) if (f.endsWith('.so') && !f.startsWith('perpup_')) copyFileSync(join(ctx.checkout, 'build', f), join(buildCheck, f));
  const log = freshLog(ctx, 'upstream-suite');
  const check = run('python3', ['-I', '-B', 'scripts/check_certified_artifacts.py', '--check-build-dir', buildCheck], {cwd: ctx.checkout, env: ctx.env, log});
  need(check.ok, `check_certified_artifacts.py --check-build-dir failed: ${check.tail.slice(-2000)}`, {evidence: [evidenceOf(ctx.dir, rel(ctx, log))]});
  const started = Date.now();
  const suite = run('cargo', ['run', '--manifest-path', 'svm-runner/Cargo.toml', '--release', '--locked', '--', ...elfs], {cwd: ctx.checkout, env: {...ctx.env, RUSTUP_TOOLCHAIN: ctx.rustToolchain}, log});
  const text = readFileSync(log, 'utf8');
  const suites = [...text.matchAll(/^\[PASS\] Suite (\w+)/gm)].map(m => m[1]);
  const passes = suites.length;
  const finished = /PASSED 100%/.test(text);
  const missingSuites = (expectedSuites ?? []).filter(id => !suites.includes(id));
  const details = {executables: hashes, passLines: passes, suites, finishedLine: finished, seconds: Math.round((Date.now() - started) / 1000)};
  const result = {details, evidence: [evidenceOf(ctx.dir, rel(ctx, log)), ...elfs.map(e => evidenceOf(ctx.dir, rel(ctx, join(ctx.checkout, e))))]};
  if (!suite.ok) throw new StepFailure(`the upstream suite failed (exit ${suite.code ?? suite.signal ?? suite.error}): ${suite.tail.slice(-2500)}`, result);
  if (missingSuites.length > 0) throw new StepFailure(`suites that passed at the previous pin did not pass or print: ${missingSuites.join(', ')}`, result);
  if (passes === 0 || !finished) throw new StepFailure(`the upstream suite exited 0 but printed ${passes} passed suites and ${finished ? 'its' : 'no'} final PASSED 100% line`, result);
  return result;
}
