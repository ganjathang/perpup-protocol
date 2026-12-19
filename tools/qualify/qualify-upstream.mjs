#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Upstream qualification: decides whether a commit of Percolator Lean may become the pin of a new generation.
 * A commit is qualified when the upstream build and proof replay pass, the four upstream programs certify, no ABI
 * PerpUp depends on drifted, PerpUp's programs rebuild and pass their LiteSVM tests with the commit's compiler, and no
 * measured compute cost grows past the tolerance against the previous pin. Details: tools/qualify/README.md.
 *
 * Usage: node tools/qualify/qualify-upstream.mjs [--commit <sha|ref>] [--baseline <pins path>] [--work <dir>]
 *          [--upstream-url <url>] [--lean-bin <dir>] [--cost-tolerance-pct <n>] [--allow-upstream-test-loss-pct <n>]
 *          [--accept-reviewed <digest>] [--seed-baseline <dir>] [--fresh] [--cold] [--stop-on-failure] [--out <file>]
 * Exit status: 0 qualified, 1 not qualified, 2 usage or infrastructure error.
 */
import {spawnSync} from 'node:child_process';
import {existsSync, mkdirSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import * as cargoLib from './lib/cargo-results.mjs';
import * as costsLib from './lib/costs.mjs';
import * as buildLib from './lib/build-steps.mjs';
import * as abiLib from './lib/lean-abi.mjs';
import * as manifestLib from './lib/manifest-diff.mjs';
import * as subjectLib from './lib/subject.mjs';
import {REQUIRED_STEPS, SCHEMA_VERSION, reportErrors, summaryTable, verdictOf} from './lib/report.mjs';
import {canonicalJson, evidenceOf, fileSha256, inputKey, listFiles, sha256Hex, stepStore} from './lib/run.mjs';
import {readPins as readPinsFile, pinAt} from '../../protocol/read-pin.mjs';

const {StepFailure, certifyStep, executablesOf, proofsStep, receiptProblems, runBuildSh, runPerpUpTests, suiteStep, upstreamTargets} = buildLib;
const {GENERATION, REPO_ROOT, UPSTREAM_URL, assertInside, assertNoLinks, buildEnv, checkOutputPath, checkWorkDir, ensureCheckout, prepareRepo, protectedHashes, readPins, resolveCommit, scrubDeep,
  seedWorkDir, treeProblems} = subjectLib;
const {judgeTests, parseCargoOutput} = cargoLib;
const {compareCosts, compareExecutables, parseMeasurements, parseSuiteCosts} = costsLib;
const {diffFacts, evaluateCatalog, extractFacts, moduleOf, usedByPerpUp} = abiLib;
const {diffManifests} = manifestLib;

const TOOL_VERSION = 2;
const USAGE = `Usage: node tools/qualify/qualify-upstream.mjs [--commit <sha|ref>] [--baseline <pins path>] [--work <dir>]
         [--upstream-url <url>] [--lean-bin <dir>] [--cost-tolerance-pct <n>] [--allow-upstream-test-loss-pct <n>]
         [--accept-reviewed <digest>] [--seed-baseline <dir>] [--fresh] [--cold] [--stop-on-failure] [--out <file>]
  --commit      upstream commit or branch to qualify (default: the head of main, resolved now)
  --baseline    dotted path of the previous pin in protocol/upstream-pins.json (default: next)
  --work        work directory outside the repository or below protocol/.build/ (default: protocol/.build/qualify)
  --lean-bin    directory with the pinned lean and lake binaries, put first on PATH
  --seed-baseline  an existing build directory of the previous pin to clone instead of building it cold
  --accept-reviewed  acknowledge the changed code reachable from the handlers PerpUp calls: the digest the abi step prints
  --cold        remove the build outputs of the candidate checkout and its packages first, so every proof is elaborated again
  --out         also write the report there (outside the repository and the work directory, or below protocol/.build/)`;

class InfrastructureError extends Error {}

function parseArgs(argv) {
  const opts = {commit: 'main', baseline: 'next', work: join(REPO_ROOT, 'protocol/.build/qualify'), url: UPSTREAM_URL, leanBin: null, tolerancePct: 1, testLossPct: 0, acceptReviewed: null, seed: null, fresh: false, cold: false, stop: false, out: null};
  const flags = {'--commit': 'commit', '--baseline': 'baseline', '--work': 'work', '--upstream-url': 'url', '--lean-bin': 'leanBin', '--cost-tolerance-pct': 'tolerancePct',
    '--allow-upstream-test-loss-pct': 'testLossPct', '--accept-reviewed': 'acceptReviewed', '--seed-baseline': 'seed', '--out': 'out'};
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === '--help' || a === '-h') return {help: true};
    if (a === '--fresh') opts.fresh = true;
    else if (a === '--cold') opts.cold = true;
    else if (a === '--stop-on-failure') opts.stop = true;
    else if (flags[a]) {
      const v = argv[i += 1];
      if (v === undefined) throw new Error(`${a} needs a value`);
      opts[flags[a]] = ['--cost-tolerance-pct', '--allow-upstream-test-loss-pct'].includes(a) ? Number(v) : v;
    } else throw new Error(`unknown argument ${a}`);
  }
  for (const k of ['tolerancePct', 'testLossPct']) if (!(opts[k] >= 0 && opts[k] <= 100)) throw new Error('percentages must be numbers from 0 to 100');
  return opts;
}

const log = text => process.stderr.write(`${text}\n`);
const blocked = (id, reason) => ({id, status: 'blocked', error: `blocked: ${reason}`, durationSeconds: 0, evidence: [], details: {}});
/** SHA-256 of the evidence lists of records: binds a dependent step's key to what its inputs actually produced. */
const digestOf = (...records) => sha256Hex(canonicalJson(records.map(r => r?.evidence ?? null)));
const scrubbed = record => scrubDeep(record);

/** Runs `fn` as the step `id` of a subject, reusing a stored passed record whose input key and evidence still hold. */
function execute(subject, id, inputs, fn, {fresh}) {
  const key = inputKey({step: id, tool: TOOL_VERSION, commit: subject.commit, ...inputs});
  if (!fresh) {
    const stored = subject.store.reuse(id, key);
    if (stored) { log(`  ${subject.role}/${id}: reused (same inputs, evidence intact)`); return {...stored, cached: true}; }
  }
  log(`  ${subject.role}/${id}: running`);
  const started = Date.now();
  let record;
  try {
    const out = fn();
    record = {id, status: 'passed', details: out.details ?? {}, evidence: out.evidence ?? []};
  } catch (error) {
    const failure = error instanceof StepFailure;
    record = {id, status: 'failed', error: String(error.message ?? error), details: failure ? error.details : {stack: String(error.stack ?? '').split('\n').slice(0, 4).join(' | ')}, evidence: failure ? error.evidence : []};
  }
  record.inputKey = key;
  record.durationSeconds = Math.round((Date.now() - started) / 100) / 10;
  record.finishedAt = new Date().toISOString();
  subject.store.save(id, scrubbed(record));
  log(`  ${subject.role}/${id}: ${record.status} in ${record.durationSeconds}s${record.error ? `: ${record.error.split('\n')[0].slice(0, 200)}` : ''}`);
  return record;
}

function writeResult(subject, id, value) {
  mkdirSync(join(subject.dir, 'results'), {recursive: true});
  writeFileSync(join(subject.dir, 'results', `${id}.json`), `${JSON.stringify(value, null, 2)}\n`);
  return evidenceOf(subject.dir, `results/${id}.json`);
}

function makeSubject(role, root, name, commit) {
  const dir = join(root, name);
  mkdirSync(dir, {recursive: true});
  assertInside(root, dir);
  assertNoLinks(dir);
  const checkout = join(dir, 'repo/protocol/.build/generations/curve-first-1/percolator-lean');
  return {role, dir, commit, checkout, store: stepStore(join(dir, 'steps'), dir), pins: null};
}

/** Fetch step: the clean checkout at the commit, and the pins its own files state. */
function fetchStep(subject, url) {
  ensureCheckout(url, subject.commit, subject.checkout);
  const pins = readPins(subject.checkout, subject.commit);
  const evidence = ['lake-manifest.json', 'lean-toolchain'].map(f => evidenceOf(subject.dir, `repo/protocol/.build/generations/curve-first-1/percolator-lean/${f}`));
  return {details: {commit: pins.commit, committedAt: pins.committedAt, leanSvm: pins.leanSvm, toolchain: pins.toolchain, packages: pins.packages}, evidence};
}

function contextOf(subject, snapshot, env, rustToolchain, targets, cold = false) {
  return {cold, dir: subject.dir, repo: snapshot.repo, work: snapshot.work, checkout: subject.checkout, generation: snapshot.generation, draftFile: snapshot.draftFile,
    pins: subject.pins, env, rustToolchain, fileOfRole: Object.fromEntries(targets.map(t => [t.role, t.file]))};
}

const readJsonl = path => readFileSync(path, 'utf8').split('\n').filter(l => l.trim() !== '').map(l => JSON.parse(l));

/**
 * Measurements of a finished build stage: the PERPUP lines of the PerpUp test log (read from the log itself, because with
 * `--nocapture` a line can follow the test's name on the same line and `feed-measurements.jsonl` keeps only whole lines),
 * the splitter observations and the sizing records.
 */
function measurementsOf(ctx) {
  const feed = readFileSync(join(ctx.dir, 'logs/perpup-tests.log'), 'utf8');
  const splitter = readJsonl(join(ctx.work, 'fee-splitter-crank.jsonl')).filter(r => Number.isFinite(r.cu))
    .map(r => `PERPUP_FEE_SPLITTER${r.observation === 'SPLIT' ? '' : `_${r.observation}`} ${JSON.stringify(r)}`).join('\n');
  return parseMeasurements(`${feed}\n${splitter}`, readJsonl(join(ctx.work, 'migration-sizing.jsonl')));
}

const suiteCostsOf = ctx => parseSuiteCosts(readFileSync(join(ctx.dir, 'logs/upstream-suite.log'), 'utf8'));
const GEN_WORK = 'repo/protocol/.build/generations/curve-first-1';

/**
 * The build stage of a subject: `build.sh --profile draft [--verify-upstream] --test` (build, certification of all seven
 * programs, upstream's cargo test suite, sizing, fee splitter) and then PerpUp's LiteSVM tests (`feed/test.sh`).
 * Returns the records of the steps `perpup-build` and `perpup-tests`.
 */
function buildStage(subject, ctx, {verifyUpstream, baselineTests, testLossPct}) {
  const {result, receipt} = runBuildSh(ctx, {verifyUpstream, withTests: true});
  const buildEvidence = [evidenceOf(ctx.dir, join('logs', 'build.log'))];
  if (!receipt) {
    return {build: {id: 'perpup-build', status: 'failed', error: `build.sh --profile draft did not finish (exit ${result.code ?? result.signal ?? result.error}): ${result.tail.slice(-3000)}`, details: {}, evidence: buildEvidence},
      tests: blocked('perpup-tests', 'the PerpUp build did not produce a receipt')};
  }
  const problems = receiptProblems(receipt, subject.pins, {verifyUpstream});
  const build = {id: 'perpup-build', details: {programs: executablesOf(receipt), configSha256: receipt.configSha256, upstreamProofs: receipt.upstreamProofs?.status, proofCoverageComplete: receipt.proofCoverage?.complete ?? null,
    compiler: receipt.leanSvm, rust: receipt.rust}, evidence: [evidenceOf(ctx.dir, `${GEN_WORK}/build-receipt.json`), ...buildEvidence]};
  if (problems.length > 0) Object.assign(build, {status: 'failed', error: `the build receipt is not complete: ${problems.join('; ')}`});
  else build.status = 'passed';

  const cargo = parseCargoOutput(readFileSync(join(ctx.dir, 'logs/build.log'), 'utf8'));
  const perpup = runPerpUpTests(ctx);
  const feed = parseCargoOutput(readFileSync(join(ctx.dir, 'logs/perpup-tests.log'), 'utf8'));
  const parsedEvidence = writeResult(subject, 'tests', {cargo, feed});
  const testProblems = [];
  if (!result.ok) testProblems.push(`build.sh exited ${result.code ?? result.signal ?? result.error} after writing its receipt: ${result.tail.slice(-1500)}`);
  if (!perpup.result.ok) testProblems.push(`feed/test.sh exited ${perpup.result.code ?? perpup.result.signal ?? perpup.result.error}: ${perpup.result.tail.slice(-1500)}`);
  testProblems.push(...judgeTests(cargo, baselineTests?.cargo ?? null, {allowedLossPct: testLossPct}).map(p => `cargo test suite: ${p}`));
  testProblems.push(...judgeTests(feed, baselineTests?.feed ?? null, {allowedLossPct: 0}).map(p => `PerpUp LiteSVM tests: ${p}`));
  const measureFiles = ['feed-measurements.jsonl', 'fee-splitter-crank.jsonl', 'migration-sizing.jsonl'].filter(f => existsSync(join(ctx.work, f)));
  const evidence = [parsedEvidence, ...measureFiles.map(f => evidenceOf(ctx.dir, `${GEN_WORK}/${f}`)), evidenceOf(ctx.dir, 'logs/perpup-tests.log'), ...buildEvidence];
  const tests = {id: 'perpup-tests', details: {cargo: {passed: cargo.passed, failed: cargo.failed, ignored: cargo.ignored, invocations: cargo.results.length},
    perpupLiteSvm: {passed: feed.passed, failed: feed.failed, ignored: feed.ignored, invocations: feed.results.length}, measurementFiles: measureFiles}, evidence};
  if (testProblems.length > 0) Object.assign(tests, {status: 'failed', error: testProblems.join(' | ')});
  else tests.status = 'passed';
  return {build, tests};
}

const loadTests = subject => { try { return JSON.parse(readFileSync(join(subject.dir, 'results/tests.json'), 'utf8')); } catch { return null; } };

function stageRecords(subject, key, produce, opts) {
  const ids = ['perpup-build', 'perpup-tests'];
  if (!opts.fresh) {
    const stored = ids.map(id => subject.store.reuse(id, key));
    if (stored.every(Boolean)) { log(`  ${subject.role}/build stage: reused (same inputs, evidence intact)`); return Object.fromEntries(stored.map(r => [r.id, {...r, cached: true}])); }
  }
  log(`  ${subject.role}/build stage: running (build.sh, cargo tests, PerpUp LiteSVM tests)`);
  const started = Date.now();
  const {build, tests} = produce();
  const seconds = Math.round((Date.now() - started) / 100) / 10;
  const out = {};
  for (const record of [build, tests]) {
    const done = {...record, inputKey: key, durationSeconds: record.durationSeconds ?? seconds, finishedAt: new Date().toISOString()};
    subject.store.save(done.id, scrubbed(done));
    out[done.id] = done;
    log(`  ${subject.role}/${done.id}: ${done.status}${done.error ? `: ${done.error.split('\n')[0].slice(0, 200)}` : ''}`);
  }
  return out;
}

const ABI_CATALOG = new URL('./abi-catalog.json', import.meta.url);

function readAbiFiles(checkout) {
  const out = {};
  for (const f of listFiles(join(checkout, 'Percolator'), new Set(['Verify']))) {
    const path = `Percolator/${f}`;
    if (moduleOf(path)) out[path] = readFileSync(join(checkout, path), 'utf8');
  }
  return out;
}

function perpupLeanSources() {
  const base = join(REPO_ROOT, GENERATION, 'sources');
  return Object.fromEntries(listFiles(base).filter(f => f.endsWith('.lean')).map(f => [`${GENERATION}/sources/${f}`, readFileSync(join(base, f), 'utf8')]));
}

function abiStep(candidate, baseline, acceptReviewed) {
  const before = extractFacts(readAbiFiles(baseline.checkout));
  const after = extractFacts(readAbiFiles(candidate.checkout));
  const catalog = JSON.parse(readFileSync(ABI_CATALOG, 'utf8')).entries;
  const changes = diffFacts(before, after);
  const used = usedByPerpUp(before, perpupLeanSources());
  const result = evaluateCatalog(catalog, before, after, used);
  const otherChanges = changes.filter(c => !result.touched.some(t => t.key === c.key));
  const summary = {factsBefore: before.size, factsAfter: after.size, changed: changes.length, touchingPerpUp: result.touched.length, breaking: result.breaking.length, review: result.review.length,
    catalogEntries: catalog.length, autoDetectedUses: Object.keys(used).length};
  const evidence = [writeResult(candidate, 'abi', {summary, ...result, otherChanges})];
  const reviewDigest = result.review.length === 0 ? null : sha256Hex(canonicalJson(result.review.map(r => [r.id, r.before, r.after])));
  const details = {summary, breaking: result.breaking, review: result.review, reviewDigest, acceptedReview: reviewDigest !== null && reviewDigest === acceptReviewed,
    catalogErrors: result.catalogErrors, otherChanges: otherChanges.slice(0, 60)};
  if (result.catalogErrors.length > 0) throw new StepFailure(`the ABI dependency catalog does not hold at the previous pin: ${result.catalogErrors.map(e => `${e.id} (${e.key} is ${e.atBaseline}, expected ${e.expected})`).join('; ')}`, {details, evidence});
  if (result.breaking.length > 0) throw new StepFailure(`${result.breaking.length} ABI item(s) PerpUp depends on changed: ${result.breaking.map(b => `${b.id}: ${b.before} -> ${b.after}`).join('; ')}`, {details, evidence});
  if (result.review.length > 0 && !details.acceptedReview) {
    throw new StepFailure(`code reachable from ${result.review.length} handler(s) PerpUp calls changed (${result.review.map(r => r.id).join(', ')}): read the changes, then rerun with --accept-reviewed ${reviewDigest}`, {details, evidence});
  }
  return {details, evidence};
}

function manifestStep(candidate, baseline) {
  const diff = diffManifests({toolchain: baseline.pins.toolchain, packages: baseline.pins.packages}, {toolchain: candidate.pins.toolchain, packages: candidate.pins.packages});
  return {details: diff, evidence: [writeResult(candidate, 'manifest', diff)]};
}


function costsStep(candidate, candidateCtx, baselineCtx, tolerancePct) {
  const comparison = compareCosts(new Map([...measurementsOf(baselineCtx), ...suiteCostsOf(baselineCtx)]), new Map([...measurementsOf(candidateCtx), ...suiteCostsOf(candidateCtx)]), {tolerancePct});
  const evidence = [writeResult(candidate, 'costs', comparison)];
  const details = {tolerancePct, compared: comparison.rows.length, increases: comparison.increases, missingRequired: comparison.missingRequired, missingFamilies: comparison.missingFamilies,
    vanished: comparison.vanished, failures: comparison.failures, unchangedOrLower: comparison.rows.filter(r => ['same', 'decrease'].includes(r.status)).length};
  if (!comparison.ok) {
    const why = [...comparison.failures.map(f => (f.status === 'missing' ? `${f.key}: ${f.baseline} CU at the previous pin, absent now` : `${f.key}: ${f.baseline} -> ${f.candidate} CU (${f.percent ?? '?'}%)`)),
      ...comparison.missingRequired.map(m => `required cost ${m.key} missing (baseline ${m.inBaseline}, candidate ${m.inCandidate})`),
      ...comparison.missingFamilies.map(m => `no ${m.family} figures in the ${m.side}`)];
    throw new StepFailure(`compute cost comparison failed: ${why.join('; ')}`, {details, evidence});
  }
  return {details, evidence};
}

/** The executable `name` on the PATH of `env`, as `{version, sha256}` of the resolved binary. */
function identify(name, versionArgs, env) {
  for (const dir of String(env.PATH ?? '').split(':').filter(Boolean)) {
    const path = join(dir, name);
    if (!existsSync(path)) continue;
    const r = spawnSync(path, versionArgs, {env, encoding: 'utf8'});
    if (r.error || r.status !== 0) return null;
    return {version: `${r.stdout}${r.stderr}`.trim().split('\n')[0], sha256: fileSha256(realpathSync(path))};
  }
  return null;
}

/** Identities of the tools the build uses (resolved binaries and their digests), so a cached step is not reused after a tool changed under it. */
function toolIdentities(env, rustToolchain) {
  const rust = name => {
    const which = spawnSync('rustup', ['which', '--toolchain', rustToolchain, name], {env, encoding: 'utf8'});
    if (which.status !== 0) return null;
    const path = which.stdout.trim();
    const v = spawnSync(path, ['--version'], {env, encoding: 'utf8'});
    return v.status === 0 ? {version: v.stdout.trim(), sha256: fileSha256(realpathSync(path))} : null;
  };
  const tools = {lean: identify('lean', ['--version'], env), lake: identify('lake', ['--version'], env), python3: identify('python3', ['--version'], env), git: identify('git', ['--version'], env),
    node: {version: process.version, sha256: fileSha256(realpathSync(process.execPath))}, rustc: rust('rustc'), cargo: rust('cargo')};
  const missing = Object.entries(tools).filter(([, v]) => v === null).map(([k]) => k);
  if (missing.length > 0) throw new InfrastructureError(`required tools not found or not runnable: ${missing.join(', ')} (put lean and lake on PATH or pass --lean-bin; install the Rust toolchain ${rustToolchain})`);
  return tools;
}

/** SHA-256 of the whole qualification implementation (every non-test module and the catalog): any change to it changes every step key. */
export function toolFingerprint(dir = fileURLToPath(new URL('.', import.meta.url))) {
  const files = listFiles(dir).filter(f => /\.(mjs|json)$/.test(f) && !f.endsWith('.test.mjs'));
  return sha256Hex(files.map(f => `${f}\0${fileSha256(join(dir, f))}`).join('\n'));
}

async function runAll(session) {
  const {opts, steps, candidate, baseline, env} = session;
  const note = rec => { steps.set(rec.id, rec); return rec; };
  const pinsFile = readPinsFile();
  const baselineLeanSvm = pinAt(`${opts.baseline}.leanSvm`, pinsFile);
  if (opts.seed && seedWorkDir(resolve(opts.seed), join(baseline.dir, GEN_WORK))) log('baseline: seeded from an existing build directory');

  const baseFetch = execute(baseline, 'fetch', {implementation: toolFingerprint(), url: opts.url}, () => fetchStep(baseline, opts.url), opts);
  if (baseFetch.status !== 'passed') throw new InfrastructureError(`the previous pin could not be fetched: ${baseFetch.error}`);
  baseline.pins = readPins(baseline.checkout, baseline.commit);
  if (baseline.pins.leanSvm !== baselineLeanSvm) throw new InfrastructureError('the baseline checkout and the pins file disagree about lean-svm');
  const baseTree = treeProblems(baseline.checkout, baseline.commit);
  if (baseTree.length > 0) throw new InfrastructureError(`the previous pin's checkout is not clean: ${baseTree.join('; ')}`);

  const candFetch = note(execute(candidate, 'fetch', {implementation: toolFingerprint(), url: opts.url}, () => fetchStep(candidate, opts.url), opts));
  if (candFetch.status !== 'passed') return;
  candidate.pins = readPins(candidate.checkout, candidate.commit);
  const candTree = treeProblems(candidate.checkout, candidate.commit);
  if (candTree.length > 0) { note({...candFetch, status: 'failed', error: `the candidate checkout is not clean: ${candTree.join('; ')}`}); return; }

  const rustToolchain = /channel = "(.*)"/.exec(readFileSync(join(REPO_ROOT, 'protocol/generations/rust-toolchain.toml'), 'utf8'))?.[1];
  const buildSh = readFileSync(join(REPO_ROOT, GENERATION, 'build.sh'), 'utf8');
  const targets = upstreamTargets(buildSh);
  const snapshots = {baseline: prepareRepo(baseline.dir, baseline.pins), candidate: prepareRepo(candidate.dir, candidate.pins)};
  if (snapshots.baseline.inputsSha256 !== snapshots.candidate.inputsSha256) throw new InfrastructureError('the PerpUp inputs of the two snapshots differ');
  session.inputsSha256 = snapshots.candidate.inputsSha256;
  const bctx = contextOf(baseline, snapshots.baseline, env, rustToolchain, targets);
  const cctx = contextOf(candidate, snapshots.candidate, env, rustToolchain, targets, opts.cold);
  session.tools = toolIdentities(env, rustToolchain);
  const shared = {perpupInputs: session.inputsSha256, rust: rustToolchain, tools: session.tools, implementation: toolFingerprint()};
  const fetchDigest = digestOf(baseFetch, candFetch);

  note(execute(candidate, 'manifest', {implementation: shared.implementation, baseline: baseline.commit, baselineSvm: baseline.pins.leanSvm, fetch: fetchDigest}, () => manifestStep(candidate, baseline), opts));
  note(execute(candidate, 'abi', {implementation: shared.implementation, acceptReviewed: opts.acceptReviewed, baseline: baseline.commit, catalog: fileSha256(fileURLToPath(ABI_CATALOG)), perpupLean: sha256Hex(canonicalJson(perpupLeanSources())), fetch: fetchDigest},
    () => abiStep(candidate, baseline, opts.acceptReviewed), opts));

  const stop = () => opts.stop && [...steps.values()].some(s => s.status !== 'passed');
  const baseCertify = execute(baseline, 'certify', {...shared, fetch: digestOf(baseFetch)}, () => certifyStep(bctx), opts);
  if (baseCertify.status !== 'passed') throw new InfrastructureError(`the previous pin's upstream programs do not certify: ${baseCertify.error}`);
  if (!stop()) note(execute(candidate, 'upstream-proofs', {...shared, cold: opts.cold, fetch: digestOf(candFetch)}, () => proofsStep(cctx), opts));
  const certify = !stop() ? note(execute(candidate, 'certify', {...shared, fetch: digestOf(candFetch)}, () => certifyStep(cctx), opts)) : null;

  const baseKey = inputKey({...shared, commit: baseline.commit, stage: 'baseline', fetch: digestOf(baseFetch), certify: digestOf(baseCertify)});
  const baseStage = stageRecords(baseline, baseKey, () => buildStage(baseline, bctx, {verifyUpstream: false, baselineTests: null, testLossPct: 0}), opts);
  if (baseStage['perpup-build'].status !== 'passed' || baseStage['perpup-tests'].status !== 'passed') {
    throw new InfrastructureError(`the previous pin does not build and test cleanly with the current PerpUp sources: ${baseStage['perpup-build'].error ?? baseStage['perpup-tests'].error}`);
  }
  const sha = rec => Object.fromEntries(Object.entries(rec.details.programs).map(([r, p]) => [r, p.sha256]));
  const baseSuite = execute(baseline, 'upstream-suite', {...shared, stage: digestOf(...Object.values(baseStage)), certify: digestOf(baseCertify)}, () => suiteStep(bctx, sha(baseCertify)), opts);
  if (baseSuite.status !== 'passed') throw new InfrastructureError(`the previous pin's upstream suite failed: ${baseSuite.error}`);
  session.baseStage = baseStage; session.baseCertify = baseCertify; session.certify = certify;
  if (stop()) return;

  const candKey = inputKey({...shared, commit: candidate.commit, stage: 'candidate', testLossPct: opts.testLossPct, fetch: digestOf(candFetch), baselineStage: digestOf(...Object.values(baseStage))});
  const candStage = stageRecords(candidate, candKey, () => buildStage(candidate, cctx, {verifyUpstream: true, baselineTests: loadTests(baseline), testLossPct: opts.testLossPct}), opts);
  session.candStage = candStage;
  for (const rec of Object.values(candStage)) note(rec);
  if (certify?.status === 'passed' && candStage['perpup-tests'].status !== 'blocked' && existsSync(join(candidate.checkout, 'build'))) {
    note(execute(candidate, 'upstream-suite', {...shared, stage: digestOf(...Object.values(candStage)), certify: digestOf(certify), baselineSuite: digestOf(baseSuite)},
      () => suiteStep(cctx, sha(certify), baseSuite.details.suites), opts));
  } else note(blocked('upstream-suite', 'the certified executables or the build stage are missing'));
  const ok = id => steps.get(id)?.status === 'passed';
  if (ok('perpup-build') && ok('perpup-tests') && ok('upstream-suite')) {
    note(execute(candidate, 'costs', {...shared, tolerancePct: opts.tolerancePct, candidate: digestOf(...Object.values(candStage), steps.get('upstream-suite')),
      baseline: digestOf(...Object.values(baseStage), baseSuite)}, () => costsStep(candidate, cctx, bctx, opts.tolerancePct), opts));
  } else note(blocked('costs', 'a build, test or suite step did not pass'));
}

function executablesReport(session) {
  const {baseCertify, certify, baseStage, candStage} = session;
  const programs = rec => rec?.details?.programs;
  return {
    upstream: programs(certify) && programs(baseCertify) ? compareExecutables(programs(baseCertify), programs(certify)) : null,
    perpup: programs(candStage?.['perpup-build']) && programs(baseStage?.['perpup-build']) ? compareExecutables(programs(baseStage['perpup-build']), programs(candStage['perpup-build'])) : null,
  };
}

/** Builds, verifies and writes the report. The protection checks run here, after every write the run made. */
function finish(session, infrastructureError) {
  const {candidate, baseline, steps, opts} = session;
  const note = rec => steps.set(rec.id, rec);
  for (const subject of [candidate, baseline]) {
    if (!subject.pins || !existsSync(subject.checkout)) continue;
    const problems = treeProblems(subject.checkout, subject.commit);
    if (problems.length > 0) {
      const fetched = steps.get('fetch') ?? {id: 'fetch', durationSeconds: 0, evidence: [], details: {}};
      if (subject === candidate) note({...fetched, status: 'failed', error: `the candidate checkout changed during the run: ${problems.join('; ')}`});
      else infrastructureError ??= `the previous pin's checkout changed during the run: ${problems.join('; ')}`;
    }
  }
  const protectedAfter = protectedHashes();
  const unchanged = canonicalJson(protectedAfter) === canonicalJson(session.protectedBefore);
  const t0 = Date.now();
  mkdirSync(candidate.dir, {recursive: true});
  const evidence = [writeResult(candidate, 'released-generation', {protectedFiles: protectedAfter, unchanged})];
  note({id: 'released-generation', status: unchanged ? 'passed' : 'failed', durationSeconds: Math.round((Date.now() - t0) / 100) / 10, evidence,
    details: {protectedFiles: Object.keys(protectedAfter).length, unchanged}, ...(unchanged ? {} : {error: 'a file of the released generation or the PerpUp build inputs changed during the run'})});
  const ordered = REQUIRED_STEPS.map(({id, item, title}) => {
    const r = steps.get(id) ?? blocked(id, 'an earlier step stopped the run');
    return {id, item, title, status: r.status, cached: r.cached === true, durationSeconds: r.durationSeconds ?? 0, ...(r.error ? {error: r.error} : {}), evidence: r.evidence ?? [], details: r.details ?? {}};
  });
  const pins = candidate.pins ?? {};
  const report = {
    schemaVersion: SCHEMA_VERSION, tool: {name: 'qualify-upstream', version: TOOL_VERSION}, startedAt: session.started.toISOString(), finishedAt: new Date().toISOString(),
    candidate: {commit: candidate.commit, committedAt: pins.committedAt ?? null, leanSvm: pins.leanSvm ?? null, toolchain: pins.toolchain ?? null},
    baseline: {commit: baseline.commit, pinsPath: opts.baseline, leanSvm: baseline.pins?.leanSvm ?? null, toolchain: baseline.pins?.toolchain ?? null},
    inputs: {perpupInputsSha256: session.inputsSha256 ?? null, tools: session.tools ?? null}, costTolerancePct: opts.tolerancePct, allowedUpstreamTestLossPct: opts.testLossPct,
    ...(infrastructureError ? {infrastructureError} : {}), steps: ordered, executables: executablesReport(session), verdict: null,
  };
  report.verdict = verdictOf(report.steps);
  if (infrastructureError && report.verdict.qualified) report.verdict = {qualified: false, failingStep: null, reason: infrastructureError, errors: []};
  const problems = report.verdict.qualified ? reportErrors(report) : reportErrors({...report, verdict: verdictOf(report.steps)});
  if (problems.length > 0) throw new Error(`internal: invalid report: ${problems.join('; ')}`);
  const clean = scrubDeep(report);
  const text = `${JSON.stringify(clean, null, 2)}\n`;
  writeFileSync(join(candidate.dir, 'qualification.json'), text);
  if (opts.out) writeFileSync(resolve(opts.out), text);
  process.stdout.write(`${summaryTable(clean)}\n`);
  if (infrastructureError) log(`the run did not complete: ${scrubDeep(infrastructureError)}`);
  return infrastructureError ? 2 : report.verdict.qualified ? 0 : 1;
}

async function main(argv) {
  const opts = parseArgs(argv);
  if (opts.help) { process.stdout.write(`${USAGE}\n`); return 0; }
  const work = resolve(opts.work);
  checkWorkDir(work);
  if (opts.out) checkOutputPath(resolve(opts.out), work);
  const protectedBefore = protectedHashes();
  const pinsFile = readPinsFile();
  const baselineCommit = pinAt(`${opts.baseline}.percolatorLean`, pinsFile);
  const commit = resolveCommit(opts.url, opts.commit);
  log(`candidate ${commit}\nbaseline  ${baselineCommit} (${opts.baseline} of protocol/upstream-pins.json)`);
  mkdirSync(work, {recursive: true});
  const session = {opts, started: new Date(), steps: new Map(), protectedBefore, env: buildEnv(opts.leanBin ? resolve(opts.leanBin) : null),
    candidate: makeSubject('candidate', work, commit.slice(0, 12), commit), baseline: makeSubject('baseline', work, `baseline-${baselineCommit.slice(0, 12)}`, baselineCommit)};
  let infrastructureError = null;
  try { await runAll(session); } catch (error) { infrastructureError = String(error.message ?? error); }
  return finish(session, infrastructureError);
}

export {digestOf, execute, parseArgs};

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  main(process.argv.slice(2)).then(code => process.exit(code), error => { process.stderr.write(`qualify-upstream: ${error.message}\n${USAGE}\n`); process.exit(2); });
}
