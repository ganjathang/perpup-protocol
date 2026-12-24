#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Rebuilds the eight programs of the current release from public source and compares them byte for byte with Solana Devnet.
 * Sends no transaction and needs no key. Every PerpUp address and key compiled into the programs is read from the release
 * manifest; standard Solana programs, sysvars and mints are fixed in the sources.
 *
 *   node tools/verify/rebuild.mjs build <new folder outside the repository> [--url <rpc>] [--offline]
 *   node tools/verify/rebuild.mjs compare <folder with the eight .so files> [--url <rpc>] [--offline]
 *
 * `build` checks the pins and that the program sources are those of the release commit, takes the pinned Lean toolchain
 * from PATH or downloads it (SHA-256 checked), fetches Percolator Lean and lean-svm at the pins, compiles Core, Matcher and
 * Oracle Adapter from the unmodified upstream source and the five PerpUp programs with `--certify`, then compares.
 * `--offline` leaves out the chain. Exit status 0 when every program matches.
 */
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {closeSync, copyFileSync, existsSync, mkdirSync, openSync, readFileSync, readdirSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {delimiter, join, relative, resolve, sep} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {parseArgs} from 'node:util';
import {Connection, decodeBase58, findProgramAddress} from '../../client/lib/solana.mjs';
import {LOADER, decodeProgramData, programDataAddress} from '../../client/lib/perpup.mjs';

const ROOT = fileURLToPath(new URL('../../', import.meta.url));
export const MANIFEST = 'protocol/devnet/releases/2026-12-24-g0003-devnet.json';
export const SOURCES = 'protocol/generations/g0003/sources';
const DEFAULT_URL = 'https://api.devnet.solana.com';
const CERTIFIED = 'refinement   : CERTIFIED';

/** The five PerpUp programs in build order: Verifier and Wrapper read the Curve's build. */
export const OWN = ['register', 'feed', 'curve', 'verifier', 'wrapper'];
/** The three programs of Percolator Lean, under the module, entry point and file names of upstream. */
export const UPSTREAM = {
  core: {module: 'Percolator.Core.Dispatch', entry: 'Percolator.Core.entrypoint', file: 'percolator.so'},
  matcher: {module: 'Percolator.OracleAmmMatcher', entry: 'Percolator.OracleAmmMatcher.entrypoint', file: 'oracle_amm_matcher.so'},
  adapter: {module: 'Percolator.OracleAdapter', entry: 'Percolator.OracleAdapter.entrypoint', file: 'oracle_adapter.so'},
};
export const FILES = Object.fromEntries([...OWN.map(name => [name, `perpup_${name}.so`]), ...Object.entries(UPSTREAM).map(([name, {file}]) => [name, file])]);
/** Release archives of the Lean toolchain, by platform, with the digests published with the release. */
export const TOOLCHAINS = {
  'darwin-arm64': {asset: 'darwin_aarch64', sha256: '49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd'},
  'linux-x64': {asset: 'linux', sha256: '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'},
};

/** A release has exactly the eight programs of FILES, in every map that describes them. */
export function checkPrograms(manifest) {
  const wanted = Object.keys(FILES).sort().join();
  const maps = {programs: manifest.programs, programData: manifest.programData, sha256: manifest.sha256, elfBytes: manifest.verification?.elfBytes};
  for (const [name, map] of Object.entries(maps)) {
    if (Object.keys(map ?? {}).sort().join() !== wanted) throw new Error(`manifest: ${name} has to name exactly ${Object.keys(FILES).join(', ')}`);
  }
}

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const readJson = file => JSON.parse(readFileSync(file, 'utf8'));

/** The manifest names the same upstream revisions as the pins file. */
export function checkPins(manifest, pins) {
  const line = pins.released?.[manifest.upstream.pinsLine.split('.')[1]];
  const wanted = {percolatorLean: line?.percolatorLean, leanSvm: line?.leanSvm, leanCommit: line?.toolchain?.leanCommit};
  for (const [name, value] of Object.entries(wanted)) {
    if (!/^[0-9a-f]{40}$/.test(value ?? '') || value !== manifest.upstream[name]) throw new Error(`pin ${name}: the manifest and protocol/upstream-pins.json disagree`);
  }
  return {...wanted, lean: line.toolchain.lean};
}

/** The identity file of each program's generator. Devnet releases compile a minimum notice of 0, which the manifest does not list. */
export function buildInputs(manifest) {
  const {programs: p, genesisHash, quoteMint, sourceQuoteMint, treasuryOwner, dex, registerManifest: record} = manifest;
  checkPrograms(manifest);
  if (manifest.cluster !== 'devnet') throw new Error('only a Devnet release can be rebuilt with this script');
  const vault = findProgramAddress([Buffer.from('dvlt'), decodeBase58(dex, 32)], decodeBase58(p.core, 32)).address;
  if (vault !== manifest.dexVault) throw new Error('the DEX vault of the manifest is not the address Core derives');
  return {
    register: {genesisHash, bootstrapKey: manifest.bootstrapKey, curveProgram: p.curve, quoteMint, noticeMinSeconds: 0},
    feed: {publishers: [manifest.feedPublisher], genesisHash, quoteMint, predecessorFeed: record.feed.predecessorFeed, sourceIsLocal: false},
    curve: {genesisHash, registerProgram: p.register, quoteMint, sourceQuoteMint, treasuryOwner},
    verifier: {registerProgram: p.register, treasuryOwner, allowFreeze: record.collateral.dexAllowFreeze},
    wrapper: {curveProgram: p.curve, verifierProgram: p.verifier, feedProgram: p.feed, quoteMint, vault, dex, coreProgram: p.core,
      adapterProgram: p.adapter, matcherProgram: p.matcher, treasuryOwner},
  };
}

/** The sources' own generators compute the two commitments of the release; both have to be the manifest's. */
export async function checkCommitments(sources, inputs, expected) {
  const load = name => import(pathToFileURL(join(sources, name)).href);
  const [curve, wrapper, policy] = await Promise.all(['curve/generate.mjs', 'wrapper/generate.mjs', 'policy/generate.mjs'].map(load));
  const made = policy.policy('release', inputs.curve.treasuryOwner, curve.renderLean(curve.identities('release', inputs.curve)));
  const bundle = wrapper.bundleCommitment(wrapper.identities('release', inputs.wrapper), made.commitment);
  const got = {policy: made.commitment.toString('hex'), bundle: bundle.toString('hex')};
  for (const [name, value] of Object.entries(got)) if (value !== expected[name]) throw new Error(`the ${name} commitment of the sources differs from the manifest`);
  return got;
}

// Proofs, their checker in tools/, documentation and tests never enter a program and may change after a release.
const PROGRAM_SOURCES = [SOURCES, `:(exclude,glob)${SOURCES}/tools/**`, `:(exclude,glob)${SOURCES}/*/proofs/**`, `:(exclude,glob)${SOURCES}/**/*.md`, `:(exclude,glob)${SOURCES}/**/*.test.mjs`];

/** The program sources in the working tree are exactly those of the release commit. */
export function checkSources(root, commit, run = spawnSync) {
  const git = (...args) => run('git', ['-C', root, ...args], {encoding: 'utf8'});
  if (git('cat-file', '-e', `${commit}^{commit}`).status !== 0) throw new Error(`commit ${commit} is not in this checkout: clone the repository with its history`);
  const status = git('status', '--porcelain', '--untracked-files=all', '--', ...PROGRAM_SOURCES);
  if (git('diff', '--quiet', commit, '--', ...PROGRAM_SOURCES).status !== 0 || status.status !== 0 || status.stdout.trim() !== '') {
    throw new Error(`${SOURCES} differs from commit ${commit}`);
  }
}

/** A folder that does not exist yet or is empty, outside the repository (the program builds require that). */
export function newFolder(folder, root = ROOT) {
  const path = resolve(folder);
  const inside = relative(root, path);
  if (inside === '' || (!inside.startsWith(`..${sep}`) && inside !== '..')) throw new Error('the folder has to be outside the repository');
  if (existsSync(path) && readdirSync(path).length) throw new Error('the folder is not empty');
  mkdirSync(path, {recursive: true});
  return realpathSync(path);
}

/** Runs one step with its output in a log file and prints how long it took. */
function stepper(work, env, log) {
  mkdirSync(join(work, 'logs'), {recursive: true});
  return (label, command, args, {cwd = work, extra = {}} = {}) => {
    const file = join(work, 'logs', `${label}.log`);
    const out = openSync(file, 'w');
    const started = Date.now();
    const made = spawnSync(command, args, {cwd, env: {...env, ...extra}, stdio: ['ignore', out, out]});
    closeSync(out);
    if (made.status !== 0) throw new Error(`${label} failed, log: ${file}\n${readFileSync(file, 'utf8').split('\n').slice(-30).join('\n')}`);
    log(`${label.padEnd(28)}${String(Math.round((Date.now() - started) / 1000)).padStart(6)} s`);
  };
}

const leanIs = (env, commit) => spawnSync('lean', ['--version'], {env, encoding: 'utf8'}).stdout?.includes(`commit ${commit},`) === true;

/** The environment with the pinned toolchain on PATH: the one already there, else the checked release archive. */
function toolchain(work, pins, step, log) {
  if (leanIs(process.env, pins.leanCommit)) { log('Lean toolchain: the pinned one from PATH'); return process.env; }
  const platform = TOOLCHAINS[`${process.platform}-${process.arch}`];
  if (!platform) throw new Error(`no pinned Lean archive for ${process.platform}-${process.arch}: put Lean ${pins.lean} on PATH`);
  if (spawnSync('zstd', ['--version']).status !== 0) throw new Error(`zstd is needed to unpack the Lean archive: install it, or put Lean ${pins.lean} on PATH`);
  const name = `lean-${pins.lean}-${platform.asset}.tar.zst`;
  const archive = join(work, name);
  const home = join(work, 'toolchain');
  step('download-lean', 'curl', ['--retry', '3', '-fsSL', `https://github.com/leanprover/lean4/releases/download/v${pins.lean}/${name}`, '-o', archive]);
  if (sha256(readFileSync(archive)) !== platform.sha256) throw new Error(`${name} does not match its pinned SHA-256`);
  mkdirSync(home);
  step('unpack-lean', 'tar', ['--zstd', '-xf', archive, '--strip-components=1', '-C', home]);
  rmSync(archive);
  const env = {...process.env, PATH: `${join(home, 'bin')}${delimiter}${process.env.PATH}`};
  if (!leanIs(env, pins.leanCommit)) throw new Error('the downloaded toolchain is not the pinned Lean commit');
  return env;
}

export async function build(folder, {log = console.log} = {}) {
  const manifest = readJson(join(ROOT, MANIFEST));
  const pins = checkPins(manifest, readJson(join(ROOT, 'protocol/upstream-pins.json')));
  const inputs = buildInputs(manifest);
  checkSources(ROOT, manifest.sourceCommit);
  // The program builds record their digests with shasum, a Perl script that a minimal Linux does not have.
  if (spawnSync('shasum', ['--version']).status !== 0) throw new Error('shasum is needed by the program builds: install Perl\'s shasum and run again');
  const sources = join(ROOT, SOURCES);
  await checkCommitments(sources, inputs, manifest.build.commitments);
  const work = newFolder(folder);
  let step = stepper(work, process.env, log);
  const env = toolchain(work, pins, step, log);
  step = stepper(work, env, log);

  const upstream = join(work, 'percolator-lean');
  const svm = join(upstream, '.lake/packages/lean-svm');
  mkdirSync(upstream);
  step('git-init', 'git', ['init', '-q', upstream]);
  step('fetch-percolator-lean', 'git', ['-C', upstream, 'fetch', '-q', '--depth', '1', 'https://github.com/aeyakovenko/percolator-lean.git', pins.percolatorLean]);
  step('checkout-percolator-lean', 'git', ['-C', upstream, 'checkout', '-q', '--detach', 'FETCH_HEAD']);
  step('fetch-lean-svm', 'lake', ['env', 'true'], {cwd: upstream});
  const verify = label => step(label, 'bash', ['-c', 'set -euo pipefail; source "$1"; verify_checkout "$2" "$3" percolator-lean; verify_checkout "$4" "$5" lean-svm; verify_lake_packages "$2"',
    'verify', join(ROOT, 'protocol/generations/verify-checkout.sh'), upstream, pins.percolatorLean, svm, pins.leanSvm]);
  verify('verify-upstream-before');

  step('build-compiler', 'lake', ['build', 'lean-svm:lean-svm', 'LeanSVM', 'LeanSVM.Math'], {cwd: upstream});
  step('build-upstream-modules', 'lake', ['build', ...Object.values(UPSTREAM).map(t => t.module)], {cwd: upstream});
  const programs = join(work, 'programs');
  mkdirSync(programs);
  const certified = label => { if (!readFileSync(join(work, 'logs', `${label}.log`), 'utf8').includes(CERTIFIED)) throw new Error(`${label}: not certified`); };
  const compiler = join(svm, '.lake/build/bin/lean-svm');
  const leanPath = [join(upstream, '.lake/build/lib/lean'), join(svm, '.lake/build/lib/lean')].join(delimiter);
  for (const [name, {module, entry, file}] of Object.entries(UPSTREAM)) {
    step(`compile-${name}`, compiler, ['build', module, entry, '-o', join(programs, file), '--certify'], {cwd: upstream, extra: {LEAN_PATH: leanPath}});
    certified(`compile-${name}`);
  }

  mkdirSync(join(work, 'inputs'));
  for (const name of OWN) {
    const input = join(work, 'inputs', `${name}.json`);
    writeFileSync(input, `${JSON.stringify(inputs[name], null, 2)}\n`);
    const out = join(work, 'build', name);
    const curve = name === 'verifier' || name === 'wrapper' ? [join(work, 'build/curve')] : [];
    step(`compile-${name}`, 'bash', [join(sources, name, 'build.sh'), svm, out, 'release', input, ...curve]);
    certified(`compile-${name}`);
    copyFileSync(join(out, FILES[name]), join(programs, FILES[name]));
  }
  verify('verify-upstream-after');
  checkSources(ROOT, manifest.sourceCommit);
  writeFileSync(join(programs, 'SHA256SUMS'), Object.values(FILES).map(file => `${sha256(readFileSync(join(programs, file)))}  ${file}\n`).join(''));
  log(`programs written to ${programs}`);
  return programs;
}

/** The finalized program bytes on chain, checked to be executable and without an upgrade authority. */
async function onChain(connection, manifest) {
  if (await connection.getGenesisHash() !== manifest.genesisHash) throw new Error('the endpoint does not serve the cluster of the manifest');
  const names = Object.keys(FILES);
  const accounts = (await connection.getMultipleAccounts(names.map(name => manifest.programs[name]), 'finalized')).value;
  const addresses = names.map((name, i) => {
    const account = accounts[i];
    if (account?.owner !== LOADER || !account.executable) throw new Error(`${name}: no executable program of the upgradeable loader`);
    const address = programDataAddress(account.data);
    if (address !== manifest.programData[name]) throw new Error(`${name}: the program data address differs from the manifest`);
    return address;
  });
  const datas = (await connection.getMultipleAccounts(addresses, 'finalized')).value;
  return Object.fromEntries(names.map((name, i) => [name, decodeProgramData(datas[i].data)]));
}

/** One row per program: `manifest` and `chain` say whether the local file is the same, byte for byte and in length. */
export async function compare(folder, {manifest = readJson(join(ROOT, MANIFEST)), connection = null} = {}) {
  checkPrograms(manifest);
  const chain = connection ? await onChain(connection, manifest) : null;
  return Object.keys(FILES).map(name => {
    const file = join(folder, FILES[name]);
    const local = existsSync(file) ? readFileSync(file) : null;
    const row = {name, file: FILES[name], bytes: local?.length ?? 0, sha256: local ? sha256(local) : null,
      manifest: local !== null && sha256(local) === manifest.sha256[name] && local.length === manifest.verification.elfBytes[name], chain: null};
    if (chain) {
      const {authority, bytes} = chain[name];
      row.chain = local !== null && authority === null && bytes.equals(local);
    }
    return row;
  });
}

export function report(rows) {
  const word = value => (value === null ? 'not checked' : value ? 'match' : 'DIFFERS');
  const lines = rows.map(r => `${r.name.padEnd(9)}${String(r.bytes).padStart(8)}  ${(r.sha256 ?? 'missing').padEnd(64)}  manifest: ${word(r.manifest)}  chain: ${word(r.chain)}`);
  const matching = rows.filter(r => r.manifest && r.chain !== false).length;
  const where = rows.some(r => r.chain === null) ? 'the release manifest' : 'the release manifest and Solana Devnet';
  lines.push(matching === rows.length ? `all ${rows.length} programs match ${where}, byte for byte` : `${rows.length - matching} of ${rows.length} programs differ`);
  return {text: lines.join('\n'), ok: matching === rows.length};
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  try {
    const {values, positionals: [command, folder, ...rest]} = parseArgs({allowPositionals: true, options: {url: {type: 'string', default: DEFAULT_URL}, offline: {type: 'boolean', default: false}}});
    if (!['build', 'compare'].includes(command) || !folder || rest.length) {
      console.error('usage: rebuild.mjs build <new folder> [--url <rpc>] [--offline]\n       rebuild.mjs compare <folder> [--url <rpc>] [--offline]');
      process.exit(2);
    }
    console.log(`source commit ${readJson(join(ROOT, MANIFEST)).sourceCommit}, manifest ${MANIFEST}`);
    const programs = command === 'build' ? await build(folder) : resolve(folder);
    const connection = values.offline ? null : new Connection(values.url, {commitment: 'finalized'});
    const {text, ok} = report(await compare(programs, {connection}));
    console.log(text);
    process.exit(ok ? 0 : 1);
  } catch (error) { console.error(error.message); process.exit(1); }
}
