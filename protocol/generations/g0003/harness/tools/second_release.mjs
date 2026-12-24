#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The second release of the x1 suite: the Wrapper and the Verifier of the current sources with the
// identities and the policy values of ../second-release.json, a successor FEED in the Wrapper, and the
// Rust identities the harness compiles. The program sources are read and copied, never changed.
//
//   node tools/second_release.mjs ids                      writes fixtures/x1/x1_ids.rs
//   node tools/second_release.mjs build <built lean-svm>   writes .build/generations/g0003/x1/
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { decodeBase58, findProgramAddress } from '../../../../../client/lib/solana.mjs';
import { testPrograms } from '../../sources/feed/generate.mjs';
import { policyCommitment, values } from '../../sources/policy/commitment.mjs';
import { policy as policyOf } from '../../sources/policy/generate.mjs';
import { testSeed } from '../../sources/register/generate.mjs';
import { freezeSetting, identities as verifierIds, renderLean as verifierLean } from '../../sources/verifier/generate.mjs';
import { bundleCommitment, identities as wrapperIds, renderLean as wrapperLean } from '../../sources/wrapper/generate.mjs';
import { render as renderFirst } from '../../sources/wrapper/testing/generate.mjs';

const HARNESS = fileURLToPath(new URL('../', import.meta.url));
const SOURCES = fileURLToPath(new URL('../../sources/', import.meta.url));
const ROOT = fileURLToPath(new URL('../../../../../', import.meta.url));
export const CONFIG = join(HARNESS, 'second-release.json');
export const FIXTURE = join(HARNESS, 'fixtures/x1/x1_ids.rs');
export const OUTPUT = join(ROOT, 'protocol/.build/generations/g0003/x1');

/** Identities, policy source and commitment of the second release. */
export function release(config = JSON.parse(readFileSync(CONFIG, 'utf8'))) {
  let { source } = policyOf('draft');
  for (const [name, value] of Object.entries(config.policy)) {
    const line = new RegExp(`^(abbrev ${name} : UInt\\d+ := )\\d+$`, 'gm');
    if (source.match(line)?.length !== 1) throw new Error(`Policy.lean has no single constant ${name}`);
    source = source.replace(line, `$1${value}`);
  }
  const policy = policyCommitment(values(source));
  const programs = Object.fromEntries(Object.entries(config.programs).map(([name, label]) => [name, testSeed(label)]));
  const dex = testSeed(config.dex);
  const vault = Buffer.from(decodeBase58(findProgramAddress([Buffer.from('dvlt'), dex], programs.CORE_PROGRAM).address, 32));
  const wrapper = { ...wrapperIds('draft'), ...programs, DEX: dex, VAULT: vault, FEED_PROGRAM: testPrograms.SUCCESSOR_FEED };
  return { source, policy, wrapper, wrapperProgram: testSeed(config.wrapperProgram), commitment: bundleCommitment(wrapper, policy) };
}

const bytes = (key) => `[${Array.from(key).join(', ')}]`;

/** The identities of the graduation suite and, in the module `other`, what the second release has instead. */
export function renderRust(second = release()) {
  const keys = second.wrapper;
  const own = {
    WRAPPER: second.wrapperProgram, VERIFIER: keys.VERIFIER_PROGRAM, FEED: keys.FEED_PROGRAM, VAULT: keys.VAULT, PRE_STATE: keys.DEX,
    CORE: keys.CORE_PROGRAM, ADAPTER: keys.ADAPTER_PROGRAM, MATCHER: keys.MATCHER_PROGRAM, POLICY: second.policy, COMMITMENT: second.commitment,
  };
  const first = renderFirst().replace('sources/wrapper/testing/generate.mjs', 'harness/tools/second_release.mjs');
  return `${first}pub mod other {\n${Object.entries(own).map(([name, key]) => `    pub const ${name}: [u8; 32] = ${bytes(key)};\n`).join('')}}\n`;
}

/** The modules of a program in an order in which each one follows what it imports. */
export function moduleOrder(stage, root) {
  const order = [];
  const visit = (module) => {
    if (order.includes(module)) return;
    let text;
    try { text = readFileSync(join(stage, `${module.replaceAll('.', '/')}.lean`), 'utf8'); } catch (error) {
      if (error.code === 'ENOENT') return; // a module of the compiler
      throw error;
    }
    for (const [, dependency] of text.matchAll(/^(?:public )?import (?:all )?([\w.]+)/gm)) visit(dependency);
    order.push(module);
  };
  visit(root);
  return order;
}

function run(command, args, options) {
  const made = spawnSync(command, args, { encoding: 'utf8', maxBuffer: 1 << 26, ...options });
  if (made.status !== 0) throw new Error(`${command} ${args.join(' ')} failed\n${made.stdout ?? ''}${made.stderr ?? ''}${made.error ?? ''}`);
  return made.stdout;
}

/** The compiler and toolchain of the released programs. */
function checkPins(leanSvm) {
  const line = JSON.parse(readFileSync(join(ROOT, 'protocol/upstream-pins.json'), 'utf8')).released.g0003;
  if (run('git', ['-C', leanSvm, 'rev-parse', 'HEAD']).trim() !== line.leanSvm) throw new Error(`lean-svm is not at ${line.leanSvm}`);
  if (run('git', ['-C', leanSvm, 'status', '--porcelain']).trim() !== '') throw new Error('the lean-svm checkout is modified');
  if (!run('lean', ['--version']).includes(`commit ${line.toolchain.leanCommit},`)) throw new Error('wrong Lean toolchain');
}

function compile(leanSvm, name, ids, source) {
  const program = name[0].toUpperCase() + name.slice(1);
  const out = join(OUTPUT, name);
  const stage = join(out, 'stage');
  const folder = join(stage, 'PerpUpG0003', program);
  mkdirSync(folder, { recursive: true });
  const from = join(SOURCES, name, 'PerpUpG0003', program);
  for (const file of readdirSync(from).filter((f) => f.endsWith('.lean'))) copyFileSync(join(from, file), join(folder, file));
  writeFileSync(join(folder, 'Ids.lean'), ids);
  writeFileSync(join(stage, 'PerpUpG0003', 'Policy.lean'), source);
  const env = { ...process.env, LEAN_PATH: [join(leanSvm, '.lake/build/lib/lean'), stage].join(delimiter) };
  const main = `PerpUpG0003.${program}.Program`;
  for (const module of moduleOrder(stage, main)) {
    const path = module.replaceAll('.', '/');
    run('lean', ['--root=.', '-o', `${path}.olean`, `${path}.lean`], { cwd: stage, env });
  }
  const so = `perpup_${name}.so`;
  const log = run(join(leanSvm, '.lake/build/bin/lean-svm'), ['build', main, `PerpUpG0003.${program}.entrypoint`, '-o', join(out, so), '--certify'], { cwd: stage, env });
  writeFileSync(join(out, `perpup_${name}.log`), log);
  if (!log.includes('refinement   : CERTIFIED')) throw new Error(`${name}: not certified`);
  return `${createHash('sha256').update(readFileSync(join(out, so))).digest('hex')}  ${name}/${so}\n`;
}

export function build(leanSvm) {
  checkPins(leanSvm);
  const second = release();
  const verifier = verifierLean(verifierIds('draft', undefined, second.policy), freezeSetting('draft'));
  const digests = compile(leanSvm, 'verifier', verifier, second.source) + compile(leanSvm, 'wrapper', wrapperLean(second.wrapper, second.policy), second.source);
  writeFileSync(join(OUTPUT, 'programs.sha256'), digests);
  return digests;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [command, argument] = process.argv.slice(2);
  if (command === 'ids' && !argument) {
    mkdirSync(join(FIXTURE, '..'), { recursive: true });
    writeFileSync(FIXTURE, renderRust());
  } else if (command === 'build' && argument) {
    process.stdout.write(build(resolve(argument)));
  } else {
    console.error('usage: second_release.mjs ids | build <built lean-svm checkout>');
    process.exit(2);
  }
}
