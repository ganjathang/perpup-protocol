// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The scheduler with a stub compiler, without Lean: node --test protocol/generations/g0004/schedule.test.mjs
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';

const scheduler = fileURLToPath(new URL('schedule.mjs', import.meta.url));
const root = mkdtempSync(join(tmpdir(), 'schedule-'));
after(() => rmSync(root, { recursive: true, force: true }));

/** A folder with Lean sources, `{name: [imports]}`, and a plan that "compiles" each by copying it. */
function project(modules, { commands = {} } = {}) {
  const folder = mkdtempSync(join(root, 'case-'));
  const stage = join(folder, 'stage');
  const source = name => join(folder, `${name}.lean`);
  const write = (name, imports, body = '') => writeFileSync(source(name), `${imports.map(each => `import ${each}\n`).join('')}\n${body}`);
  for (const [name, imports] of Object.entries(modules)) write(name, imports);
  mkdirSync(stage);
  const plan = Object.keys(modules).map(name => {
    const output = join(stage, `${name}.olean`);
    const command = commands[name] ?? `cp '${source(name)}' '${output}'; echo ${name} >> '${folder}/ran'`;
    return [1, stage, output, source(name), '', '', command].join('\t');
  });
  writeFileSync(join(folder, 'plan'), `${plan.join('\n')}\n`);
  const run = (env = {}) => {
    rmSync(join(folder, 'ran'), { force: true });
    const result = spawnSync('node', [scheduler, join(folder, 'plan'), join(folder, 'logs')], {
      encoding: 'utf8',
      timeout: 30_000,
      env: { ...process.env, PERPUP_STAGE: stage, PERPUP_LEAN_LIB: join(folder, 'library'), PERPUP_JOBS: '4', PERPUP_CACHE: '', ...env },
    });
    const ran = existsSync(join(folder, 'ran')) ? readFileSync(join(folder, 'ran'), 'utf8').trim().split('\n') : [];
    return { ...result, ran };
  };
  return { folder, stage, write, run };
}

test('a module runs after everything it imports, whatever the order of the plan', () => {
  const result = project({ Top: ['Left', 'Right'], Left: ['Base'], Right: ['Base'], Base: [] }).run();
  assert.equal(result.status, 0, result.stderr);
  assert.equal(result.ran[0], 'Base');
  assert.equal(result.ran[3], 'Top');
});

test('imports in comments do not count', () => {
  const made = project({ A: [] });
  made.write('A', [], '');
  writeFileSync(join(made.folder, 'A.lean'), '/- outer /- inner -/\nimport Nowhere -/\n-- import Nowhere\ndef x := 1\nimport Nowhere\n');
  assert.equal(made.run().status, 0);
});

test('independent modules run at the same time', () => {
  const made = project({ A: [], B: [] });
  // Each waits for the other's mark, so one after the other they would fail.
  const meet = (own, other) => `touch '${made.folder}/${own}'; for i in $(seq 100); do [[ -e '${made.folder}/${other}' ]] && break; sleep 0.05; done; [[ -e '${made.folder}/${other}' ]]; touch '${made.stage}/${own}.olean'`;
  const plan = ['A', 'B'].map((name, index) => [1, made.stage, join(made.stage, `${name}.olean`), join(made.folder, `${name}.lean`), '', '', meet(name, ['B', 'A'][index])].join('\t'));
  writeFileSync(join(made.folder, 'plan'), plan.join('\n'));
  assert.equal(made.run().status, 0);
});

test('a cycle and a missing import are refused before anything runs', () => {
  const cycle = project({ A: ['B'], B: ['A'], C: [] }).run();
  assert.equal(cycle.status, 1);
  assert.match(cycle.stderr, /import cycle: .*A\.olean.*B\.olean/);
  assert.deepEqual(cycle.ran, []);
  const missing = project({ A: ['Nowhere'], B: [] }).run();
  assert.equal(missing.status, 1);
  assert.match(missing.stderr, /A\.olean imports Nowhere/);
  assert.deepEqual(missing.ran, []);
});

test('a failing module stops the build, is named with its output, and stops what else runs', () => {
  const made = project({ Base: [], Broken: ['Base'], Above: ['Broken'], Slow: [] });
  const plan = readFileSync(join(made.folder, 'plan'), 'utf8').split('\n').map(line => {
    if (line.includes('Broken.lean')) return line.replace(/[^\t]*$/, "sleep 0.3; echo 'type mismatch'; exit 3");
    if (line.includes('Slow.lean')) return line.replace(/[^\t]*$/, `sleep 20; touch '${made.folder}/slow-finished'`);
    return line;
  });
  writeFileSync(join(made.folder, 'plan'), plan.join('\n'));
  const began = Date.now();
  const result = made.run();
  assert.equal(result.status, 1);
  assert.match(result.stderr, /FAILED Broken\.olean \(3, [\d.]+ s\)\n.*\ntype mismatch/);
  assert.deepEqual(result.ran, ['Base']);
  assert.ok(Date.now() - began < 10_000, 'the slow job was stopped');
  assert.ok(!existsSync(join(made.folder, 'slow-finished')));
});

test('the memory budget holds back a job, and a job above it still runs alone', () => {
  const made = project({ A: [], B: [] });
  const only = name => `mkdir '${made.folder}/busy'; sleep 0.2; rmdir '${made.folder}/busy'; touch '${made.stage}/${name}.olean'`;
  writeFileSync(join(made.folder, 'plan'), ['A', 'B'].map(name => [900, made.stage, join(made.stage, `${name}.olean`), join(made.folder, `${name}.lean`), '', '', only(name)].join('\t')).join('\n'));
  const result = made.run({ PERPUP_MEMORY_MB: '500' });
  assert.equal(result.status, 0, result.stderr);
});

test('a job that waits for memory is not overtaken by shorter ones', () => {
  const made = project({ First: [], Large: [], Short: [] });
  const row = (name, cost) => [cost, made.stage, join(made.stage, `${name}.olean`), join(made.folder, `${name}.lean`), '', '',
    `echo ${name} >> '${made.folder}/ran'; sleep 0.2; touch '${made.stage}/${name}.olean'`].join('\t');
  writeFileSync(join(made.folder, 'plan'), [row('First', '300 9'), row('Large', '500 5'), row('Short', '300 1')].join('\n'));
  assert.deepEqual(made.run({ PERPUP_MEMORY_MB: '700' }).ran, ['First', 'Large', 'Short']);
});

test('a job without output is named by the file it checks, and development mode keeps one result for each', () => {
  const made = project({ A: [], B: [] });
  const plan = ['A', 'B'].map(name => [1, made.stage, '', join(made.folder, `${name}.lean`), '', '', `echo ${name} >> '${made.folder}/ran'`].join('\t'));
  writeFileSync(join(made.folder, 'plan'), plan.join('\n'));
  const env = { PERPUP_CACHE: join(made.folder, 'cache') };
  const first = made.run(env);
  assert.match(first.stdout, /== check \.\.\/A\.lean /);
  assert.deepEqual(made.run(env).ran, []);
});

test('development mode repeats what changed and what imports it, directly or not, and nothing else', () => {
  const made = project({ Base: [], Middle: ['Base'], Top: ['Middle'], Apart: [] });
  const env = { PERPUP_CACHE: join(made.folder, 'cache'), PERPUP_CACHE_SALT: 'lean 1' };
  assert.equal(made.run(env).ran.length, 4);
  const second = made.run(env);
  assert.deepEqual(second.ran, []);
  assert.match(second.stdout, /4 of 4 jobs taken from stored results/);
  made.write('Apart', [], 'def changed := 1\n');
  assert.deepEqual(made.run(env).ran, ['Apart']);
  made.write('Base', [], 'def changed := 1\n');
  assert.deepEqual(made.run(env).ran, ['Base', 'Middle', 'Top']);
  assert.match(readFileSync(join(made.stage, 'Base.olean'), 'utf8'), /changed/);
  assert.equal(made.run({ ...env, PERPUP_CACHE_SALT: 'lean 2' }).ran.length, 4);
});

test('without development mode everything runs every time', () => {
  const made = project({ A: [] });
  made.run();
  assert.deepEqual(made.run().ran, ['A']);
});

test('a failed job leaves no stored result', () => {
  const made = project({ A: [] }, { commands: { A: 'exit 1' } });
  const env = { PERPUP_CACHE: join(made.folder, 'cache') };
  assert.equal(made.run(env).status, 1);
  assert.equal(made.run(env).status, 1);
});
