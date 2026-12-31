// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The scheduler and the steps of build-lib.sh with a stub compiler, without Lean:
// node --test protocol/generations/g0004/schedule.test.mjs
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { problemOf, testsOf } from './harness/faults.mjs';
import { FAULTS } from './sources/testing/faults.mjs';

const scheduler = fileURLToPath(new URL('schedule.mjs', import.meta.url));
const library = fileURLToPath(new URL('build-lib.sh', import.meta.url));
const root = mkdtempSync(join(tmpdir(), 'schedule-'));
after(() => rmSync(root, { recursive: true, force: true }));

// Stands for `lean --deps-json`: one `import X` per line, and a head with anything else on such a line is refused.
const stub = join(root, 'lean');
writeFileSync(stub, `#!/usr/bin/env node
const read = file => {
  const lines = require('node:fs').readFileSync(file, 'utf8').split('\\n').filter(line => line.startsWith('import '));
  if (lines.some(line => !/^import [\\w.]+$/.test(line))) return { errors: ['refused head'] };
  return { errors: [], result: { imports: lines.map(line => ({ module: line.slice(7) })) } };
};
process.stdout.write(JSON.stringify({ imports: process.argv.slice(3).map(read) }));
`);
chmodSync(stub, 0o755);
const environment = stage => ({ ...process.env, PERPUP_STAGE: stage, PERPUP_LEAN_LIB: join(stage, 'none'), PERPUP_LEAN: stub, PERPUP_JOBS: '4', PERPUP_CACHE: '' });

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
      env: { ...environment(stage), ...env },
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

test('a head that Lean refuses and a plan that is not whole are refused before anything runs', () => {
  const head = project({ A: [], B: [] });
  writeFileSync(join(head.folder, 'A.lean'), 'import B import C\n');
  const refused = head.run();
  assert.equal(refused.status, 1);
  assert.match(refused.stderr, /cannot read the imports of .*A\.lean: refused head/);
  assert.deepEqual(refused.ran, []);
  for (const [spoil, message] of [
    [rows => [rows[0].replace(/\t[^\t]*$/, ''), rows[1]], /malformed plan row 1/],
    [rows => [rows[0], rows[1].replace(/^1/, 'much')], /malformed plan row 2/],
    [rows => [rows[0], rows[0]], /two jobs (are named|build) /],
  ]) {
    const made = project({ A: [], B: [] });
    const plan = join(made.folder, 'plan');
    writeFileSync(plan, `${spoil(readFileSync(plan, 'utf8').trim().split('\n')).join('\n')}\n`);
    const result = made.run();
    assert.equal(result.status, 1);
    assert.match(result.stderr, message);
    assert.deepEqual(result.ran, []);
  }
});

test('independent modules run at the same time', () => {
  const made = project({ A: [], B: [] });
  // Each waits for the other's mark, so one after the other they would fail.
  const meet = (own, other) => `touch '${made.folder}/${own}'; for i in $(seq 100); do [[ -e '${made.folder}/${other}' ]] && break; sleep 0.05; done; [[ -e '${made.folder}/${other}' ]]; echo done > '${made.stage}/${own}.olean'`;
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
  const only = name => `mkdir '${made.folder}/busy'; sleep 0.2; rmdir '${made.folder}/busy'; echo done > '${made.stage}/${name}.olean'`;
  writeFileSync(join(made.folder, 'plan'), ['A', 'B'].map(name => [900, made.stage, join(made.stage, `${name}.olean`), join(made.folder, `${name}.lean`), '', '', only(name)].join('\t')).join('\n'));
  const result = made.run({ PERPUP_MEMORY_MB: '500' });
  assert.equal(result.status, 0, result.stderr);
});

test('a job that waits for memory is not overtaken by shorter ones', () => {
  const made = project({ First: [], Large: [], Short: [] });
  const row = (name, cost) => [cost, made.stage, join(made.stage, `${name}.olean`), join(made.folder, `${name}.lean`), '', '',
    `echo ${name} >> '${made.folder}/ran'; sleep 0.2; echo done > '${made.stage}/${name}.olean'`].join('\t');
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

test('a job that ends well without an output, or with an empty one, fails the build', () => {
  for (const command of ['true', `: > "$PERPUP_STAGE/A.olean"`]) {
    const made = project({ A: [], B: ['A'] }, { commands: { A: command } });
    const result = made.run({ PERPUP_CACHE: join(made.folder, 'cache') });
    assert.equal(result.status, 1);
    assert.match(result.stderr, /FAILED A\.olean \(no output in .*A\.olean/);
    assert.deepEqual(result.ran, []);
  }
});

test('a result whose source changed while it was built is not stored, nor one built on it', () => {
  const made = project({ Base: [], Top: ['Base'] });
  const plan = join(made.folder, 'plan');
  const original = readFileSync(plan, 'utf8');
  writeFileSync(plan, original.replace(`echo Base >>`, `echo '-- edited' >> '${join(made.folder, 'Base.lean')}'; echo Base >>`));
  const env = { PERPUP_CACHE: join(made.folder, 'cache') };
  const first = made.run(env);
  assert.equal(first.status, 0, first.stderr);
  assert.match(first.stdout, /Base\.olean: its inputs changed during the run/);
  assert.match(first.stdout, /Top\.olean: its inputs changed during the run/);
  made.write('Base', []);
  writeFileSync(plan, original);
  assert.deepEqual(made.run(env).ran, ['Base', 'Top']);
  assert.deepEqual(made.run(env).ran, []);
  assert.deepEqual(readdirSync(env.PERPUP_CACHE).filter(name => name.startsWith('new-')), []);
});

const running = pid => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};
// A job whose compiler ignores TERM and outlives the shell that started it.
const stubborn = folder => `bash -c 'trap "" TERM; echo $$ > "${folder}/pid"; exec sleep 30' & wait`;
const waitFor = async condition => {
  for (let tries = 0; tries < 200 && !condition(); tries += 1) await new Promise(resolve => setTimeout(resolve, 25));
  assert.ok(condition());
};

test('after a failure no descendant of a job is left', () => {
  const made = project({ Broken: [], Slow: [] });
  const plan = join(made.folder, 'plan');
  const rows = readFileSync(plan, 'utf8').split('\n').map(line => {
    if (line.includes('Broken.lean')) return line.replace(/[^\t]*$/, `while [[ ! -s '${made.folder}/pid' ]]; do sleep 0.02; done; exit 3`);
    if (line.includes('Slow.lean')) return line.replace(/[^\t]*$/, stubborn(made.folder));
    return line;
  });
  writeFileSync(plan, rows.join('\n'));
  assert.equal(made.run().status, 1);
  assert.ok(!running(Number(readFileSync(join(made.folder, 'pid'), 'utf8'))));
});

for (const [how, start] of [
  ['the scheduler', made => spawn('node', [scheduler, join(made.folder, 'plan'), join(made.folder, 'logs')], { env: environment(made.stage) })],
  ['the shell of build.sh', made => spawn('bash', ['-c', `set -euo pipefail; source '${library}'; scheduled node '${scheduler}' '${join(made.folder, 'plan')}' '${join(made.folder, 'logs')}'; echo went-on`], { env: environment(made.stage) })],
]) {
  for (const signal of ['SIGTERM', 'SIGINT']) {
    test(`${signal} to ${how} stops every job and its descendants`, async () => {
      const made = project({ Slow: [] });
      const plan = join(made.folder, 'plan');
      writeFileSync(plan, readFileSync(plan, 'utf8').replace(/[^\t\n]*\n$/, `${stubborn(made.folder)}\n`));
      const child = start(made);
      let output = '';
      child.stdout.on('data', data => (output += data));
      const exit = new Promise(resolve => child.on('exit', code => resolve(code)));
      await waitFor(() => existsSync(join(made.folder, 'pid')) && readFileSync(join(made.folder, 'pid'), 'utf8').endsWith('\n'));
      child.kill(signal);
      assert.equal(await exit, signal === 'SIGINT' ? 130 : 143);
      assert.ok(!running(Number(readFileSync(join(made.folder, 'pid'), 'utf8'))));
      assert.doesNotMatch(output, /went-on/);
    });
  }
}

/** Runs a script with the functions of build-lib.sh in a fresh folder. */
function shell(script) {
  const folder = mkdtempSync(join(root, 'shell-'));
  const result = spawnSync('bash', ['-c', `set -euo pipefail; source '${library}'; run() { "$@"; }; staged='' compiled='' checked=''\n${script}`], { encoding: 'utf8', cwd: folder });
  return { ...result, folder };
}

const published = `mkdir -p from/faults out/faults; echo old > out/stale.so; echo old > out/faults/fault_old.so
for file in a.so a.log faults/fault_x.so; do echo new > from/$file; done`;

test('publish replaces the destination by exactly the expected files', () => {
  const result = shell(`${published}; publish from out a.so a.log faults/fault_x.so`);
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(readdirSync(join(result.folder, 'out'), { recursive: true }).sort(), ['a.log', 'a.so', 'faults', 'faults/fault_x.so']);
  assert.deepEqual(readdirSync(result.folder).sort(), ['from', 'out']);
});

test('publish leaves the destination alone when a file is missing, empty or unexpected', () => {
  for (const spoil of ['rm from/a.log', ': > from/a.so', 'rm from/faults/fault_x.so', 'echo x > from/extra.so']) {
    const result = shell(`${published}; ${spoil}; publish from out a.so a.log faults/fault_x.so`);
    assert.equal(result.status, 1, spoil);
    assert.ok(existsSync(join(result.folder, 'out/stale.so')), spoil);
    assert.ok(!existsSync(join(result.folder, 'out/a.so')), spoil);
  }
});

test('a fault list that fails or is empty stops the build', () => {
  assert.equal(shell(`echo 'console.log("a"); console.log("b")' > f.mjs; faults="$(fault_list f.mjs)"; [[ "$faults" == $'a\\nb' ]]`).status, 0);
  for (const source of ['', 'console.log("a"); process.exit(1)']) {
    const result = shell(`echo '${source}' > f.mjs; faults="$(fault_list f.mjs)"; echo went-on`);
    assert.equal(result.status, 1);
    assert.doesNotMatch(result.stdout, /went-on/);
  }
});

test('every fault names the tests that run it', () => {
  const named = testsOf(FAULTS);
  assert.deepEqual([...new Set([...named.values()].flat())].sort(), Object.keys(FAULTS).sort());
  for (const test of named.keys()) {
    const [suite, name] = test.split(':');
    // a suite is one file, a folder of modules, or both
    const tests = new URL('harness/tests/', import.meta.url);
    const files = readdirSync(tests, {recursive: true}).filter(file => file === `${suite}.rs` || file.startsWith(`${suite}/`) && file.endsWith('.rs'));
    const found = files.filter(file => readFileSync(new URL(file, tests), 'utf8').includes(`#[test]\nfn ${name}() {`));
    assert.equal(found.length, 1, test);
  }
  for (const without of [{}, { a: {} }, { a: { tests: [] } }, { a: { tests: ['no_suite'] } }]) assert.throws(() => testsOf(without));
});

test('a fault that its test does not load or catch, or loads without being named, is reported', () => {
  const passed = '[changed build] a\n[caught] a\ntest x ... [changed build] b\n[caught] b\nok\n\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured';
  const none = 'test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured';
  assert.equal(problemOf('s:x', ['a', 'b'], passed, 0), null);
  assert.match(problemOf('s:x', ['a', 'b', 'c'], passed, 0), /does not run c/);
  assert.match(problemOf('s:x', ['a'], passed, 0), /runs b, which/);
  // Loaded, as by a control case, is not caught.
  assert.match(problemOf('s:x', ['a', 'b'], passed.replace('[caught] b\n', ''), 0), /does not catch b/);
  assert.match(problemOf('s:x', ['a', 'b'], passed, 101), /did not run and pass/);
  assert.match(problemOf('s:x', [], none, 0), /did not run and pass/);
});

// The four folders of proofs as build.sh stages and plans them.
const inventory = `mkdir -p s/proofs s/register/proofs s/curve/proofs s/matcher/proofs stage
touch s/proofs/A.lean s/register/proofs/B.lean s/curve/proofs/C.lean s/matcher/proofs/M.lean
compiled=$'s/matcher/proofs/M.lean\\n'
checked=$'stage/A.lean\\nstage/B.lean\\nstage/C.lean\\n'`;
const staging = 'stage_proofs stage s/proofs/*.lean; stage_proofs stage s/register/proofs/*.lean s/curve/proofs/*.lean';

test('every proof file is planned by its own path', () => {
  const whole = shell(`${inventory}; ${staging}; check_inventory s stage`);
  assert.equal(whole.status, 0, whole.stderr);
  for (const added of ['s/matcher/proofs/New.lean', 's/matcher/proofs/A.lean', 's/curve/proofs/New.lean', 's/wrapper/proofs/A.lean']) {
    const result = shell(`${inventory}; ${staging}; mkdir -p $(dirname ${added}); touch ${added}; check_inventory s stage`);
    assert.equal(result.status, 1, added);
    assert.match(result.stderr, new RegExp(`does not check ${added}`));
  }
});

test('two proofs of one name are not staged over each other', () => {
  const result = shell(`${inventory}; touch s/curve/proofs/A.lean; ${staging}`);
  assert.equal(result.status, 1);
  assert.match(result.stderr, /s\/curve\/proofs\/A\.lean would overwrite stage\/A\.lean/);
});
