// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Runs the tests that the faults of ../sources/testing/faults.mjs name, and no other. Each has to pass, and to load
// and catch exactly the faults that name it.
// Usage: node faults.mjs          runs them with run.sh
//        node faults.mjs --skip   lists the arguments that leave them out of a run of all suites
import { spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { FAULTS, FIXTURES } from '../sources/testing/faults.mjs';

/** Each test with its faults. A fault without a test is an error. */
export function testsOf(faults) {
  const tests = new Map();
  for (const [name, { tests: named }] of Object.entries(faults)) {
    if (!named?.length) throw new Error(`no test runs the fault ${name}`);
    for (const test of named) {
      if (!/^\w+:\w+$/.test(test)) throw new Error(`${name}: ${test} is not <suite>:<test>`);
      tests.set(test, [...tests.get(test) ?? [], name]);
    }
  }
  if (!tests.size) throw new Error('there is no fault');
  return tests;
}

/** What is wrong with a run of `test` that printed `output`: null if it passed, loaded exactly `faults` and caught each. */
export function problemOf(test, faults, output, status) {
  if (status !== 0 || !/^test result: ok\. 1 passed; 0 failed; 0 ignored/m.test(output)) return `${test} did not run and pass`;
  // `changed_build` of tests/graduation/world.rs prints this line for every build that it names.
  const loaded = new Set([...output.matchAll(/\[changed build\] (\w+)/g)].map(match => match[1]).filter(name => !(name in FIXTURES)));
  const missing = faults.filter(name => !loaded.has(name));
  if (missing.length) return `${test} does not run ${missing.join(', ')}`;
  const unnamed = [...loaded].filter(name => !faults.includes(name));
  if (unnamed.length) return `${test} runs ${unnamed.join(', ')}, which do not name it`;
  // `caught` prints this one after the expected refusal or amount. A test can load a build for a control case as well.
  const caught = new Set([...output.matchAll(/\[caught\] (\w+)/g)].map(match => match[1]));
  const missed = faults.filter(name => !caught.has(name));
  return missed.length ? `${test} does not catch ${missed.join(', ')}` : null;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const tests = testsOf(FAULTS);
  if (process.argv[2] === '--skip') {
    process.stdout.write(`${[...tests.keys()].map(test => `--skip ${test.split(':')[1]}`).join(' ')}\n`);
  } else {
    const problems = [];
    for (const [test, faults] of tests) {
      const [suite, name] = test.split(':');
      const run = spawnSync(fileURLToPath(new URL('run.sh', import.meta.url)), ['--test', suite, '--', '--exact', name, '--nocapture'],
        { encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit'], maxBuffer: 1 << 28 });
      process.stdout.write(run.stdout ?? '');
      const problem = problemOf(test, faults, run.stdout ?? '', run.status);
      if (problem) problems.push(problem);
      else console.log(`${test}: ${faults.join(', ')}`);
    }
    for (const problem of problems) console.error(problem);
    process.exitCode = problems.length ? 1 : 0;
  }
}
