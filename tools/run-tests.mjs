#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Runs every `*.test.mjs` of the repository with `node --test`, without git (works from a ZIP download) and on
 * Node.js 20 and later. Skips build output (`protocol/.build`), `node_modules` and `.git`.
 *
 * Usage: node tools/run-tests.mjs [extra node --test arguments]
 */
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {dirname, join, relative} from 'node:path';
import {fileURLToPath} from 'node:url';

const ROOT = fileURLToPath(new URL('../', import.meta.url));
const SKIP = new Set(['.git', 'node_modules', '.build']);

/** Every test file below `root`, as sorted relative paths. */
export function testFiles(root = ROOT) {
  const out = [];
  const walk = dir => {
    for (const e of readdirSync(dir, {withFileTypes: true})) {
      if (SKIP.has(e.name)) continue;
      const full = join(dir, e.name);
      if (e.isDirectory()) walk(full);
      else if (e.name.endsWith('.test.mjs')) out.push(relative(root, full));
    }
  };
  walk(root);
  return out.sort();
}

/**
 * How many tests a TAP report shows as run. A test file that registers no test, or whose tests a name filter all
 * excluded, appears as one entry named after the file; that entry and skipped tests do not count.
 */
export function countTestsRun(tap, files) {
  let ran = 0;
  for (const m of tap.matchAll(/^(?:not )?ok \d+ - (.*)$/gm)) {
    const description = m[1] ?? '';
    if (/ # SKIP\b/i.test(description)) continue;
    if (files.some(f => description === f || description.endsWith(`/${f}`))) continue;
    ran += 1;
  }
  return ran;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const extra = process.argv.slice(2);
  const files = testFiles();
  if (files.length === 0) { console.error('run-tests: found no test files; refusing to report success'); process.exit(1); }
  const tapFile = join(mkdtempSync(join(tmpdir(), 'perpup-tests-')), 'result.tap');
  // The TAP copy is only read to count the tests that ran; the spec output the caller sees is unchanged.
  const reporters = extra.some(a => a.startsWith('--test-reporter')) ? [] : ['--test-reporter=spec', '--test-reporter-destination=stdout', '--test-reporter=tap', `--test-reporter-destination=${tapFile}`];
  const r = spawnSync(process.execPath, ['--test', ...reporters, ...extra, ...files], {cwd: ROOT, stdio: 'inherit'});
  let ran = null;
  try { ran = countTestsRun(readFileSync(tapFile, 'utf8'), files); } catch { /* custom reporter: no count available */ }
  rmSync(dirname(tapFile), {recursive: true, force: true});
  if (ran === 0) { console.error('run-tests: ran no tests; refusing to report success'); process.exit(1); }
  process.exit(r.status ?? 1);
}
