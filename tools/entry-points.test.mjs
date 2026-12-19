// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Every command line entry point must run when it is started through a symbolic link (a macOS temporary directory
 * under `/var`, a symlinked checkout), and must not run when its module is only imported. Node resolves symbolic
 * links for the main module, so comparing `import.meta.url` with the unresolved `process.argv[1]` makes a linked
 * start a silent no-op that exits 0, which a verification tool must never do.
 */
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, describe, it} from 'node:test';
import {fileURLToPath} from 'node:url';

const ROOT = fileURLToPath(new URL('../', import.meta.url));
const SCRATCH = mkdtempSync(join(realpathSync(tmpdir()), 'perpup-entry-'));
after(() => rmSync(SCRATCH, {recursive: true, force: true}));

const LINK = join(SCRATCH, 'linked-checkout');
symlinkSync(ROOT, LINK, 'dir');
const EMPTY_DIR = join(SCRATCH, 'empty');
mkdirSync(EMPTY_DIR);
const BAD_LEAN = join(SCRATCH, 'Bad.lean');
writeFileSync(BAD_LEAN, 'theorem t : True := sorry\n');

/** The one expression every entry point carries. Keep it identical everywhere; the drift test below enforces it. */
const CANONICAL = 'const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();';

/**
 * Entry point, a harmless invocation with a visible effect, and what that invocation must do. `run-tests.mjs` is
 * started with `--help`, which `node --test` answers with Node's own usage text without running any test (any
 * other invocation would run this file again and recurse).
 */
const ENTRY_POINTS = [
  {file: 'client/perpup.mjs', args: [], code: 2, out: /Standalone PerpUp/},
  {file: 'conformance/record/curve-first-1/spec-fixtures.mjs', args: ['--check'], code: 0, out: /specification fixtures up to date/},
  {file: 'protocol/devnet/generations/generation-manifest.mjs', args: [], code: 2, err: /Usage: node generation-manifest\.mjs/},
  {file: 'protocol/generations/curve-first-1/proof-coverage.mjs', args: [], code: 2, err: /Usage: node proof-coverage\.mjs/},
  {file: 'protocol/generations/curve-first-1/proof-source-audit.mjs', args: [BAD_LEAN], code: 1, err: /Bad\.lean:1:.*sorry/},
  {file: 'protocol/generations/curve-first-1/sources/fee-splitter/splitter-constants.mjs', args: [], code: 1, err: /Fee splitter constants: usage/},
  {file: 'protocol/generations/curve-first-1/sources/feed/feed-constants.mjs', args: [], code: 1, err: /FEED constants: usage/},
  {file: 'protocol/generations/curve-first-1/sources/launch/gen-terms.mjs', args: [], code: 2, err: /Usage: node gen-terms\.mjs/},
  {file: 'protocol/generations/validate.mjs', args: [], code: 2, err: /Usage: node protocol\/generations\/validate\.mjs/},
  {file: 'protocol/read-pin.mjs', args: [], code: 1, err: /Usage: read-pin\.mjs/},
  {file: 'rehearsal/draft-manifest.mjs', args: [], code: 0, out: /"id": "curve-first-1"/},
  {file: 'rehearsal/rehearse.mjs', args: ['--help'], code: 0, out: /Outsider rehearsal/},
  {file: 'tools/docs/gen-reference.mjs', args: ['--check'], code: 0, out: /up to date/},
  {file: 'tools/gate/gate.mjs', args: [EMPTY_DIR], code: 1, out: /gate: 0 files/, err: /examined no files/},
  {file: 'tools/qualify/qualify-upstream.mjs', args: ['--help'], code: 0, out: /Usage: node tools\/qualify\/qualify-upstream\.mjs/},
  {file: 'tools/run-tests.mjs', args: ['--help'], code: 0, out: /Usage: node/},
  {file: 'tools/spec/check-spec.mjs', args: [], code: 0, out: /spec ok: g0001/},
  {file: 'tools/spec/g1-pins.mjs', args: ['core'], code: 0, out: /^[a-f0-9]{64}\n$/},
  {file: 'tools/spec/render-spec.mjs', args: ['--check'], code: 0, out: /up to date/},
  {file: 'tools/verify/compare-build.mjs', args: [], code: 2, err: /Usage: node tools\/verify\/compare-build\.mjs/},
  {file: 'tools/verify/verify-devnet.mjs', args: ['--url', 'http://127.0.0.1:9'], code: 1, err: /./},
  {file: 'tools/verify/verify-g1-devnet.mjs', args: ['--url', 'http://127.0.0.1:9'], code: 1, err: /./},
];

const cleanEnv = () => {
  const env = {...process.env};
  delete env.NODE_TEST_CONTEXT;
  return env;
};

const node = (args, options = {}) => spawnSync(process.execPath, args, {cwd: ROOT, encoding: 'utf8', env: cleanEnv(), timeout: 120_000, ...options});

const assertOutcome = (result, expected, label) => {
  assert.equal(result.status, expected.code, `${label}: exit status (stdout: ${result.stdout}, stderr: ${result.stderr})`);
  if (expected.out) assert.match(result.stdout, expected.out, `${label}: stdout`);
  if (expected.err) assert.match(result.stderr, expected.err, `${label}: stderr`);
};

describe('entry points run when started directly and through a symbolic link', () => {
  for (const entry of ENTRY_POINTS) {
    it(entry.file, () => {
      assertOutcome(node([join(ROOT, entry.file), ...entry.args]), entry, 'direct');
      assertOutcome(node([join(LINK, entry.file), ...entry.args]), entry, 'through a symbolic link');
    });
  }
});

describe('the test runner refuses a vacuous pass', () => {
  const fakeRoot = join(SCRATCH, 'fake-root');
  mkdirSync(join(fakeRoot, 'tools'), {recursive: true});
  const runner = join(fakeRoot, 'tools', 'run-tests.mjs');
  writeFileSync(runner, readFileSync(join(ROOT, 'tools/run-tests.mjs'), 'utf8'));

  it('exits non-zero when it finds no test files', () => {
    const r = node([runner], {cwd: fakeRoot});
    assert.equal(r.status, 1);
    assert.match(r.stderr, /found no test files/);
  });

  it('exits non-zero when no test runs, and zero when a test passes', () => {
    writeFileSync(join(fakeRoot, 'one.test.mjs'), "import {it} from 'node:test';\nit('passes', () => {});\n");
    const filtered = node([runner, '--test-name-pattern=matches nothing'], {cwd: fakeRoot});
    assert.equal(filtered.status, 1, filtered.stdout);
    assert.match(filtered.stderr, /ran no tests/);
    const one = node([runner], {cwd: fakeRoot});
    assert.equal(one.status, 0, one.stdout + one.stderr);
  });
});

describe('entry points do not run when their module is only imported', () => {
  const importOnly = (file, prelude) => node(['--input-type=module', '-e', `${prelude}\nawait import(${JSON.stringify(join(ROOT, file))});`]);
  const variants = {
    'without process.argv[1]': '',
    'with an empty process.argv[1]': "process.argv[1] = '';",
    'with a process.argv[1] that does not exist': "process.argv[1] = '/nonexistent/perpup-entry.mjs';",
    'with another existing file as process.argv[1]': `process.argv[1] = ${JSON.stringify(join(ROOT, 'LICENSE'))};`,
  };
  for (const entry of ENTRY_POINTS) {
    it(entry.file, () => {
      for (const [name, prelude] of Object.entries(variants)) {
        const r = importOnly(entry.file, prelude);
        assert.equal(r.status, 0, `${name}: exit status (stderr: ${r.stderr})`);
        assert.equal(r.stdout, '', `${name}: stdout`);
        assert.equal(r.stderr, '', `${name}: stderr`);
      }
    });
  }
});

describe('the main-module expression', () => {
  const probe = join(SCRATCH, 'probe.mjs');
  writeFileSync(probe, `import {realpathSync} from 'node:fs';\nimport {fileURLToPath} from 'node:url';\n${CANONICAL}\nconsole.log(IS_MAIN);\n`);
  const probeLink = join(SCRATCH, 'probe-link');
  symlinkSync(SCRATCH, probeLink, 'dir');
  const printed = r => r.stdout.trim();

  it('is true for the direct path and for a path through a symbolic link', () => {
    assert.equal(printed(node([probe])), 'true');
    assert.equal(printed(node([join(probeLink, 'probe.mjs')])), 'true');
  });

  it('is false when the module is imported, when argv[1] is missing or empty, and when it does not exist', () => {
    const importProbe = prelude => printed(node(['--input-type=module', '-e', `${prelude}\nawait import(${JSON.stringify(probe)});`]));
    assert.equal(importProbe(''), 'false');
    assert.equal(importProbe("process.argv[1] = '';"), 'false');
    assert.equal(importProbe("process.argv[1] = '/nonexistent/probe.mjs';"), 'false');
    assert.equal(importProbe(`process.argv[1] = ${JSON.stringify(join(ROOT, 'LICENSE'))};`), 'false');
  });

  it('is carried verbatim by every entry point', () => {
    for (const {file} of ENTRY_POINTS) {
      const text = readFileSync(join(ROOT, file), 'utf8');
      assert.ok(text.includes(CANONICAL), `${file} lacks the canonical main-module expression`);
      assert.ok(text.includes('if (IS_MAIN)'), `${file} does not branch on IS_MAIN`);
      assert.doesNotMatch(text, /import\.meta\.url\s*===|process\.argv\[1\]\s*===/, `${file} still compares unresolved paths`);
    }
  });
});
