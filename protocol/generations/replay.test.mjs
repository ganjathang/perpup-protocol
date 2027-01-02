// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The steps of replay.sh and the list of g0004, without Lean: the two kernels and the exporter are stand-ins.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { chmodSync, cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';

const here = fileURLToPath(new URL('.', import.meta.url));
const root = mkdtempSync(join(tmpdir(), 'replay-'));
after(() => rmSync(root, { recursive: true, force: true }));

/** Runs replay.sh in a copy whose nanoda pin is a small repository; `tools` replaces what a stand-in does. */
function replay(tools = {}, args = ['A B', 'one two'], change = () => {}) {
  const folder = mkdtempSync(join(root, 'run-'));
  const bin = join(folder, 'bin'), nanoda = join(folder, 'nanoda');
  mkdirSync(bin);
  mkdirSync(nanoda);
  const git = (...rest) => {
    const done = spawnSync('git', ['-C', nanoda, '-c', 'user.name=test', '-c', 'user.email=ganjathang@users.noreply.github.com', '-c', 'commit.gpgsign=false', ...rest]);
    assert.equal(done.status, 0, String(done.stderr));
    return done.stdout;
  };
  git('init', '-q');
  writeFileSync(join(nanoda, '.gitignore'), '/target\n');
  git('add', '.');
  git('commit', '-q', '-m', 'pin');
  const commit = String(git('rev-parse', 'HEAD')).trim();
  const digest = spawnSync('shasum', ['-a', '256'], { input: git('archive', '--format=tar', commit), encoding: 'utf8' }).stdout.split(' ')[0];
  const script = readFileSync(join(here, 'replay.sh'), 'utf8')
    .replace(/^nanoda_commit=\w+/m, `nanoda_commit=${commit}`).replace(/^nanoda_sha256=\w+/m, `nanoda_sha256=${digest}`);
  writeFileSync(join(folder, 'replay.sh'), script);
  cpSync(join(here, 'verify-checkout.sh'), join(folder, 'verify-checkout.sh'));
  const stand = {
    leanexport: 'echo "$@" >>"$CALLS"; echo exported',
    leanchecker: 'echo "leanchecker $1 $(cat "$2")" >>"$CALLS"',
    nanoda_bin: 'echo "nanoda $(cat "$1")" >>"$CALLS"; echo "Checked 7 declarations with no typechecker errors"',
    ...tools,
  };
  stand.cargo = `mkdir -p '${nanoda}/target/release' && cp '${bin}/nanoda_bin' '${nanoda}/target/release/'`;
  for (const [name, text] of Object.entries(stand)) {
    writeFileSync(join(bin, name), `#!/usr/bin/env bash\nset -e\n${text}\n`);
    chmodSync(join(bin, name), 0o755);
  }
  const calls = join(folder, 'calls');
  writeFileSync(calls, '');
  change({ folder, nanoda });
  const done = spawnSync('bash', [join(folder, 'replay.sh'), nanoda, join(folder, 'out'), 'curve', ...args],
    { encoding: 'utf8', env: { ...process.env, PATH: `${bin}:${process.env.PATH}`, LEAN_PATH: '/lib', CALLS: calls } });
  return { ...done, calls: readFileSync(calls, 'utf8').trim().split('\n') };
}

test('both kernels read the export of all modules and names', () => {
  const done = replay();
  assert.equal(done.status, 0, done.stderr);
  assert.equal(done.calls[0], 'A B -- one two');
  assert.equal(done.calls[1], 'leanchecker --from-export exported');
  const config = JSON.parse(done.calls[2].slice('nanoda '.length));
  assert.deepEqual(config.permitted_axioms, ['propext', 'Classical.choice', 'Quot.sound']);
  assert.equal(config.unpermitted_axiom_hard_error, true);
  assert.match(done.stdout, /curve: 2 names accepted by both kernels.*Checked 7.*Export: 9 bytes/);
});

test('an unknown name, a kernel that refuses and a silent nanoda fail', () => {
  for (const [tools, reason] of [
    [{ leanexport: 'echo exported; echo "unknown one" >&2' }, /export is incomplete\nunknown one/],
    [{ leanexport: 'echo broken >&2; exit 1' }, /broken/],
    [{ leanchecker: 'echo refused >&2; exit 1' }, /refused/],
    [{ nanoda_bin: 'echo overflow >&2; exit 134' }, /overflow/],
    [{ nanoda_bin: 'true' }, /does not report a check/],
    [{ nanoda_bin: 'echo "Checked 0 declarations with no typechecker errors"' }, /does not report a check/],
  ]) {
    const done = replay(tools);
    assert.notEqual(done.status, 0, JSON.stringify(tools));
    assert.match(done.stderr, reason);
    assert.doesNotMatch(done.stdout, /accepted by both/);
  }
});

test('another nanoda, another source and an empty list are refused before anything is exported', () => {
  const swap = (key, value) => ({ folder }) => {
    const file = join(folder, 'replay.sh');
    writeFileSync(file, readFileSync(file, 'utf8').replace(new RegExp(`^${key}=\\w+`, 'm'), `${key}=${value}`));
  };
  for (const [args, change, reason] of [
    [undefined, swap('nanoda_commit', '0'.repeat(40)), /the pin is 0{40}/],
    [undefined, swap('nanoda_sha256', '0'.repeat(64)), /pinned SHA-256/],
    [undefined, ({ nanoda }) => writeFileSync(join(nanoda, 'new.rs'), ''), /differs from/],
    [['A', ''], undefined, /Usage/],
  ]) {
    const done = replay({}, args, change);
    assert.notEqual(done.status, 0);
    assert.match(done.stderr, reason);
    assert.deepEqual(done.calls, ['']);
  }
});

const names = line => spawnSync('python3', ['-B', join(line, 'replay_names.py'), line], { encoding: 'utf8' });

test('the list of g0004 has theorems of every program and refuses a name without a proof', () => {
  const whole = names(join(here, 'g0004'));
  assert.equal(whole.status, 0, whole.stderr);
  const rows = whole.stdout.trim().split('\n').map(row => row.split('\t'));
  assert.deepEqual(rows.map(([program]) => program), ['matcher', 'price', 'register', 'curve-accepted', 'curve-handover', 'curve-orders',
    'wrapper-accepted', 'wrapper-calls', 'wrapper-closing', 'wrapper-graduation', 'wrapper-history', 'wrapper-names', 'wrapper-runs',
    'wrapper-shares', 'wrapper-starts', 'verifier', 'verifier-steps']);
  for (const [, modules, theorems] of rows) assert.ok(modules && theorems);

  const generations = join(root, 'generations'), line = join(generations, 'g0004');
  for (const part of ['g0004/README.md', 'g0004/replay_names.py', 'g0004/replay_parts.tsv', 'g0004/sources', 'g0003/sources/tools']) {
    cpSync(join(here, part), join(generations, part), { recursive: true });
  }
  const readme = join(line, 'sources/price/README.md'), text = readFileSync(readme, 'utf8');
  writeFileSync(readme, text.replace('| `init_binds`', '| `init_binds_all`'));
  const missing = names(line);
  assert.equal(missing.status, 1);
  assert.match(missing.stderr, /no proof file declares init_binds_all/);
  writeFileSync(readme, text.replace('| Statement | Premises', '| Claim | Premises'));
  assert.match(names(line).stderr, /no table of theorems/);
});

test('a statement written out in full closes with a theorem of a table', () => {
  const generations = join(root, 'statements'), line = join(generations, 'g0004');
  for (const part of ['g0004/README.md', 'g0004/replay_names.py', 'g0004/replay_parts.tsv', 'g0004/sources', 'g0003/sources/tools']) {
    cpSync(join(here, part), join(generations, part), { recursive: true });
  }
  const whole = names(line);
  assert.equal(whole.status, 0, whole.stderr);
  for (const name of ['PerpUpG0004.Statements.sale_pays_minimum', 'PerpUpG0004.Matcher.Statements.five_reasons_to_refuse']) {
    assert.ok(whole.stdout.split(/\s/).includes(name), name);
  }
  const refused = (file, from, to, reason) => {
    const path = join(line, file), text = readFileSync(path, 'utf8');
    assert.ok(text.includes(from), from);
    writeFileSync(path, text.replace(from, to));
    const done = names(line);
    writeFileSync(path, text);
    assert.equal(done.status, 1, String(reason));
    assert.match(done.stderr, reason);
  };
  refused('sources/proofs/Statements.lean', 'PerpUpG0004.CurvePlace.open_place h', 'by exact open_place h', /does not close with a named one/);
  refused('README.md', '| `opens`, ', '| ', /no README table lists PerpUpG0004.CurveModel.opens/);
});

test('the parts of a program hold its claimed names, each once', () => {
  const generations = join(root, 'parts'), line = join(generations, 'g0004');
  for (const part of ['g0004/README.md', 'g0004/replay_names.py', 'g0004/replay_parts.tsv', 'g0004/sources', 'g0003/sources/tools']) {
    cpSync(join(here, part), join(generations, part), { recursive: true });
  }
  const file = join(line, 'replay_parts.tsv'), text = readFileSync(file, 'utf8');
  const namesOf = (rows, program) => rows.split('\n').map(row => row.split('\t'))
    .filter(([name]) => name === program || name.startsWith(`${program}-`)).flatMap(row => row[2].split(' '));
  const divided = names(line).stdout.trim();
  // without its rows a program is one export again, with the same names
  for (const program of ['curve', 'wrapper']) {
    writeFileSync(file, text.split('\n').filter(row => !row.startsWith(`${program}\t`)).join('\n'));
    const whole = namesOf(names(line).stdout.trim(), program);
    assert.ok(whole.length > 50);
    assert.deepEqual(namesOf(divided, program).sort(), whole.sort());
  }
  for (const [from, to, reason] of [
    [' WrapperBounds', '', /in no part/],
    [' WrapperBounds', ' WrapperBounds LpNoShare', /LpNoShare is in 2 parts/],
    [' WrapperBounds', ' WrapperBounds NoSuchFile', /NoSuchFile has no claimed name/],
    ['wrapper\tnames', 'wrapper\tstarts', /two parts have the same name/],
    ['wrapper\tnames', 'wraper\tnames', /not a program, a part and its members/],
  ]) {
    assert.ok(text.includes(from));
    writeFileSync(file, text.replace(from, to));
    const refused = names(line);
    assert.equal(refused.status, 1, String(reason));
    assert.match(refused.stderr, reason);
  }
});
