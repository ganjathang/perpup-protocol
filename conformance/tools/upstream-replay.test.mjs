// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {test} from 'node:test';
import {fileURLToPath} from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const build = 'protocol/.build';
const suite = 'conformance/fixtures/upstream-core';
const defaultCore = `${build}/generations/curve-first-1/elf/percolator.so`;
const core = process.env.CONFORMANCE_CORE_ELF || defaultCore;
const skip = !process.env.CONFORMANCE_CORE_ELF && !existsSync(join(root, defaultCore))
  ? `Core executable missing at ${defaultCore}; build the draft or set CONFORMANCE_CORE_ELF` : false;

function replay(dir) {
  const toolchain = readFileSync(join(root, 'conformance/runner/rust-toolchain.toml'), 'utf8')
    .match(/^channel = "([^"]+)"$/m)[1];
  const result = spawnSync('cargo', ['run', '--quiet', '--release', '--locked',
    '--manifest-path', 'conformance/runner/Cargo.toml', '--', 'run', dir,
    '--elf', `core=${core}`, '--repeat', '2', '--require-all'], {
    cwd: root, encoding: 'utf8', env: {...process.env, RUSTUP_TOOLCHAIN: toolchain},
  });
  if (result.error) throw result.error;
  return result;
}

test('upstream Core replays all four frozen RefreshLeg fixtures', {skip}, () => {
  const {status, stdout, stderr} = replay(suite);
  assert.equal(status, 0, stdout + stderr);
  assert.match(stdout, /^4 passed, 0 failed, 0 skipped of 4$/m);
});

test('upstream Core replay fails at the flipped expected byte', {skip}, () => {
  mkdirSync(join(root, build), {recursive: true});
  const dir = mkdtempSync(join(root, build, 'upstream-replay-'));
  try {
    const file = 'core.refresh-leg.gain.json';
    const fixture = JSON.parse(readFileSync(join(root, suite, file), 'utf8'));
    const account = fixture.expect.accounts[0];
    const bytes = Buffer.from(account.data, 'base64');
    const offset = bytes.length - 1;
    const actual = bytes.subarray(offset).toString('hex');
    bytes[offset] ^= 1;
    const expected = bytes.subarray(offset).toString('hex');
    account.data = bytes.toString('base64');
    copyFileSync(join(root, suite, 'suite.json'), join(dir, 'suite.json'));
    writeFileSync(join(dir, file), JSON.stringify(fixture));

    const {status, stdout, stderr} = replay(dir);
    assert.equal(status, 1, stdout + stderr);
    assert.match(stdout, /^0 passed, 1 failed, 0 skipped of 1$/m);
    assert.ok(stdout.includes(`${account.address} data @${offset}: expected ${expected}, actual ${actual}`), stdout);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
});

test('reference replay wrapper rejects upstream-core or a suite path before looking for executables', () => {
  const cases = [
    {args: ['--suite', 'upstream-core'], message: /upstream-core.*--require-reference-hashes.*conformance\/README\.md/},
    {args: ['--suite=upstream-core'], message: /upstream-core.*--require-reference-hashes.*conformance\/README\.md/},
    {args: ['--suite', 'upstream-core/'], message: /--suite expects a name.*without a path/},
    {args: ['--suite', './upstream-core'], message: /--suite expects a name.*without a path/},
    {args: ['--suite', 'curve-first-1/../upstream-core'], message: /--suite expects a name.*without a path/},
  ];
  for (const {args, message} of cases) {
    const result = spawnSync('bash', ['conformance/run.sh', ...args,
      '--elf-dir', 'conformance/fixtures/upstream-core/missing'], {cwd: root, encoding: 'utf8'});
    if (result.error) throw result.error;
    assert.equal(result.status, 2, result.stderr);
    assert.match(result.stderr, message);
  }
});
