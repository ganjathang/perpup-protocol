// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, describe, it} from 'node:test';
import {canonicalJson, evidenceIntact, evidenceOf, inputKey, run, stepStore} from './run.mjs';

const scratch = mkdtempSync(join(realpathSync(tmpdir()), 'qualify-run-'));
after(() => rmSync(scratch, {recursive: true, force: true}));

describe('inputKey', () => {
  it('is independent of key order and sensitive to every value', () => {
    assert.equal(inputKey({a: 1, b: [1, {c: 2, d: 3}]}), inputKey({b: [1, {d: 3, c: 2}], a: 1}));
    assert.notEqual(inputKey({a: 1}), inputKey({a: 2}));
    assert.notEqual(inputKey({a: '1'}), inputKey({a: 1}));
    assert.equal(canonicalJson({b: undefined, a: null}), '{"a":null,"b":null}');
  });
});

describe('run', () => {
  it('reports success only for exit status 0 and logs the output', () => {
    const log = join(scratch, 'ok.log');
    const r = run(process.execPath, ['-e', 'console.log("hello")'], {log});
    assert.equal(r.ok, true);
    assert.match(readFileSync(log, 'utf8'), /hello/);
  });
  it('does not swallow a non-zero exit, a signal or a missing command', () => {
    const log = join(scratch, 'bad.log');
    assert.equal(run(process.execPath, ['-e', 'process.exit(3)'], {log}).code, 3);
    assert.equal(run(process.execPath, ['-e', 'process.exit(3)'], {log}).ok, false);
    assert.equal(run(process.execPath, ['-e', 'process.kill(process.pid, "SIGKILL")'], {log}).ok, false);
    const missing = run('definitely-not-a-command-qualify', [], {log});
    assert.equal(missing.ok, false);
    assert.ok(missing.error);
  });
});

describe('stepStore', () => {
  const base = join(scratch, 'subject');
  mkdirSync(base, {recursive: true});
  writeFileSync(join(base, 'out.txt'), 'evidence');
  const evidence = [evidenceOf(base, 'out.txt')];
  const record = {id: 's', status: 'passed', inputKey: 'k1', evidence};

  it('reuses a passed record for the same input key with intact evidence', () => {
    const store = stepStore(join(base, 'steps'), base);
    store.save('s', record);
    assert.equal(store.reuse('s', 'k1')?.id, 's');
  });
  it('does not reuse it for other inputs', () => {
    const store = stepStore(join(base, 'steps'), base);
    store.save('s', record);
    assert.equal(store.reuse('s', 'k2'), null);
  });
  it('does not reuse it when the evidence file changed or vanished', () => {
    const store = stepStore(join(base, 'steps'), base);
    store.save('s', record);
    writeFileSync(join(base, 'out.txt'), 'tampered');
    assert.equal(store.reuse('s', 'k1'), null);
    rmSync(join(base, 'out.txt'));
    assert.equal(evidenceIntact(base, evidence), false);
    writeFileSync(join(base, 'out.txt'), 'evidence');
    assert.equal(store.reuse('s', 'k1')?.id, 's');
  });
  it('never reuses a failed record, a record without evidence, or a missing one', () => {
    const store = stepStore(join(base, 'steps'), base);
    store.save('f', {...record, id: 'f', status: 'failed'});
    store.save('e', {...record, id: 'e', evidence: []});
    assert.equal(store.reuse('f', 'k1'), null);
    assert.equal(store.reuse('e', 'k1'), null);
    assert.equal(store.reuse('nothing', 'k1'), null);
  });
});

describe('run environment', () => {
  it('passes exactly the given environment: a variable the caller removed stays removed', () => {
    const log = join(scratch, 'env.log');
    process.env.QUALIFY_TEST_LEAK = 'leaked';
    try {
      const env = {...process.env};
      delete env.QUALIFY_TEST_LEAK;
      const r = run(process.execPath, ['-e', 'console.log("seen=" + (process.env.QUALIFY_TEST_LEAK ?? "none"))'], {log, env});
      assert.equal(r.ok, true);
      assert.match(readFileSync(log, 'utf8'), /seen=none/);
    } finally { delete process.env.QUALIFY_TEST_LEAK; }
  });
});
