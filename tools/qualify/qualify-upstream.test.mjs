// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, describe, it} from 'node:test';
import {digestOf, execute, parseArgs, toolFingerprint} from './qualify-upstream.mjs';
import {StepFailure} from './lib/build-steps.mjs';
import {evidenceOf, stepStore} from './lib/run.mjs';

const scratch = mkdtempSync(join(realpathSync(tmpdir()), 'qualify-main-'));
after(() => rmSync(scratch, {recursive: true, force: true}));

describe('parseArgs', () => {
  it('has safe defaults: main, the next pin, 1 percent of cost tolerance, no tolerated test loss', () => {
    const o = parseArgs([]);
    assert.deepEqual([o.commit, o.baseline, o.tolerancePct, o.testLossPct, o.fresh, o.cold, o.stop], ['main', 'next', 1, 0, false, false, false]);
  });
  it('reads every option and rejects unknown ones, missing values and bad percentages', () => {
    const o = parseArgs(['--commit', 'abc', '--cold', '--fresh', '--stop-on-failure', '--cost-tolerance-pct', '2.5', '--allow-upstream-test-loss-pct', '3', '--out', 'x.json']);
    assert.deepEqual([o.commit, o.cold, o.fresh, o.stop, o.tolerancePct, o.testLossPct, o.out], ['abc', true, true, true, 2.5, 3, 'x.json']);
    assert.throws(() => parseArgs(['--nope']), /unknown argument/);
    assert.throws(() => parseArgs(['--commit']), /needs a value/);
    assert.throws(() => parseArgs(['--cost-tolerance-pct', '-1']), /percentages/);
    assert.throws(() => parseArgs(['--allow-upstream-test-loss-pct', '101']), /percentages/);
    assert.throws(() => parseArgs(['--cost-tolerance-pct', 'x']), /percentages/);
  });
  it('answers --help without running anything', () => assert.deepEqual(parseArgs(['--help']), {help: true}));
});

describe('execute', () => {
  const subject = name => {
    const dir = join(scratch, name);
    mkdirSync(dir, {recursive: true});
    return {role: 'candidate', dir, commit: 'a'.repeat(40), store: stepStore(join(dir, 'steps'), dir)};
  };
  const withEvidence = (s, content) => () => {
    writeFileSync(join(s.dir, 'out.txt'), content);
    return {details: {content}, evidence: [evidenceOf(s.dir, 'out.txt')]};
  };
  const opts = {fresh: false};

  it('runs once, then reuses the record for the same inputs, marking it cached', () => {
    const s = subject('reuse');
    let calls = 0;
    const fn = () => { calls += 1; return withEvidence(s, 'x')(); };
    assert.equal(execute(s, 'step', {a: 1}, fn, opts).cached, undefined);
    const again = execute(s, 'step', {a: 1}, fn, opts);
    assert.equal(again.cached, true);
    assert.equal(calls, 1);
  });
  it('reruns when any input, including the commit or a code fingerprint, differs, and with --fresh', () => {
    const s = subject('inputs');
    let calls = 0;
    const fn = () => { calls += 1; return withEvidence(s, 'x')(); };
    execute(s, 'step', {a: 1, fp: 'f1'}, fn, opts);
    execute(s, 'step', {a: 1, fp: 'f2'}, fn, opts);
    execute(s, 'step', {a: 2, fp: 'f2'}, fn, opts);
    execute({...s, commit: 'b'.repeat(40)}, 'step', {a: 2, fp: 'f2'}, fn, opts);
    execute(s, 'step', {a: 2, fp: 'f2'}, fn, {fresh: true});
    assert.equal(calls, 5);
  });
  it('reruns when the evidence changed on disk', () => {
    const s = subject('tamper');
    let calls = 0;
    const fn = () => { calls += 1; return withEvidence(s, 'x')(); };
    execute(s, 'step', {}, fn, opts);
    writeFileSync(join(s.dir, 'out.txt'), 'changed');
    execute(s, 'step', {}, fn, opts);
    assert.equal(calls, 2);
  });
  it('records a failure with its error and never reuses it', () => {
    const s = subject('fail');
    let calls = 0;
    const fn = () => { calls += 1; throw new StepFailure('exact error', {details: {why: 'x'}, evidence: []}); };
    const first = execute(s, 'step', {}, fn, opts);
    assert.deepEqual([first.status, first.error, first.details], ['failed', 'exact error', {why: 'x'}]);
    execute(s, 'step', {}, fn, opts);
    assert.equal(calls, 2);
  });
  it('turns an unexpected exception into a failed step instead of crashing the run', () => {
    const r = execute(subject('crash'), 'step', {}, () => { throw new TypeError('boom'); }, opts);
    assert.equal(r.status, 'failed');
    assert.match(r.error, /boom/);
  });
  it('a pass without evidence is stored but never reused', () => {
    const s = subject('empty');
    let calls = 0;
    const fn = () => { calls += 1; return {details: {}, evidence: []}; };
    execute(s, 'step', {}, fn, opts);
    execute(s, 'step', {}, fn, opts);
    assert.equal(calls, 2);
  });
});

describe('digestOf and fingerprints', () => {
  it('digestOf changes with any record evidence', () => {
    const a = {evidence: [{path: 'p', sha256: 'a'.repeat(64)}]};
    const b = {evidence: [{path: 'p', sha256: 'b'.repeat(64)}]};
    assert.equal(digestOf(a), digestOf({...a}));
    assert.notEqual(digestOf(a), digestOf(b));
    assert.notEqual(digestOf(a, b), digestOf(b, a));
  });
  it('the implementation fingerprint covers every non-test module and the catalog, and ignores tests', () => {
    const dir = join(scratch, 'impl');
    mkdirSync(join(dir, 'lib'), {recursive: true});
    writeFileSync(join(dir, 'a.mjs'), 'a');
    writeFileSync(join(dir, 'lib/b.mjs'), 'b');
    writeFileSync(join(dir, 'abi-catalog.json'), '{}');
    writeFileSync(join(dir, 'a.test.mjs'), 't');
    const base = toolFingerprint(dir);
    writeFileSync(join(dir, 'a.test.mjs'), 't2');
    assert.equal(toolFingerprint(dir), base);
    for (const f of ['a.mjs', 'lib/b.mjs', 'abi-catalog.json']) {
      writeFileSync(join(dir, f), 'changed');
      assert.notEqual(toolFingerprint(dir), base, f);
      writeFileSync(join(dir, f), f === 'a.mjs' ? 'a' : f === 'lib/b.mjs' ? 'b' : '{}');
    }
    assert.equal(toolFingerprint(dir), base);
    assert.match(toolFingerprint(), /^[0-9a-f]{64}$/);
  });
});
