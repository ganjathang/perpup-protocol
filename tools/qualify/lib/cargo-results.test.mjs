// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {describe, it} from 'node:test';
import {judgeTests, parseCargoOutput} from './cargo-results.mjs';

const OK = 'running 2 tests\ntest a::perpup_one ... ok\ntest b::other ... ok\n\ntest result: ok. 2 passed; 0 failed; 1 ignored; 0 measured; 5 filtered out; finished in 1.0s\n';
const NOCAPTURE = 'test x::perpup_two ... PERPUP_FEED {"cu":1}\nok\ntest x::perpup_three ... ignored\n\ntest result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.1s\n';

describe('parseCargoOutput', () => {
  it('reads result lines and test outcomes', () => {
    const p = parseCargoOutput(OK);
    assert.deepEqual([p.passed, p.failed, p.ignored], [2, 0, 1]);
    assert.deepEqual(p.tests, [{name: 'a::perpup_one', outcome: 'ok'}, {name: 'b::other', outcome: 'ok'}]);
  });
  it('reads a --nocapture run where the test prints between its name and ok', () => {
    const p = parseCargoOutput(NOCAPTURE);
    assert.deepEqual(p.tests, [{name: 'x::perpup_two', outcome: 'ok'}, {name: 'x::perpup_three', outcome: 'ignored'}]);
  });
  it('sums several invocations', () => {
    assert.equal(parseCargoOutput(`${OK}\n${NOCAPTURE}`).passed, 3);
  });
});

describe('judgeTests', () => {
  const base = parseCargoOutput(OK);
  it('passes a run equal to the baseline', () => assert.deepEqual(judgeTests(base, base), []));
  it('fails a log that printed no result: the tests did not run', () => {
    assert.match(judgeTests(parseCargoOutput('Compiling...\n'), base)[0], /did not run/);
  });
  it('fails on a failed test and names it', () => {
    const bad = parseCargoOutput('test a::perpup_one ... FAILED\n\ntest result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out\n');
    const problems = judgeTests(bad, null);
    assert.ok(problems.some(p => /1 test\(s\) failed: a::perpup_one/.test(p)));
    assert.ok(problems.some(p => /no test passed/.test(p)));
  });
  it('fails an upstream test that disappeared even when another invocation gained a test, and tolerates it when acknowledged', () => {
    const two = parseCargoOutput(`test a ... ok\ntest b ... ok\n\ntest result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\ntest c ... ok\n\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n`);
    const moved = parseCargoOutput(`test a ... ok\n\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\ntest c ... ok\ntest d ... ok\n\ntest result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n`);
    assert.equal(moved.passed, two.passed);
    assert.ok(judgeTests(moved, two).some(p => /1 test\(s\) that passed at the previous pin did not pass or run.*1:b/.test(p)));
    assert.deepEqual(judgeTests(moved, two, {allowedLossPct: 40}), []);
  });
  it('records the passing test names of each invocation', () => {
    const p = parseCargoOutput(`${OK}\n${NOCAPTURE}`);
    assert.deepEqual(p.results.map(r => r.passedNames), [['a::perpup_one', 'b::other'], ['x::perpup_two']]);
  });
  it('fails when a PerpUp test that passed before is gone, even with equal counts', () => {
    const renamed = parseCargoOutput(OK.replace('perpup_one', 'renamed'));
    assert.ok(judgeTests(renamed, base).some(p => /perpup_one/.test(p)));
  });
  it('fails any loss of passed tests by default and tolerates the share the caller acknowledges', () => {
    const big = {...base, passed: 100};
    assert.ok(judgeTests({...base, passed: 99}, big).some(p => /fewer|against 100/.test(p)));
    assert.ok(judgeTests({...base, passed: 50}, big, {allowedLossPct: 10}).some(p => /more than 10% fewer/.test(p)));
    assert.deepEqual(judgeTests({...base, passed: 95}, big, {allowedLossPct: 10}), []);
  });
  it('fails an invocation that ran no test, and a different number of invocations', () => {
    const two = parseCargoOutput(`${OK}\n${OK}`);
    const emptyFilter = parseCargoOutput(`${OK}\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 9 filtered out\n`);
    assert.ok(judgeTests(emptyFilter, two).some(p => /invocation 2 ran no test/.test(p)));
    assert.ok(judgeTests(emptyFilter, null).some(p => /ran no test/.test(p)));
    assert.ok(judgeTests(base, two).some(p => /1 test invocations printed results, 2/.test(p)));
  });
});
