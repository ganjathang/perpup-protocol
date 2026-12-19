// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {describe, it} from 'node:test';
import {REQUIRED_STEPS, SCHEMA_VERSION, reportErrors, stepErrors, summaryTable, verdictOf} from './report.mjs';

const HASH = 'a'.repeat(64);
const step = (id, extra = {}) => ({id, status: 'passed', durationSeconds: 1, evidence: [{path: `${id}.json`, sha256: HASH}], ...extra});
const allPassed = () => REQUIRED_STEPS.map(s => step(s.id));
const report = steps => ({schemaVersion: SCHEMA_VERSION, candidate: {commit: 'b'.repeat(40)}, baseline: {commit: 'c'.repeat(40)}, steps, verdict: verdictOf(steps)});

describe('stepErrors', () => {
  it('accepts a passed step with evidence and a failed step with an error', () => {
    assert.deepEqual(stepErrors(step('fetch')), []);
    assert.deepEqual(stepErrors({id: 'x', status: 'failed', durationSeconds: 0, evidence: [], error: 'boom'}), []);
  });
  it('rejects a pass without evidence, a failure without error text, and malformed evidence', () => {
    assert.match(stepErrors(step('x', {evidence: []}))[0], /passed without evidence/);
    assert.match(stepErrors({id: 'x', status: 'failed', durationSeconds: 0, evidence: []})[0], /without an error text/);
    assert.match(stepErrors(step('x', {evidence: [{path: 'p', sha256: 'zz'}]}))[0], /without path and SHA-256/);
    assert.match(stepErrors(step('x', {status: 'maybe'}))[0], /status/);
    assert.match(stepErrors(step('x', {durationSeconds: undefined}))[0], /durationSeconds/);
  });
});

describe('verdictOf', () => {
  it('qualifies exactly when every required step passed with evidence', () => {
    assert.deepEqual(verdictOf(allPassed()), {qualified: true, failingStep: null, reason: null, errors: []});
  });
  it('is not qualified when a required step is missing, and names it', () => {
    const v = verdictOf(allPassed().filter(s => s.id !== 'abi'));
    assert.equal(v.qualified, false);
    assert.equal(v.failingStep, 'abi');
    assert.match(v.reason, /did not run/);
  });
  it('names the first failing step in run order and carries its error', () => {
    const steps = allPassed().map(s => (s.id === 'certify' || s.id === 'costs' ? {...s, status: 'failed', evidence: [], error: `${s.id} broke`} : s));
    const v = verdictOf(steps);
    assert.equal(v.failingStep, 'certify');
    assert.equal(v.reason, 'certify broke');
  });
  it('a blocked or skipped step never qualifies', () => {
    for (const status of ['blocked', 'skipped']) {
      const steps = allPassed().map(s => (s.id === 'perpup-tests' ? {...s, status, evidence: [], error: 'x'} : s));
      assert.equal(verdictOf(steps).qualified, false);
    }
  });
  it('a cached pass still qualifies only through intact records: a pass without evidence is refused', () => {
    const steps = allPassed().map(s => (s.id === 'upstream-proofs' ? {...s, cached: true, evidence: []} : s));
    assert.equal(verdictOf(steps).qualified, false);
  });
  it('an empty step list is not qualified', () => assert.equal(verdictOf([]).qualified, false));
});

describe('reportErrors', () => {
  it('accepts a consistent report and rejects a verdict that contradicts the steps', () => {
    assert.deepEqual(reportErrors(report(allPassed())), []);
    const lying = {...report(allPassed().filter(s => s.id !== 'costs')), verdict: {qualified: true, failingStep: null}};
    assert.ok(reportErrors(lying).some(e => /contradicts/.test(e)));
  });
  it('rejects bad commits and a wrong schema version', () => {
    const r = report(allPassed());
    assert.ok(reportErrors({...r, schemaVersion: 99}).some(e => /schemaVersion/.test(e)));
    assert.ok(reportErrors({...r, candidate: {commit: 'main'}}).some(e => /candidate.commit/.test(e)));
  });
});

describe('summaryTable', () => {
  it('lists every required step and the verdict line', () => {
    const text = summaryTable(report(allPassed().filter(s => s.id !== 'costs')));
    for (const {id} of REQUIRED_STEPS) assert.ok(text.includes(id), id);
    assert.match(text, /costs\s+not run/);
    assert.match(text, /NOT QUALIFIED at step costs/);
    assert.match(summaryTable(report(allPassed())), /: QUALIFIED$/);
  });
});
