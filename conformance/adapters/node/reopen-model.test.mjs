// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The reference adapter checks one instruction of the frozen suite from a pure JavaScript model, over the adapter
// boundary (JSON in, JSON out), without Rust. It also proves that the boundary can fail: a wrong model must be caught.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readdirSync, readFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {describe, it} from 'node:test';
import {fileURLToPath} from 'node:url';
import {judge} from './compare.mjs';
import {model} from './reopen-model.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const SUITE = join(HERE, '..', '..', 'fixtures', 'curve-first-1');
const fixtures = readdirSync(SUITE).filter(n => n.endsWith('.json') && n !== 'suite.json').sort().map(n => JSON.parse(readFileSync(join(SUITE, n), 'utf8')));
const reopens = fixtures.filter(f => f.name.startsWith('launch.reopen.'));
const clone = o => JSON.parse(JSON.stringify(o));

describe('the JavaScript judgement applies the runner rules', () => {
  const success = reopens.find(f => f.expect.status === 'success' && f.kind === 'recorded');
  const refusal = reopens.find(f => f.expect.status === 'failure');
  it('rejects an error attached to a success', () => {
    assert.ok(judge(success, {...model(success), error: {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: 1}}).length > 0);
  });
  it('compares errors field by field, whatever the order of their keys', () => {
    const o = model(refusal);
    const {scope, instructionIndex, type, code} = o.error;
    assert.deepEqual(judge(refusal, {...o, error: {code, type, instructionIndex, scope}}), []);
  });
  it('rejects a missing log marker and accepts markers in order', () => {
    const marked = {...clone(success), expect: {...clone(success.expect), logMarkers: ['first', 'second']}};
    assert.ok(judge(marked, {...model(success), logs: ['second', 'first']}).length > 0, 'wrong order');
    assert.ok(judge(marked, {...model(success), logs: []}).length > 0, 'missing');
    assert.deepEqual(judge(marked, {...model(success), logs: ['a first b', 'c second']}), []);
  });
  it('treats a reported exists:false as the account being gone, and an unreported account as unchanged', () => {
    const curve = refusal.expect.unchanged[0];
    const gone = {...model(refusal), accounts: [...model(refusal).accounts, {address: curve, exists: false}]};
    assert.ok(judge(refusal, gone).some(d => d.includes('changed although it must be unchanged')));
    assert.deepEqual(judge(refusal, model(refusal)), []);
  });
});

describe('the Reopen model is checked against the Reopen fixtures through the adapter boundary', () => {
  it('there are Reopen fixtures of both kinds, success and refusals', () => {
    assert.ok(reopens.some(f => f.expect.status === 'success') && reopens.some(f => f.expect.status === 'failure'));
    assert.ok(reopens.some(f => f.kind === 'specification') && reopens.some(f => f.kind === 'recorded'));
  });
  for (const f of reopens) {
    it(`${f.name} (${f.kind}) passes when the adapter runs as a separate process`, () => {
      const r = spawnSync(process.execPath, [join(HERE, 'reopen-model.mjs')], {input: JSON.stringify(f), encoding: 'utf8'});
      assert.equal(r.status, 0, r.stderr);
      assert.deepEqual(judge(f, JSON.parse(r.stdout)), []);
    });
  }
  it('every other fixture is reported as unsupported, never as passed', () => {
    const others = fixtures.filter(f => !f.name.startsWith('launch.reopen.'));
    assert.ok(others.length > 50);
    for (const f of others) assert.equal(model(f).status, 'unsupported', f.name);
  });
  it('a model that forgets the fee or the refusal is caught', () => {
    const success = reopens.find(f => f.expect.status === 'success' && f.kind === 'recorded');
    const outcome = model(success);
    const noFee = clone(outcome);
    noFee.accounts = noFee.accounts.map(a => (a.address === success.transaction.feePayer ? {...a, lamports: success.accounts.find(x => x.address === a.address).lamports} : a));
    assert.ok(judge(success, noFee).length > 0);
    const early = reopens.find(f => f.expect.error?.code === 909);
    assert.ok(judge(early, {...model(success), accounts: model(early).accounts}).length > 0, 'success where a refusal is expected');
    assert.ok(judge(early, {status: 'failure', error: {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: 900}, accounts: model(early).accounts}).length > 0, 'wrong error code');
  });
});
