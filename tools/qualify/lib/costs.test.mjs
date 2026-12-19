// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {describe, it} from 'node:test';
import {REQUIRED_COSTS, compareCosts, compareExecutables, parseMeasurements, parseSuiteCosts} from './costs.mjs';

const LOG = [
  'running 1 test',
  'test perpup_launch_graduate ... PERPUP_LAUNCH {"instruction":"graduate","format":"v0","wireBytes":1,"cu":100000}',
  'PERPUP_LAUNCH {"instruction":"claimFlat","format":"legacy","cu":11867}',
  'PERPUP_LAUNCH {"finding":"H-1","price":133}',
  'PERPUP_FEED {"instruction":"observeUpdate","cu":4176}',
  'PERPUP_FEE_SPLITTER {"fee":1,"cu":10861}',
  'PERPUP_FEE_SPLITTER_RESOLVED {"fee":1}',
  'PERPUP_FEE_SPLITTER_RESOLVED {"fee":2,"cu":5}',
].join('\n');

describe('parseMeasurements', () => {
  it('keys figures by source, instruction and format and ignores lines without cu', () => {
    const m = parseMeasurements(LOG, [{variant: 'standin-pda', format: 'v0', cu: 14625}]);
    assert.equal(m.get('launch:graduate:v0'), 100000);
    assert.equal(m.get('launch:claimFlat:legacy'), 11867);
    assert.equal(m.get('feed:observeUpdate'), 4176);
    assert.equal(m.get('splitter:SPLIT'), 10861);
    assert.equal(m.get('splitter:RESOLVED'), 5);
    assert.equal(m.get('sizing:standin-pda:v0'), 14625);
    assert.equal(m.size, 6);
  });
  it('keeps repeated keys apart instead of overwriting', () => {
    const m = parseMeasurements('PERPUP_FEED {"instruction":"a","cu":1}\nPERPUP_FEED {"instruction":"a","cu":2}');
    assert.deepEqual([...m], [['feed:a', 1], ['feed:a#2', 2]]);
  });
  it('rejects a measurement line with invalid JSON instead of skipping it', () => {
    assert.throws(() => parseMeasurements(`PERPUP_FEED {"instruction":`), /not a tag followed by/);
  });
});

describe('parseSuiteCosts', () => {
  it('reads single, slash-separated and several figures of a line, keyed by suite and label', () => {
    const text = [
      '[PASS] Suite 1: Real On-Chain InitDex (12,345 CU)',
      '       User 8-leg Withdraw  [8xRef + Wdr]            :  50000 CU | 900 B',
      '       B4 Position Hand-Off [7xRef]   :  1000 /  2000 CU | 5 B',
      '[PASS] Suite 14: PropAMM k=1=3/4 CU, k=2=5 CU',
      'no figure here',
    ].join('\n');
    const m = parseSuiteCosts(text);
    const values = [...m.values()];
    assert.deepEqual(values, [12345, 50000, 1000, 2000, 3, 4, 5]);
    assert.ok([...m.keys()].every(k => k.startsWith('suite:')));
    assert.ok([...m.keys()].some(k => k.startsWith('suite:14:')));
  });
});

describe('compareCosts', () => {
  const required = ['launch:a'];
  const FAMILIES = [['feed:f', 1], ['splitter:s', 1], ['sizing:z', 1], ['suite:1:x:0.0', 1]];
  const side = entries => new Map([...entries, ...FAMILIES]);
  const base = side([['launch:a', 1000], ['launch:b', 100], ['launch:c', 100], ['launch:d', 100]]);
  it('flags every increase, fails only above the tolerance, and reports new keys', () => {
    const cand = side([['launch:a', 1005], ['launch:b', 100], ['launch:c', 90], ['launch:d', 120], ['launch:fresh', 1]]);
    const r = compareCosts(base, cand, {tolerancePct: 1, required});
    const status = Object.fromEntries(r.rows.filter(x => x.key.startsWith('launch:')).map(x => [x.key, x.status]));
    assert.deepEqual(status, {'launch:a': 'increase-within-tolerance', 'launch:b': 'same', 'launch:c': 'decrease', 'launch:d': 'increase', 'launch:fresh': 'new'});
    assert.equal(r.ok, false);
    assert.deepEqual(r.failures.map(f => f.key), ['launch:d']);
    assert.deepEqual(r.increases.map(f => f.key), ['launch:a', 'launch:d']);
    assert.equal(r.rows.find(x => x.key === 'launch:d').percent, 20);
  });
  it('passes when everything is the same or lower or within tolerance', () => {
    const r = compareCosts(base, side([['launch:a', 1000], ['launch:b', 101], ['launch:c', 1], ['launch:d', 100]]), {tolerancePct: 1, required});
    assert.equal(r.ok, true);
  });
  it('fails when a required key is missing on either side', () => {
    assert.equal(compareCosts(base, side([['launch:b', 1]]), {required}).ok, false);
    assert.deepEqual(compareCosts(new Map(), new Map([['launch:a', 1]]), {required}).missingRequired, [{key: 'launch:a', inBaseline: false, inCandidate: true}]);
  });
  it('fails when a figure of a strict family vanished, even when it is not required', () => {
    const r = compareCosts(base, side([['launch:a', 1000]]), {required});
    assert.deepEqual(r.vanished.map(v => v.key), ['launch:b', 'launch:c', 'launch:d']);
    assert.equal(r.ok, false);
  });
  it('fails when a family has no figure at all on one side (empty sizing, no suite costs)', () => {
    const cand = new Map([['launch:a', 1000], ['feed:f', 1], ['splitter:s', 1], ['launch:b', 100], ['launch:c', 100], ['launch:d', 100]]);
    const r = compareCosts(base, cand, {required});
    assert.deepEqual(r.missingFamilies.map(m => `${m.family}/${m.side}`).sort(), ['sizing/candidate', 'suite/candidate']);
    assert.equal(r.ok, false);
  });
  it('pairs a reworded suite figure with its counterpart and compares them, so a rename cannot hide an increase', () => {
    const common = [['launch:a', 1], ['feed:f', 1], ['splitter:s', 1], ['sizing:z', 1]];
    const baseline = new Map([...common, ['suite:1:old label:0.0', 100], ['suite:1:other:0.0', 50], ['suite:2:third:0.0', 7]]);
    const same = new Map([...common, ['suite:1:new label:0.0', 100], ['suite:1:other:0.0', 50], ['suite:2:third:0.0', 7]]);
    const r = compareCosts(baseline, same, {required: []});
    assert.equal(r.ok, true);
    assert.deepEqual(r.rows.find(x => x.key === 'suite:1:old label:0.0').renamedTo, 'suite:1:new label:0.0');
    const dearer = new Map([...common, ['suite:1:new label:0.0', 10000], ['suite:1:other:0.0', 50], ['suite:2:third:0.0', 7]]);
    const bad = compareCosts(baseline, dearer, {required: []});
    assert.equal(bad.ok, false);
    assert.deepEqual(bad.failures.map(f => [f.key, f.status]), [['suite:1:old label:0.0', 'increase']]);
  });
  it('fails a suite figure of the previous pin that has no counterpart at all, also in another suite', () => {
    const common = [['launch:a', 1], ['feed:f', 1], ['splitter:s', 1], ['sizing:z', 1]];
    const baseline = new Map([...common, ['suite:1:x:0.0', 5], ['suite:2:y:0.0', 6]]);
    const cand = new Map([...common, ['suite:1:x:0.0', 5], ['suite:3:z:0.0', 6]]);
    const r = compareCosts(baseline, cand, {required: []});
    assert.equal(r.ok, false);
    assert.deepEqual(r.vanished.map(v => v.key), ['suite:2:y:0.0']);
  });
  it('treats an empty comparison as a failure of the default required keys, never a pass', () => {
    const r = compareCosts(new Map(), new Map());
    assert.equal(r.ok, false);
    assert.equal(r.missingRequired.length, REQUIRED_COSTS.length);
  });
  it('with a zero tolerance any increase fails', () => {
    assert.equal(compareCosts(side([['launch:a', 1000]]), side([['launch:a', 1001]]), {tolerancePct: 0, required}).ok, false);
  });
});

describe('compareExecutables', () => {
  it('marks identical, changed and new executables and the size delta', () => {
    const r = compareExecutables({core: {size: 10, sha256: 'a'}, vault: {size: 5, sha256: 'b'}}, {core: {size: 10, sha256: 'a'}, vault: {size: 6, sha256: 'c'}, feed: {size: 1, sha256: 'd'}});
    assert.deepEqual(r.map(x => [x.name, x.identical, x.deltaSize]), [['core', true, 0], ['feed', false, null], ['vault', false, 1]]);
  });
});
