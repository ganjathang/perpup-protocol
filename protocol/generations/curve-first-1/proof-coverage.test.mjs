// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {checkedSources, closure, coverage, EXCLUSIONS_FILE, isProofFile, parseImports, statesTheorem} from './proof-coverage.mjs';

const node = imports => ({file: '', imports});
// Percolator umbrella -> Core; Verify.A -> Core; Verify.B -> Verify.A; LeanSVM umbrella -> LeanSVM.X; LeanSVM.Leaf alone.
const graph = () => new Map([
  ['Percolator', node(['Percolator.Core', 'Percolator.Verify.B'])],
  ['Percolator.Core', node(['LeanSVM'])],
  ['Percolator.Verify.A', node(['Percolator.Core'])],
  ['Percolator.Verify.B', node(['Percolator.Verify.A'])],
  ['LeanSVM', node(['LeanSVM.X'])],
  ['LeanSVM.X', node(['Lean'])],
  ['LeanSVM.Leaf', node(['LeanSVM.X'])],
]);
const base = over => ({
  graph: graph(), roots: ['Percolator'], built: () => true, requireUpstream: true,
  exclusions: {'LeanSVM.Leaf': 'test leaf'}, generationProofFiles: ['sources/P.lean'], checked: ['sources/P.lean'], ...over,
});

test('parseImports ignores commented-out imports and reads modifiers', () => {
  const text = 'import A.B\n-- import C\n/- import D\n -/\npublic import E\nimport all F\ndef x := "-- import G"\n';
  assert.deepEqual(parseImports(text), ['A.B', 'E', 'F']);
});

test('statesTheorem sees a theorem and ignores one in a comment', () => {
  assert.ok(statesTheorem('private theorem t : True := trivial\n'));
  assert.ok(statesTheorem('@[simp] lemma l : True := trivial\n'));
  assert.ok(!statesTheorem('/- theorem t : True := trivial -/\ndef x := 1\n-- theorem u\n'));
});

test('isProofFile picks up a new proofs file by name or location before it states a theorem', () => {
  assert.ok(isProofFile('sources/feed/FeedProofs.lean', 'import X\n'));
  assert.ok(isProofFile('proofs/Launch.lean', '-- empty\n'));
  assert.ok(isProofFile('sources/launch/Spec.lean', 'theorem t : True := trivial\n'));
  assert.ok(!isProofFile('sources/launch/Launch.lean', 'def x := 1\n'));
});

test('closure follows imports and ignores modules outside the graph', () => {
  assert.deepEqual([...closure(graph(), ['Percolator.Verify.A'])].sort(), ['LeanSVM', 'LeanSVM.X', 'Percolator.Core', 'Percolator.Verify.A']);
});

test('a build from the umbrella with one documented exclusion is complete', () => {
  const r = coverage(base());
  assert.deepEqual(r.errors, []);
  assert.equal(r.complete, true);
  assert.deepEqual(r.percolatorVerify, {modules: 2, checked: 2});
  assert.equal(r.leanSvm.checked, 2);
});

test('program roots only leave every Verify module out', () => {
  const r = coverage(base({roots: ['Percolator.Core']}));
  assert.equal(r.complete, false);
  assert.ok(r.errors.includes('Percolator.Verify.A is not checked by this build'));
  assert.ok(r.errors.includes('Percolator.Verify.B is not checked by this build'));
});

test('without --require-upstream the gap is reported, not fatal, and the build is not complete', () => {
  const r = coverage(base({roots: ['Percolator.Core'], requireUpstream: false}));
  assert.deepEqual(r.errors, []);
  assert.equal(r.complete, false);
  assert.deepEqual(r.percolatorVerify, {modules: 2, checked: 0});
});

test('a reachable module without an artifact does not count as checked', () => {
  const r = coverage(base({built: name => name !== 'Percolator.Verify.A'}));
  assert.ok(r.errors.includes('Percolator.Verify.A is not checked by this build'));
});

test('a LeanSVM module outside the closure fails unless excluded', () => {
  const r = coverage(base({exclusions: {}}));
  assert.ok(r.errors.includes('LeanSVM.Leaf is not checked by this build and not in the exclusion list'));
});

test('stale exclusions fail: unknown module, or one the build covers', () => {
  assert.ok(coverage(base({exclusions: {'LeanSVM.Leaf': 'x', 'LeanSVM.Gone': 'x'}})).errors
    .includes('exclusion LeanSVM.Gone names no module at this pin; remove it'));
  assert.ok(coverage(base({exclusions: {'LeanSVM.Leaf': 'x', 'LeanSVM.X': 'x'}})).errors
    .includes('exclusion LeanSVM.X is covered by this build; remove it'));
});

test('a generation proof file build.sh does not check fails, even in draft', () => {
  const r = coverage(base({requireUpstream: false, generationProofFiles: ['sources/P.lean', 'proofs/Launch.lean']}));
  assert.ok(r.errors.includes('generation proof file proofs/Launch.lean is not checked by build.sh'));
});

test('every exclusion carries a reason', () => {
  const {leanSvm} = JSON.parse(readFileSync(EXCLUSIONS_FILE, 'utf8'));
  for (const [name, reason] of Object.entries(leanSvm)) {
    assert.match(name, /^LeanSVM\./);
    assert.ok(typeof reason === 'string' && reason.length > 20, `${name} needs a reason`);
  }
});

test('isProofFile picks up nested proofs directories without a theorem', () => {
  assert.ok(isProofFile('sources/launch/proofs/Common.lean', 'import X\n'));
  assert.ok(isProofFile('sources/feed/proofs/A.lean', '-- nothing\n'));
  assert.ok(!isProofFile('sources/launch/proofsish/A.lean', 'def x := 1\n'));
});

test('checked sources come from the compile record; unrecorded claims are errors', () => {
  const r = checkedSources('sources/a.lean\nsources/b.lean\n\nsources/a.lean\n', ['sources/a.lean', 'sources/c.lean']);
  assert.deepEqual(r.checked, ['sources/a.lean', 'sources/b.lean']);
  assert.deepEqual(r.errors, ['sources/c.lean is listed as checked but was not compiled']);
});

test('an excluded generation proof file is reported with its reason, never counted as checked', () => {
  const files = ['sources/P.lean', 'sources/RunWitness.lean'];
  const reason = 'not checked: optional kernel run witness';
  const r = coverage(base({generationProofFiles: files, excludedProofFiles: {'sources/RunWitness.lean': reason}}));
  assert.deepEqual(r.errors, []);
  assert.equal(r.generationProofFiles.checked, 1);
  assert.deepEqual(r.generationProofFiles.excluded, [{file: 'sources/RunWitness.lean', reason}]);
  const compiled = coverage(base({generationProofFiles: files, checked: files, excludedProofFiles: {'sources/RunWitness.lean': reason}}));
  assert.equal(compiled.generationProofFiles.checked, 2);
  assert.deepEqual(compiled.generationProofFiles.excluded, []);
  const stale = coverage(base({excludedProofFiles: {'sources/Gone.lean': reason}}));
  assert.ok(stale.errors.includes('proof file exclusion sources/Gone.lean names no generation proof file; remove it'));
});

test('every generation proof file exclusion carries a reason and says it is not checked', () => {
  const {generationProofFiles = {}} = JSON.parse(readFileSync(EXCLUSIONS_FILE, 'utf8'));
  for (const [file, reason] of Object.entries(generationProofFiles)) {
    assert.match(file, /\.lean$/);
    assert.ok(typeof reason === 'string' && reason.startsWith('not checked: '), `${file} needs a reason`);
  }
});
