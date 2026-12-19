// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {describe, it} from 'node:test';
import {diffManifests, readManifest} from './manifest-diff.mjs';

const rev = c => c.repeat(40);
const pkg = (name, r, extra = {}) => ({url: `https://example.org/${name}.git`, type: 'git', subDir: null, scope: '', rev: r, name: `«${name}»`, inputRev: r, inherited: false, ...extra});
const manifest = packages => JSON.stringify({version: '1.3.0', packages});
const TOOL = 'leanprover/lean4:v4.36.0\n';

describe('readManifest', () => {
  it('reads packages sorted by name and strips the guillemets', () => {
    const m = readManifest(manifest([pkg('zeta', rev('a')), pkg('lean-svm', rev('b'))]), TOOL);
    assert.deepEqual(m.packages.map(p => p.name), ['lean-svm', 'zeta']);
    assert.equal(m.leanVersion, '4.36.0');
  });
  it('rejects a package that is not pinned to a 40-hex git revision', () => {
    assert.throws(() => readManifest(manifest([pkg('a', 'main')]), TOOL), /not pinned/);
    assert.throws(() => readManifest(manifest([{...pkg('a', rev('a')), type: 'path'}]), TOOL), /not pinned/);
  });
  it('rejects a toolchain that is not an exact release', () => {
    assert.throws(() => readManifest(manifest([]), 'leanprover/lean4:nightly-2026-01-01\n'), /not an exact/);
  });
  it('rejects a manifest without a package list', () => {
    assert.throws(() => readManifest('{}', TOOL), /no packages/);
  });
});

describe('diffManifests', () => {
  const base = readManifest(manifest([pkg('lean-svm', rev('1')), pkg('batteries', rev('2'))]), TOOL);
  it('reports no change for identical manifests', () => {
    const d = diffManifests(base, base);
    assert.equal(d.unchanged, true);
    assert.deepEqual(d.notes, []);
    assert.equal(d.leanSvm.changed, false);
  });
  it('reports a new lean-svm revision, a new package, a removed package and a toolchain change', () => {
    const next = readManifest(manifest([pkg('lean-svm', rev('9')), pkg('extra', rev('3'))]), 'leanprover/lean4:v4.37.0\n');
    const d = diffManifests(base, next);
    assert.equal(d.leanSvm.changed, true);
    assert.deepEqual([d.leanSvm.before, d.leanSvm.after], [rev('1'), rev('9')]);
    assert.deepEqual(d.packages.added.map(p => p.name), ['extra']);
    assert.deepEqual(d.packages.removed.map(p => p.name), ['batteries']);
    assert.equal(d.toolchain.changed, true);
    assert.equal(d.unchanged, false);
    assert.equal(d.notes.length, 4);
  });
  it('reports a changed URL of the same package', () => {
    const next = readManifest(manifest([pkg('lean-svm', rev('1')), pkg('batteries', rev('2'), {url: 'https://example.org/fork.git'})]), TOOL);
    assert.deepEqual(diffManifests(base, next).packages.changed.map(c => c.name), ['batteries']);
  });
});
