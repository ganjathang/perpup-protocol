// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {fileURLToPath} from 'node:url';

const ROOT = fileURLToPath(new URL('../../', import.meta.url));
const CHECK_SH = join(ROOT, 'conformance/antt/check.sh');
const EXPECTED_MODULES = ['ReopenModel', 'ReopenSuccess', 'ReopenRefusal', 'CollectModel', 'CollectFixtures'];

test('check.sh passes bash syntax check and pins match docs, NOTICE and CI cache key', () => {
  const syntax = spawnSync('bash', ['-n', CHECK_SH], {encoding: 'utf8'});
  assert.equal(syntax.status, 0, syntax.stderr);

  const script = readFileSync(CHECK_SH, 'utf8');
  const readme = readFileSync(join(ROOT, 'conformance/antt/README.md'), 'utf8');
  const upstreamDoc = readFileSync(join(ROOT, 'conformance/UPSTREAM-FIXTURES.md'), 'utf8');
  const proofsDoc = readFileSync(join(ROOT, 'docs/PROOFS.md'), 'utf8');
  const notice = readFileSync(join(ROOT, 'NOTICE'), 'utf8');
  const ci = readFileSync(join(ROOT, '.github/workflows/ci.yml'), 'utf8');

  const rattleRev = script.match(/^RATTLE_REV="([0-9a-f]{40})"$/m)?.[1];
  const svmRev = script.match(/^SVM_ANTT_REV="([0-9a-f]{40})"$/m)?.[1];
  assert.ok(rattleRev, 'check.sh must pin RATTLE_REV');
  assert.ok(svmRev, 'check.sh must pin SVM_ANTT_REV');
  assert.ok(readme.includes(rattleRev), 'RATTLE_REV must match conformance/antt/README.md');
  assert.ok(readme.includes(svmRev), 'SVM_ANTT_REV must match conformance/antt/README.md');
  assert.ok(upstreamDoc.includes(svmRev), 'SVM_ANTT_REV must match conformance/UPSTREAM-FIXTURES.md');
  assert.ok(proofsDoc.includes(rattleRev), 'RATTLE_REV must match docs/PROOFS.md');
  assert.ok(proofsDoc.includes(svmRev), 'SVM_ANTT_REV must match docs/PROOFS.md');
  assert.ok(notice.includes(rattleRev), 'RATTLE_REV must match NOTICE');
  assert.ok(notice.includes(svmRev), 'SVM_ANTT_REV must match NOTICE');
  assert.ok(ci.includes(`key: antt-${rattleRev}-`), 'CI cache key must embed RATTLE_REV');
});

test('check.sh covers all five committed .antt modules', () => {
  const script = readFileSync(CHECK_SH, 'utf8');
  const modulesLine = script.match(/^MODULES=\(([^)]+)\)$/m)?.[1];
  assert.ok(modulesLine, 'check.sh must declare MODULES');
  assert.deepEqual(modulesLine.trim().split(/\s+/), EXPECTED_MODULES);
  for (const mod of EXPECTED_MODULES) {
    assert.ok(existsSync(join(ROOT, 'conformance/antt', `${mod}.antt`)), `missing ${mod}.antt`);
  }
});

test('check.sh fails closed when RATTLE_DIR or SVM_ANTT_DIR does not match the pinned commit', () => {
  const scratch = mkdtempSync(join(tmpdir(), 'perpup-antt-pin-'));
  try {
    const fakeRepo = join(scratch, 'wrong-rattle');
    const workDir = join(scratch, 'work');
    mkdirSync(fakeRepo, {recursive: true});
    const git = (...args) => {
      const r = spawnSync('git', args, {cwd: fakeRepo, encoding: 'utf8'});
      assert.equal(r.status, 0, r.stderr);
    };
    git('init', '-q');
    git('config', 'user.name', 'Test');
    git('config', 'user.email', 'ganjathang@users.noreply.github.com');
    writeFileSync(join(fakeRepo, 'README.md'), 'not rattle\n');
    git('add', 'README.md');
    git('-c', 'commit.gpgsign=false', 'commit', '-q', '-m', 'wrong commit');

    const baseEnv = {...process.env};
    delete baseEnv.RATTLE_DIR;
    delete baseEnv.SVM_ANTT_DIR;
    delete baseEnv.ANTT_BIN;
    delete baseEnv.ANTT_CACHE_BIN;

    const badRattle = spawnSync('bash', [CHECK_SH], {
      env: {...baseEnv, ANTT_WORK_DIR: workDir, RATTLE_DIR: fakeRepo},
      encoding: 'utf8',
    });
    assert.equal(badRattle.status, 1);
    assert.match(badRattle.stderr, /rattle commit mismatch/);

    const badSvm = spawnSync('bash', [CHECK_SH], {
      env: {...baseEnv, ANTT_WORK_DIR: workDir, SVM_ANTT_DIR: fakeRepo},
      encoding: 'utf8',
    });
    assert.equal(badSvm.status, 1);
    assert.match(badSvm.stderr, /svm-antt commit mismatch/);
  } finally {
    rmSync(scratch, {recursive: true, force: true});
  }
});
