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
const EXPECTED_MODULES = [
  'ReopenModel',
  'ReopenSuccess',
  'ReopenRefusal',
  'CollectModel',
  'CollectFixtures',
  'G2SettlePositionedModel',
  'G2ForwardPricingModel',
  'G2TwoHopAggregateModel',
  'G2UnderfundedResetModel',
];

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

test('check.sh covers all nine committed .antt modules', () => {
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

test('check.sh output validator accepts clean 10-module report and rejects holes or forged counts', () => {
  const script = readFileSync(CHECK_SH, 'utf8');
  const match = script.match(/# ANTT_OUTPUT_VALIDATOR_START\nprintf '%s\\n' "\$OUTPUT" \| node -e '([\s\S]*?)' "\$EXPECTED_DECLS" "\$\{MODULES\[@\]\}"\n# ANTT_OUTPUT_VALIDATOR_END/);
  assert.ok(match, 'check.sh must delimit the output validator block');
  const validatorCode = match[1];
  const expectedDecls = script.match(/^EXPECTED_DECLS=(\d+)$/m)?.[1];
  assert.ok(expectedDecls, 'check.sh must pin EXPECTED_DECLS');

  const runValidator = text =>
    spawnSync(process.execPath, ['-e', validatorCode, expectedDecls, ...EXPECTED_MODULES], {
      input: text,
      encoding: 'utf8',
    });

  const expectedNum = Number(expectedDecls);
  const perMod = Math.floor(expectedNum / (EXPECTED_MODULES.length + 1));
  const rem = expectedNum - perMod * (EXPECTED_MODULES.length + 1);
  const cleanLines = [...EXPECTED_MODULES, 'Lib'].map(
    (m, i) => `src/${m}.antt: ${perMod + (i === 0 ? rem : 0)} declaration(s) admitted, 0 rejected, 0 with holes`,
  );
  cleanLines.push(
    `antt-project.json: 1 library checked together: ${EXPECTED_MODULES.length + 1} module(s), ${expectedDecls} declaration(s) admitted, 0 not, in 0.67 s`,
  );
  assert.equal(runValidator(cleanLines.join('\n')).status, 0);

  // Rejects `N with holes` even if summary count matches.
  const withHoles = cleanLines
    .join('\n')
    .replace('0 with holes', '1 with holes');
  assert.equal(runValidator(withHoles).status, 1);

  // Rejects isolated `279 declarations` without exact module & summary lines.
  assert.equal(runValidator(`${expectedDecls} declarations`).status, 1);

  // Rejects missing module admission line.
  assert.equal(runValidator(cleanLines.slice(1).join('\n')).status, 1);

  // Rejects per-module sum mismatch against summary.
  const badSum = cleanLines.join('\n').replace(
    `src/${EXPECTED_MODULES[0]}.antt: ${perMod + rem}`,
    `src/${EXPECTED_MODULES[0]}.antt: ${perMod + rem + 1}`,
  );
  assert.equal(runValidator(badSum).status, 1);

  // Rejects drifted total count.
  const drifted = cleanLines.join('\n').replace(
    `${expectedDecls} declaration(s) admitted`,
    `${expectedNum + 1} declaration(s) admitted`,
  );
  assert.equal(runValidator(drifted).status, 1);
});

test('check.sh refuses unexpected non-git destination and ANTT_BIN SHA-256 mismatch', () => {
  const scratch = mkdtempSync(join(tmpdir(), 'perpup-antt-guard-'));
  try {
    const workDir = join(scratch, 'work');
    mkdirSync(join(workDir, 'rattle-src', 'rattle'), {recursive: true});
    const baseEnv = {...process.env};
    delete baseEnv.RATTLE_DIR;
    delete baseEnv.SVM_ANTT_DIR;
    delete baseEnv.ANTT_BIN;
    delete baseEnv.ANTT_BIN_SHA256;
    delete baseEnv.ANTT_CACHE_BIN;

    const nonGit = spawnSync('bash', [CHECK_SH], {
      env: {...baseEnv, ANTT_WORK_DIR: workDir},
      encoding: 'utf8',
    });
    assert.equal(nonGit.status, 1);
    assert.match(nonGit.stderr, /without a git directory/);

    const fakeBin = join(scratch, 'fake-antt');
    writeFileSync(fakeBin, '#!/bin/sh\nexit 0\n', {mode: 0o755});
    const badSha = spawnSync('bash', [CHECK_SH], {
      env: {
        ...baseEnv,
        ANTT_WORK_DIR: workDir,
        ANTT_BIN: fakeBin,
        ANTT_BIN_SHA256: '0'.repeat(64),
      },
      encoding: 'utf8',
    });
    assert.equal(badSha.status, 1);
    assert.match(badSha.stderr, /SHA-256 mismatch/);
  } finally {
    rmSync(scratch, {recursive: true, force: true});
  }
});
