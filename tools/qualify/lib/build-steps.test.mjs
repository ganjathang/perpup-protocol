// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {describe, it} from 'node:test';
import {StepFailure, bashArray, expectedDigest, executablesOf, proofTargets, receiptProblems, upstreamTargets} from './build-steps.mjs';

const BUILD_SH = readFileSync(new URL('../../../protocol/generations/curve-first-1/build.sh', import.meta.url), 'utf8');
const PINS = {commit: 'a'.repeat(40), leanSvm: 'b'.repeat(40)};
const H = 'c'.repeat(64);
const good = () => ({identityProfile: 'draft', percolatorLean: PINS.commit, leanSvm: PINS.leanSvm, upstreamProofs: {status: 'replayed'}, proofCoverage: {complete: true},
  programs: {
    core: {matchesUpstreamCertified: true, upstreamCertifiedProved: true, sha256: H, size: 1}, vault: {matchesUpstreamCertified: true, upstreamCertifiedProved: true, sha256: H, size: 1},
    matcher: {matchesUpstreamCertified: true, upstreamCertifiedProved: true, sha256: H, size: 1}, oracleAdapter: {matchesUpstreamCertified: true, upstreamCertifiedProved: true, sha256: H, size: 1},
    feeSplitter: {sha256: H, size: 1}, launch: {sha256: H, size: 1, certified: true}, feed: {sha256: H, size: 1, certified: true}}});

describe('following build.sh', () => {
  it('reads the four upstream targets and the proof targets from the real build.sh', () => {
    const targets = upstreamTargets(BUILD_SH);
    assert.deepEqual(targets.map(t => t.role), ['core', 'vault', 'matcher', 'oracleAdapter']);
    assert.equal(targets[0].module, 'Percolator.Core.Dispatch');
    assert.equal(targets[3].file, 'oracle_adapter.so');
    const proofs = proofTargets(BUILD_SH);
    assert.ok(proofs.includes('Percolator') && proofs.includes('Percolator.Verify.TypedHygieneCheck'));
    assert.ok(proofs.length >= 14);
  });
  it('fails loudly, rather than returning nothing, when build.sh no longer has the arrays', () => {
    assert.throws(() => bashArray('echo hi', 'targets'), StepFailure);
    assert.throws(() => upstreamTargets('targets=(\n  a:b\n)\n'), /four role/);
  });
});

describe('expectedDigest', () => {
  const index = 'def CertifiedTarget.expectedDigest : CertifiedTarget → String\n  | .core => "' + 'a'.repeat(64) + '"\n  | .vault => "' + 'b'.repeat(64) + '"\n\ndef other := 1\n  | .matcher => "' + 'c'.repeat(64) + '"\n';
  it('reads the digest of a target inside the function block only', () => {
    assert.equal(expectedDigest(index, 'core'), 'a'.repeat(64));
    assert.equal(expectedDigest(index, 'vault'), 'b'.repeat(64));
    assert.equal(expectedDigest(index, 'matcher'), '');
    assert.equal(expectedDigest('nothing', 'core'), '');
  });
});

describe('receiptProblems', () => {
  it('accepts a complete receipt', () => assert.deepEqual(receiptProblems(good(), PINS, {verifyUpstream: true}), []));
  it('rejects a draft that did not replay the upstream proofs when it must have', () => {
    const r = good(); r.upstreamProofs.status = 'skipped';
    assert.match(receiptProblems(r, PINS, {verifyUpstream: true}).join(), /upstream proofs status skipped/);
    assert.deepEqual(receiptProblems(r, PINS, {verifyUpstream: false}), []);
  });
  it('rejects incomplete coverage, other pins, an uncertified PerpUp program and a digest mismatch', () => {
    const r = good();
    r.proofCoverage.complete = false; r.leanSvm = 'd'.repeat(40); r.launch = undefined; r.programs.launch.certified = false; r.programs.core.matchesUpstreamCertified = false;
    const text = receiptProblems(r, PINS, {verifyUpstream: true}).join('\n');
    for (const part of ['coverage', 'receipt leanSvm', 'launch is not certified', 'core does not equal']) assert.ok(text.includes(part), part);
  });
  it('rejects a missing program row and a digest that was not proved in the run', () => {
    const r = good(); delete r.programs.feed; r.programs.vault.upstreamCertifiedProved = false;
    const text = receiptProblems(r, PINS, {verifyUpstream: true}).join('\n');
    assert.match(text, /no built feed/);
    assert.match(text, /vault digest was not proved/);
  });
  it('lists the sizes and hashes of the seven programs', () => assert.equal(Object.keys(executablesOf(good())).length, 7));
});
