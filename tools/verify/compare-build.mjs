#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Compares a local `build.sh --profile release` receipt with the published release manifest: all seven executable
 * hashes, the build configuration digest, the identity profile, the upstream pins and the proof replay. The receipt
 * itself is not expected to be byte-identical (it records how long the proof replay took).
 *
 * Usage: node tools/verify/compare-build.mjs protocol/.build/generations/curve-first-1/build-receipt.json
 */
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

/** Receipt program key -> manifest key. */
export const ROLES = {core: 'core', vault: 'vault', matcher: 'matcher', oracleAdapter: 'adapter', feeSplitter: 'feeSplitter', launch: 'launch', feed: 'feed'};

/** Rows `{name, ok, detail}` comparing `receipt` with `manifest`. */
export function compare(receipt, manifest) {
  const rows = [];
  const check = (name, ok, detail) => rows.push({name, ok: Boolean(ok), detail});
  check('identity profile is release', receipt.identityProfile === 'release', receipt.identityProfile);
  check('configuration digest equals the release', receipt.configSha256 === manifest.verification.configSha256, receipt.configSha256);
  check('percolator-lean pin', receipt.percolatorLean === manifest.upstream.line.percolatorLean, receipt.percolatorLean);
  check('lean-svm pin', receipt.leanSvm === manifest.upstream.line.leanSvm, receipt.leanSvm);
  check('upstream proofs replayed', receipt.upstreamProofs?.status === 'replayed', receipt.upstreamProofs?.status);
  check('proof coverage complete', receipt.proofCoverage?.complete === true, String(receipt.proofCoverage?.complete));
  for (const [role, key] of Object.entries(ROLES)) {
    const got = receipt.programs?.[role]?.sha256;
    check(`${role} SHA-256 equals the deployed executable`, got === manifest.sha256[key], got ?? 'missing');
  }
  return rows;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const file = process.argv[2];
  if (!file) { console.error('Usage: node tools/verify/compare-build.mjs <build-receipt.json>'); process.exit(2); }
  const manifest = JSON.parse(readFileSync(new URL('../../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json', import.meta.url), 'utf8'));
  const rows = compare(JSON.parse(readFileSync(file, 'utf8')), manifest);
  for (const r of rows) console.log(`${r.ok ? 'ok  ' : 'FAIL'} ${r.name} (${r.detail})`);
  process.exit(rows.every(r => r.ok) ? 0 : 1);
}
