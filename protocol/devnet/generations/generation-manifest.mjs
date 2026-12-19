// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Validator for the generation manifest of a generation (the schema document is not published; this validator is the reference). Dependency-free on purpose.
// Usage: node generation-manifest.mjs <manifest.json>...   (exit 1 when any file is invalid)
import {readFileSync, realpathSync} from 'node:fs';
import {dirname, resolve, sep} from 'node:path';
import {fileURLToPath} from 'node:url';

const REPO_ROOT = realpathSync(resolve(dirname(fileURLToPath(import.meta.url)), '../../..'));

export function loadPins(manifest, repoRoot = REPO_ROOT) {
  const file = manifest?.upstream?.pinsFile;
  if (typeof file !== 'string') return undefined;
  const full = realpathSync(resolve(repoRoot, file));
  if (!full.startsWith(repoRoot + sep)) return undefined;
  return JSON.parse(readFileSync(full, 'utf8'));
}

export const SCHEMA_VERSION = 1;
export const STATUSES = ['draft', 'built', 'deployed', 'immutable', 'frozen', 'retired'];
export const REQUIRED_ROLES = ['core', 'vault', 'matcher', 'launch', 'feed'];

const HEX40 = /^[0-9a-f]{40}$/;
const HEX64 = /^[0-9a-f]{64}$/;
const BASE58 = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;
const ID = /^[a-z0-9][a-z0-9-]{1,63}$/;
const isObject = v => v !== null && typeof v === 'object' && !Array.isArray(v);
const isPositiveInt = v => Number.isSafeInteger(v) && v > 0;
const isNonNegativeInt = v => Number.isSafeInteger(v) && v >= 0;

// `pins` is the parsed pins file (commit, compiler). When given, upstream commits must equal it.
export function validateGenerationManifest(manifest, {pins} = {}) {
  const errors = [];
  const fail = (path, message) => errors.push(`${path}: ${message}`);
  const need = (parent, key, path, check, message) => {
    if (!(key in parent)) return fail(`${path}.${key}`, 'is required');
    if (!check(parent[key])) fail(`${path}.${key}`, message);
  };
  if (!isObject(manifest)) return ['manifest: must be an object'];

  need(manifest, 'schemaVersion', '$', v => v === SCHEMA_VERSION, `must equal ${SCHEMA_VERSION}`);
  need(manifest, 'id', '$', v => typeof v === 'string' && ID.test(v), 'must be a lowercase slug');
  need(manifest, 'label', '$', v => typeof v === 'string' && v.length > 0, 'must be a non-empty string');
  need(manifest, 'status', '$', v => STATUSES.includes(v), `must be one of ${STATUSES.join(', ')}`);
  need(manifest, 'sourceCommit', '$', v => typeof v === 'string' && HEX40.test(v), 'must be a 40-hex PerpUp commit');

  if (!isObject(manifest.upstream)) fail('$.upstream', 'is required and must be an object');
  else {
    const up = manifest.upstream;
    need(up, 'pinsFile', '$.upstream', v => typeof v === 'string' && v.length > 0, 'must name the pins file the generation was built from');
    need(up, 'percolatorLean', '$.upstream', v => typeof v === 'string' && HEX40.test(v), 'must be a 40-hex commit');
    need(up, 'leanSvm', '$.upstream', v => typeof v === 'string' && HEX40.test(v), 'must be a 40-hex commit');
    if (pins === undefined) fail('$.upstream', 'pins file content is required to verify the commits');
    else {
      if (!isObject(pins)) fail('$.upstream.pinsFile', 'pins file is not an object');
      else {
        if (up.percolatorLean !== pins.commit) fail('$.upstream.percolatorLean', 'must equal the commit in the pins file');
        if (up.leanSvm !== pins.compiler) fail('$.upstream.leanSvm', 'must equal the compiler commit in the pins file');
      }
    }
  }

  if (!isObject(manifest.toolchain)) fail('$.toolchain', 'is required and must be an object');
  else {
    const tc = manifest.toolchain;
    need(tc, 'lean', '$.toolchain', v => typeof v === 'string' && /^v\d+\.\d+\.\d+$/.test(v), 'must be an exact Lean version such as v4.36.0 (no suffix)');
    need(tc, 'rust', '$.toolchain', v => typeof v === 'string' && /^(nightly-\d{4}-\d{2}-\d{2}|\d+\.\d+\.\d+)$/.test(v), 'must be an exact Rust toolchain (nightly-YYYY-MM-DD or x.y.z), never a floating channel');
    need(tc, 'agave', '$.toolchain', v => typeof v === 'string' && /^\d+\.\d+\.\d+$/.test(v), 'must be an exact Agave version');
  }

  if (!isObject(manifest.programs) || Object.keys(manifest.programs).length === 0) fail('$.programs', 'is required and must map role to program');
  else {
    for (const role of REQUIRED_ROLES) if (!(role in manifest.programs)) fail(`$.programs.${role}`, 'is required');
    for (const [role, program] of Object.entries(manifest.programs)) {
      const path = `$.programs.${role}`;
      if (!isObject(program)) { fail(path, 'must be an object'); continue; }
      need(program, 'id', path, v => typeof v === 'string' && BASE58.test(v), 'must be a base58 program ID');
      need(program, 'elfSha256', path, v => typeof v === 'string' && HEX64.test(v), 'must be a 64-hex SHA-256');
    }
  }

  if (!isObject(manifest.terms)) fail('$.terms', 'is required and must be an object');
  else {
    const t = manifest.terms;
    need(t, 'fundingTargetUsdc', '$.terms', isPositiveInt, 'must be a positive integer (net Devnet USDC)');
    need(t, 'maxStalenessSlots', '$.terms', isPositiveInt, 'must be a positive integer (slots)');
    if (!isObject(t.fees)) fail('$.terms.fees', 'is required and must be an object');
    else {
      need(t.fees, 'curveFeeBps', '$.terms.fees', v => isNonNegativeInt(v) && v <= 10000, 'must be an integer from 0 to 10000');
      for (const key of ['lockBonusBps']) if (key in t.fees && !(isNonNegativeInt(t.fees[key]) && t.fees[key] <= 10000)) fail(`$.terms.fees.${key}`, 'must be an integer from 0 to 10000');
    }
    for (const key of ['reopenDelaySlots', 'lockPeriodSeconds']) if (key in t && !isPositiveInt(t[key])) fail(`$.terms.${key}`, 'must be a positive integer');
  }

  if (!isObject(manifest.deployment)) fail('$.deployment', 'is required and must be an object (use status "draft" with cluster only before deployment)');
  else {
    const d = manifest.deployment;
    need(d, 'cluster', '$.deployment', v => ['devnet', 'mainnet-beta', 'local'].includes(v), 'must be devnet, mainnet-beta or local');
    if (manifest.status !== 'draft' && manifest.status !== 'built') {
      need(d, 'genesisHash', '$.deployment', v => typeof v === 'string' && BASE58.test(v), 'must be the cluster genesis hash');
      need(d, 'deployedSlot', '$.deployment', isPositiveInt, 'must be the finalized deployment slot');
      need(d, 'signatures', '$.deployment', v => isObject(v) && Object.keys(v).length > 0 && Object.values(v).every(s => typeof s === 'string' && s.length >= 64), 'must map role to deployment signature');
      need(d, 'upgradeAuthority', '$.deployment', v => v === null || (typeof v === 'string' && BASE58.test(v)), 'must be null (revoked) or a public key');
      if (manifest.status === 'immutable' && d.upgradeAuthority !== null) fail('$.deployment.upgradeAuthority', 'must be null when status is immutable');
      if (isObject(d.signatures) && isObject(manifest.programs)) {
        for (const role of Object.keys(manifest.programs)) if (!(role in d.signatures)) fail(`$.deployment.signatures.${role}`, 'is required for every program');
      }
    }
  }
  return errors;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const files = process.argv.slice(2);
  if (files.length === 0) { console.error('Usage: node generation-manifest.mjs <manifest.json>...'); process.exit(2); }
  let bad = 0;
  for (const file of files) {
    let errors;
    try { const manifest = JSON.parse(readFileSync(file, 'utf8')); errors = validateGenerationManifest(manifest, {pins: loadPins(manifest)}); }
    catch (error) { errors = [`unreadable: ${error.message}`]; }
    if (errors.length) { bad += 1; console.error(`${file}\n  ${errors.join('\n  ')}`); } else console.log(`${file}: ok`);
  }
  process.exit(bad ? 1 : 0);
}
