// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Validates a next-generation manifest (the schema is the validator protocol/devnet/generations/generation-manifest.mjs) in one of two modes.
//   release: the schema validator unchanged, against the upstream-pins.json line the manifest names. No placeholder.
//   draft:   status must be "draft"; a field may hold a placeholder string only where DRAFT_PLACEHOLDER_PATHS allows
//            it, and every schema error must sit on such a placeholder. Everything else must already be real.
//            For curve-first-1 release mode also needs the build receipt of build.sh --verify-upstream (receiptErrors).
// Usage: node protocol/generations/validate.mjs [--mode draft|release] [--receipt build-receipt.json] <generation.json>...
//        (default: release)
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {validateGenerationManifest} from '../devnet/generations/generation-manifest.mjs';
import {pinAt, readPins} from '../read-pin.mjs';

export const PINS_FILE = 'protocol/upstream-pins.json';
export const PLACEHOLDER_PREFIX = 'PLACEHOLDER:';
// Values that only exist after source freeze, build or deployment, and the status notes of the fee splitter's
// compiled keys, which stay Devnet placeholders until the treasury and the Vault program ID are fixed.
export const DRAFT_PLACEHOLDER_PATHS = [
  /^\$\.sourceCommit$/,
  /^\$\.programs\.[A-Za-z]+\.(id|elfSha256)$/,
  /^\$\.terms\.fees\.tradeFeeSplit\.(treasuryOwner|vaultProgram)Status$/,
  /^\$\.terms\.feed\.publishersStatus$/,
];

// Keys that stand in for an undecided value and must never reach a release, whatever the annotations say.
export const PLACEHOLDER_KEYS = new Set([
  'DevnetTreasuryP1aceho1der1111111111111111111',
  'DevnetVau1tProgramP1aceho1der111111111111111',
  'DevnetFeedPub1isherP1aceho1der11111111111111',
  // The draft FEED's fixture publisher: its secret is sha256 of a public label (feed-constants.mjs).
  '61QZZ1YDRCEgXcJKdve5EqWuhxTDDvuPr2gQaiFvC5zn',
  '11111111111111111111111111111111',
]);
export const FEED_FIXTURE_PUBLISHER = '61QZZ1YDRCEgXcJKdve5EqWuhxTDDvuPr2gQaiFvC5zn';
const BASE58_KEY = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;
const BUILD_OUTPUT_PATH = /^\$\.programs\.[A-Za-z]+\.elfSha256$/;

// Generation-specific requirements: curve-first-1 carries the fee splitter and the FEED
// price-evidence program (sources/feed), whose publisher key and venue registry are compiled in.
export const GENERATION_REQUIREMENTS = {
  'curve-first-1': {roles: ['feeSplitter', 'feed'], tradeFeeSplit: {lpBps: 8000, treasuryBps: 2000}, feed: true,
    buildReceipt: true},
};

// FEED: exactly one publisher key (base58, never a placeholder in a release), a quote mint, a genesis hash and at
// least two venues with distinct ids and distinct DEX programs.
export function feedErrors(manifest, mode) {
  const feed = manifest?.terms?.feed;
  const path = '$.terms.feed';
  if (feed === null || typeof feed !== 'object') return [`${path}: is required for ${manifest.id}`];
  const errors = [];
  if (!Array.isArray(feed.publishers) || feed.publishers.length !== 1) errors.push(`${path}.publishers: must hold exactly one key`);
  else {
    const key = feed.publishers[0];
    if (typeof key !== 'string' || !BASE58_KEY.test(key)) errors.push(`${path}.publishers[0]: must be a base58 key`);
    else if (mode === 'release' && PLACEHOLDER_KEYS.has(key)) errors.push(`${path}.publishers[0]: is a placeholder key; release mode needs the real publisher`);
  }
  for (const key of ['quoteMint', 'genesisHash']) {
    if (typeof feed[key] !== 'string' || !BASE58_KEY.test(feed[key])) errors.push(`${path}.${key}: must be a base58 value`);
  }
  if (!Number.isInteger(feed.quoteDecimals) || feed.quoteDecimals < 0 || feed.quoteDecimals > 255) errors.push(`${path}.quoteDecimals: must be 0 to 255`);
  const venues = Array.isArray(feed.venues) ? feed.venues : [];
  if (venues.length < 2) errors.push(`${path}.venues: must list at least two venues`);
  const ids = new Set(venues.map(v => v?.id));
  const dexes = new Set(venues.map(v => v?.dexProgram));
  if (ids.size !== venues.length || dexes.size !== venues.length) errors.push(`${path}.venues: ids and DEX programs must be distinct`);
  venues.forEach((v, i) => {
    if (!Number.isInteger(v?.id) || v.id < 1 || v.id > 65535) errors.push(`${path}.venues[${i}].id: must be 1 to 65535`);
    if (typeof v?.dexProgram !== 'string' || !BASE58_KEY.test(v.dexProgram)) errors.push(`${path}.venues[${i}].dexProgram: must be a base58 key`);
  });
  return errors;
}

// Release mode for a generation with `buildReceipt` needs the build-receipt.json of `build.sh --verify-upstream`:
// the upstream proofs replayed and the proof coverage complete, at the manifest's upstream pins.
export function receiptErrors(manifest, receipt) {
  if (!GENERATION_REQUIREMENTS[manifest?.id]?.buildReceipt) return [];
  if (receipt === undefined) return ['receipt: release mode needs the build receipt of build.sh --verify-upstream (--receipt <file>)'];
  const errors = [];
  if (receipt?.generation !== manifest.id) errors.push(`receipt.generation: must be ${manifest.id}`);
  if (receipt?.identityProfile !== 'release') errors.push('receipt.identityProfile: must be release (build.sh --profile release)');
  for (const key of ['percolatorLean', 'leanSvm']) {
    if (receipt?.[key] !== manifest?.upstream?.[key]) errors.push(`receipt.${key}: must equal $.upstream.${key}`);
  }
  if (receipt?.upstreamProofs?.status !== 'replayed') errors.push('receipt.upstreamProofs.status: upstream proofs were not replayed (build.sh --verify-upstream)');
  if (receipt?.proofCoverage?.complete !== true) errors.push('receipt.proofCoverage.complete: proof coverage is not complete');
  if (GENERATION_REQUIREMENTS[manifest.id]?.feed && receipt?.programs?.feed?.sha256 !== manifest?.programs?.feed?.elfSha256) {
    errors.push('receipt.programs.feed.sha256: the release build must have built the FEED ELF $.programs.feed.elfSha256 names');
  }
  return errors;
}

// Errors from the generation's own requirements. Draft mode accepts the placeholder keys; release mode does not.
export function generationErrors(manifest, mode) {
  const required = GENERATION_REQUIREMENTS[manifest?.id];
  if (!required) return [];
  const errors = [];
  for (const role of required.roles) {
    const program = manifest?.programs?.[role];
    if (program === null || typeof program !== 'object') { errors.push(`$.programs.${role}: is required for ${manifest.id}`); continue; }
    for (const key of ['id', 'elfSha256']) if (!(key in program)) errors.push(`$.programs.${role}.${key}: is required for ${manifest.id}`);
  }
  if (required.feed) errors.push(...feedErrors(manifest, mode));
  const split = manifest?.terms?.fees?.tradeFeeSplit;
  const path = '$.terms.fees.tradeFeeSplit';
  if (split === null || typeof split !== 'object') return [...errors, `${path}: is required for ${manifest.id}`];
  for (const [key, value] of Object.entries(required.tradeFeeSplit)) {
    if (split[key] !== value) errors.push(`${path}.${key}: must be ${value} for ${manifest.id}`);
  }
  for (const key of ['treasuryOwner', 'vaultProgram']) {
    const value = split[key];
    if (typeof value !== 'string' || !BASE58_KEY.test(value)) { errors.push(`${path}.${key}: must be a base58 key`); continue; }
    if (mode === 'release' && PLACEHOLDER_KEYS.has(value)) errors.push(`${path}.${key}: is a placeholder key; release mode needs the real value`);
  }
  const vaultId = manifest?.programs?.vault?.id;
  if (typeof split.vaultProgram === 'string' && (mode === 'release' || !isPlaceholder(vaultId)) && split.vaultProgram !== vaultId) {
    errors.push(`${path}.vaultProgram: must equal $.programs.vault.id`);
  }
  return errors;
}

export const isPlaceholder = v => typeof v === 'string' && v.startsWith(PLACEHOLDER_PREFIX) && v.length > PLACEHOLDER_PREFIX.length;

export function placeholderPaths(value, path = '$') {
  if (isPlaceholder(value)) return [path];
  if (value === null || typeof value !== 'object') return [];
  return Object.entries(value).flatMap(([key, child]) => placeholderPaths(child, `${path}.${key}`));
}

// Adapts the dotted upstream-pins.json line (for example "next") to the {commit, compiler} shape the schema validator reads.
export function pinsForLine(manifest, pins) {
  const line = manifest?.upstream?.pinsLine;
  if (manifest?.upstream?.pinsFile !== PINS_FILE || typeof line !== 'string') return undefined;
  try {
    return {commit: pinAt(`${line}.percolatorLean`, pins), compiler: pinAt(`${line}.leanSvm`, pins)};
  } catch {
    return undefined;
  }
}

// `beforeBuild` is for build.sh's own check before it builds: the receipt does not exist yet, and build.sh
// validates it in release mode once written.
export function validate(manifest, {mode = 'release', pins = readPins(), receipt, beforeBuild = false} = {}) {
  if (mode !== 'draft' && mode !== 'release') return [`mode: must be draft or release, got ${mode}`];
  const errors = [];
  if (manifest?.upstream?.pinsFile !== PINS_FILE) errors.push(`$.upstream.pinsFile: must be ${PINS_FILE}`);
  if (typeof manifest?.upstream?.pinsLine !== 'string') errors.push('$.upstream.pinsLine: must name the line in the pins file, for example "next"');
  const schemaErrors = validateGenerationManifest(manifest, {pins: pinsForLine(manifest, pins)});
  const placeholders = placeholderPaths(manifest);

  if (mode === 'release') {
    // The ELF hashes are outputs of the release build itself; before it runs they may only be placeholders.
    const buildOutput = path => beforeBuild && BUILD_OUTPUT_PATH.test(path) && placeholders.includes(path);
    for (const path of placeholders) if (!buildOutput(path)) errors.push(`${path}: is a placeholder; release mode needs the real value`);
    if (manifest?.status === 'draft') errors.push('$.status: release mode rejects a draft');
    const schema = schemaErrors.filter(e => !buildOutput(e.slice(0, e.indexOf(':'))));
    return [...errors, ...schema, ...generationErrors(manifest, mode), ...(beforeBuild ? [] : receiptErrors(manifest, receipt))];
  }

  if (manifest?.status !== 'draft') errors.push('$.status: draft mode accepts only status "draft"');
  for (const path of placeholders) {
    if (!DRAFT_PLACEHOLDER_PATHS.some(pattern => pattern.test(path))) errors.push(`${path}: a placeholder is not allowed here, even in a draft`);
  }
  const tolerated = new Set(placeholders);
  for (const error of schemaErrors) {
    const path = error.slice(0, error.indexOf(':'));
    if (!tolerated.has(path)) errors.push(error);
  }
  return [...errors, ...generationErrors(manifest, mode)];
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const args = process.argv.slice(2);
  let mode = 'release';
  const at = args.indexOf('--mode');
  if (at !== -1) { mode = args[at + 1]; args.splice(at, 2); }
  let receiptFile;
  const r = args.indexOf('--receipt');
  if (r !== -1) { receiptFile = args[r + 1]; args.splice(r, 2); }
  const b = args.indexOf('--before-build');
  const beforeBuild = b !== -1;
  if (beforeBuild) args.splice(b, 1);
  if (args.length === 0) { console.error('Usage: node protocol/generations/validate.mjs [--mode draft|release] [--receipt build-receipt.json | --before-build] <generation.json>...'); process.exit(2); }
  let bad = 0;
  for (const file of args) {
    let errors;
    try {
      const receipt = receiptFile === undefined ? undefined : JSON.parse(readFileSync(receiptFile, 'utf8'));
      errors = validate(JSON.parse(readFileSync(file, 'utf8')), {mode, receipt, beforeBuild});
    }
    catch (error) { errors = [`unreadable: ${error.message}`]; }
    if (errors.length) { bad += 1; console.error(`${file} (${mode})\n  ${errors.join('\n  ')}`); } else console.log(`${file}: ok (${mode})`);
  }
  process.exit(bad ? 1 : 0);
}
