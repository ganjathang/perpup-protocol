#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Read-only check of the PerpUp Generation 1 (v0.2.0-alpha) deployment on Solana Devnet against the published
 * release manifest (`protocol/devnet/releases/2026-12-19-g0001-devnet.json`) and, optionally, against ELF files
 * you built yourself. Sends no transaction and needs no key.
 *
 * For each of the five programs it reads the program account and its program data account at `finalized` commitment
 * and checks: owner is the upgradeable loader, executable, program data owner is the upgradeable loader with valid
 * header and upgrade authority none, the first `elfBytes` bytes hash to the manifest's SHA-256, every trailing byte
 * is zero, and (with --elf-dir) the bytes equal your local build. It also checks the Core DEX account (magic,
 * decimals, quote mint, vault PDA) and its derived quote-mint token account (size, mint, self-owner, initialized).
 *
 * Usage: node tools/verify/verify-g1-devnet.mjs [--url https://api.devnet.solana.com] [--elf-dir DIR]
 * Exit status 0 when every check passes, 1 on verification or RPC failure, 2 on invalid arguments.
 */
import {createHash} from 'node:crypto';
import {readFileSync, realpathSync, statSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {Connection, decodeBase58, encodeBase58} from '../../client/lib/solana.mjs';
import {LOADER, TOKEN_PROGRAM, dexVaultOf} from '../../client/lib/perpup.mjs';

const MANIFEST = new URL('../../protocol/devnet/releases/2026-12-19-g0001-devnet.json', import.meta.url);
const USAGE = 'Usage: node tools/verify/verify-g1-devnet.mjs [--url https://api.devnet.solana.com] [--elf-dir DIR]';

/** Manifest role -> identity key in `manifest.identities`. */
export const G1_IDENTITY_KEYS = {
  core: 'CORE_PROGRAM',
  adapter: 'ADAPTER_PROGRAM',
  matcher: 'MATCHER_PROGRAM',
  feed: 'FEED_PROGRAM',
  launch: 'LAUNCH_PROGRAM',
};

/** Manifest role -> ELF filename produced by the G1 build. */
export const G1_ELF_NAMES = {
  core: 'core.so',
  adapter: 'adapter.so',
  matcher: 'matcher.so',
  feed: 'perpup_feed.so',
  launch: 'launch.so',
};

/** Exact deployed ELF byte lengths for the five Generation 1 Devnet executables. */
export const G1_ELF_BYTES = {
  core: 113584,
  adapter: 25072,
  matcher: 35392,
  feed: 17848,
  launch: 109752,
};

const sha256 = b => createHash('sha256').update(b).digest('hex');
const decodeKey = k => decodeBase58(k, 32);

function safeProgramDataAddress(account) {
  if (!account || account.owner !== LOADER || !Buffer.isBuffer(account.data)) return null;
  if (account.data.length < 36 || account.data.readUInt32LE(0) !== 2) return null;
  return encodeBase58(account.data.subarray(4, 36));
}

function safeDecodeProgramData(account) {
  if (!account || account.owner !== LOADER || !Buffer.isBuffer(account.data)) return null;
  const d = account.data;
  if (d.length < 45 || d.readUInt32LE(0) !== 3) return null;
  const tag = d[12];
  if (tag !== 0 && tag !== 1) return null;
  return {
    authority: tag === 1 ? encodeBase58(d.subarray(13, 45)) : null,
    bytes: d.subarray(45),
  };
}

/** Parse CLI flags strictly so missing values or typos never pass silently. */
export function parseCliArgs(argv) {
  let url = 'https://api.devnet.solana.com';
  let elfDir = null;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '--url' || arg === '--elf-dir') {
      const value = argv[i + 1];
      if (!value || value.startsWith('--')) throw new Error(`Missing value for ${arg}\n${USAGE}`);
      if (arg === '--url') url = value;
      else elfDir = value;
      i += 1;
    } else {
      throw new Error(`Unknown argument: ${arg}\n${USAGE}`);
    }
  }
  return {url, elfDir};
}

/** Every check, as `{name, ok, detail}` rows. `conn` is a Connection; `elfDir` is optional. */
export async function verifyG1(conn, {
  manifest = JSON.parse(readFileSync(MANIFEST, 'utf8')),
  elfDir = null,
  elfBytes = G1_ELF_BYTES,
} = {}) {
  const rows = [];
  const check = (name, ok, detail = '') => rows.push({name, ok: Boolean(ok), detail});
  const genesis = await conn.getGenesisHash();
  check('cluster genesis is Devnet', genesis === manifest.genesisHash, genesis);

  const roles = Object.keys(G1_IDENTITY_KEYS);
  const programIds = roles.map(r => manifest.identities[G1_IDENTITY_KEYS[r]]);
  const programs = await conn.getMultipleAccounts(programIds, 'finalized');
  const dataKeys = programs.value.map(safeProgramDataAddress);
  const datas = await conn.getMultipleAccounts(dataKeys.map((k, i) => k ?? programIds[i]), 'finalized');

  roles.forEach((role, i) => {
    const programId = programIds[i];
    const prog = programs.value[i];
    const validProg = prog?.owner === LOADER && prog?.executable && Boolean(dataKeys[i]);
    check(`${role}: program account owned by the upgradeable loader and executable`, validProg, programId);
    const pd = dataKeys[i] ? safeDecodeProgramData(datas.value[i]) : null;
    check(`${role}: upgrade authority none`, pd !== null && pd.authority === null, pd ? String(pd.authority) : 'missing or invalid');
    if (!pd) return;
    const size = elfBytes[role];
    const enoughBytes = Number.isInteger(size) && size > 0 && pd.bytes.length >= size;
    if (!enoughBytes) {
      check(`${role}: on-chain bytes hash to the manifest SHA-256`, false, `expected at least ${size} bytes, got ${pd.bytes.length}`);
      return;
    }
    const elf = pd.bytes.subarray(0, size);
    check(`${role}: on-chain bytes hash to the manifest SHA-256`, sha256(elf) === manifest.sha256[role], sha256(elf));
    check(`${role}: bytes after the ELF are zero`, pd.bytes.subarray(size).every(b => b === 0), `${pd.bytes.length - size} padding bytes`);
    if (elfDir) {
      const file = join(elfDir, G1_ELF_NAMES[role]);
      const isFile = statSync(file, {throwIfNoEntry: false})?.isFile() ?? false;
      const local = isFile ? readFileSync(file) : null;
      check(`${role}: equals your local build ${G1_ELF_NAMES[role]}`, local && local.equals(elf), local ? sha256(local) : 'file missing or not a regular file');
    }
  });

  const coreId = manifest.identities.CORE_PROGRAM;
  const dexId = manifest.identities.DEX;
  const dexVaultId = dexVaultOf({core: coreId, dex: dexId});
  const quoteKey = decodeKey(manifest.quoteMint);
  const dexVaultKey = decodeKey(dexVaultId);
  const [dex, dexVault] = (await conn.getMultipleAccounts([dexId, dexVaultId], 'finalized')).value;
  const dexOk = dex?.owner === coreId
    && Buffer.isBuffer(dex.data)
    && dex.data.length === 136
    && dex.data.subarray(0, 4).toString('latin1') === 'PDEX'
    && dex.data[6] === 6
    && dex.data.subarray(8, 40).equals(quoteKey)
    && dex.data.subarray(40, 72).equals(dexVaultKey);
  check('DEX account owned by Core, 136 bytes, PDEX, 6 decimals, quote mint and vault PDA stored', dexOk, dexId);
  const vaultOk = dexVault?.owner === TOKEN_PROGRAM
    && Buffer.isBuffer(dexVault.data)
    && dexVault.data.length === 165
    && dexVault.data.subarray(0, 32).equals(quoteKey)
    && dexVault.data.subarray(32, 64).equals(dexVaultKey)
    && dexVault.data[108] === 1;
  check('DEX vault is an initialized quote-mint token account owned by itself', vaultOk, dexVaultId);
  return rows;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  let options;
  try {
    options = parseCliArgs(process.argv.slice(2));
  } catch (error) {
    console.error(error.message);
    process.exit(2);
  }
  verifyG1(new Connection(options.url, {commitment: 'finalized'}), {elfDir: options.elfDir}).then(rows => {
    for (const r of rows) console.log(`${r.ok ? 'ok  ' : 'FAIL'} ${r.name}${r.detail ? `  (${r.detail})` : ''}`);
    const failed = rows.filter(r => !r.ok).length;
    console.log(failed ? `${failed} check(s) failed` : `all ${rows.length} checks passed`);
    process.exit(failed ? 1 : 0);
  }, error => { console.error(error.message); process.exit(1); });
}
