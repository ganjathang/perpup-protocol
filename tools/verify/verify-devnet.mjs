#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Read-only check of the PerpUp v0.2-Alpha deployment on Solana Devnet against the published release manifest and,
 * optionally, against ELF files you built yourself. Sends no transaction and needs no key.
 *
 * For each of the seven programs it reads the program account and its program data account in one call at
 * `finalized` commitment and checks: owner is the upgradeable loader, executable, upgrade authority none, the first
 * `elfBytes` bytes hash to the manifest's SHA-256, every byte after them is zero, and (with --elf-dir) the bytes
 * equal your local build. It also checks the DEX, its vault, the treasury token account and the lookup table.
 *
 * Usage: node tools/verify/verify-devnet.mjs [--url https://api.devnet.solana.com] [--elf-dir protocol/.build/generations/curve-first-1/elf]
 * Exit status 0 when every check passes.
 */
import {createHash} from 'node:crypto';
import {existsSync, readFileSync, realpathSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {Connection, decodeBase58, decodeLookupTable} from '../../client/lib/solana.mjs';
import {LOADER, TOKEN_PROGRAM, associatedTokenAddress, bringupRecord, decodeProgramData, devnetDeployment, dexVaultOf, programDataAddress, tableKeys} from '../../client/lib/perpup.mjs';

const MANIFEST = new URL('../../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json', import.meta.url);
/** Manifest role -> ELF file name written by build.sh. */
export const ELF_NAMES = {core: 'percolator.so', vault: 'percolator_vault.so', matcher: 'oracle_amm_matcher.so', adapter: 'oracle_adapter.so',
  feeSplitter: 'perpup_fee_splitter.so', launch: 'perpup_launch.so', feed: 'perpup_feed.so'};
const sha256 = b => createHash('sha256').update(b).digest('hex');

/** Every check, as `{name, ok, detail}` rows. `conn` is a Connection; `elfDir` is optional. */
export async function verify(conn, {manifest = JSON.parse(readFileSync(MANIFEST, 'utf8')), bringup = bringupRecord(), elfDir = null} = {}) {
  const rows = [];
  const check = (name, ok, detail = '') => rows.push({name, ok: Boolean(ok), detail});
  const genesis = await conn.getGenesisHash();
  check('cluster genesis is Devnet', genesis === manifest.genesisHash, genesis);
  const roles = Object.keys(manifest.programs);
  const programs = await conn.getMultipleAccounts(roles.map(r => manifest.programs[r]), 'finalized');
  const dataKeys = programs.value.map(a => (a && a.owner === LOADER ? programDataAddress(a.data) : null));
  const datas = await conn.getMultipleAccounts(dataKeys.map((k, i) => k ?? manifest.programs[roles[i]]), 'finalized');
  roles.forEach((role, i) => {
    const prog = programs.value[i];
    check(`${role}: program account owned by the upgradeable loader and executable`, prog?.owner === LOADER && prog?.executable, manifest.programs[role]);
    check(`${role}: program data address matches the manifest`, dataKeys[i] === manifest.programData[role], dataKeys[i] ?? 'missing');
    const pd = datas.value[i] && dataKeys[i] ? decodeProgramData(datas.value[i].data) : null;
    check(`${role}: upgrade authority none`, pd && pd.authority === null, pd ? String(pd.authority) : 'missing');
    if (!pd) return;
    const size = manifest.verification.elfBytes[role];
    const elf = pd.bytes.subarray(0, size);
    check(`${role}: on-chain bytes hash to the manifest SHA-256`, sha256(elf) === manifest.sha256[role], sha256(elf));
    check(`${role}: bytes after the ELF are zero`, pd.bytes.subarray(size).every(b => b === 0), `${pd.bytes.length - size} padding bytes`);
    if (elfDir) {
      const file = join(elfDir, ELF_NAMES[role]);
      const local = existsSync(file) ? readFileSync(file) : null;
      check(`${role}: equals your local build ${ELF_NAMES[role]}`, local && local.equals(elf), local ? sha256(local) : 'file missing');
    }
  });
  const ids = devnetDeployment(manifest, bringup);
  const rec = bringup.accounts;
  check('bring-up record matches the release (genesis, DEX, quote mint, treasury owner)', bringup.genesisHash === manifest.genesisHash && rec.dex === manifest.dex &&
    rec.quoteMint === manifest.quoteMint && rec.treasuryOwner === manifest.treasuryOwner, 'protocol/devnet/releases/2026-12-18-curve-first-1-bringup.json');
  check('bring-up record: DEX vault and treasury account are the derived addresses', rec.dexVault === dexVaultOf(ids) &&
    rec.treasuryUsdcAccount === associatedTokenAddress(ids.treasuryOwner, ids.quoteMint), `${rec.dexVault}, ${rec.treasuryUsdcAccount}`);
  const [dex, dexVault, treasury, table] = (await conn.getMultipleAccounts([rec.dex, rec.dexVault, rec.treasuryUsdcAccount, rec.lookupTable.address], 'finalized')).value;
  check('DEX account owned by Core, 136 bytes, quote mint stored', dex?.owner === ids.core && dex.data.length === 136 && dex.data.subarray(8, 40).equals(decodeKey(ids.quoteMint)), rec.dex);
  check('DEX vault is a token account of the quote mint', dexVault?.owner === TOKEN_PROGRAM && dexVault.data.subarray(0, 32).equals(decodeKey(ids.quoteMint)), rec.dexVault);
  check('treasury token account of the treasury owner exists', treasury?.owner === TOKEN_PROGRAM && treasury.data.subarray(32, 64).equals(decodeKey(ids.treasuryOwner)),
    rec.treasuryUsdcAccount);
  const tableAddresses = table ? decodeLookupTable(table.data) : [];
  check('lookup table holds exactly the record\'s 11 keys (the shared Graduate and Claim keys) and is frozen',
    table && JSON.stringify(tableAddresses) === JSON.stringify(rec.lookupTable.keys) && JSON.stringify(rec.lookupTable.keys) === JSON.stringify(tableKeys(ids)) && table.data[21] === 0,
    `${rec.lookupTable.address}, ${tableAddresses.length} keys`);
  return rows;
}

const decodeKey = k => decodeBase58(k, 32);

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const argv = process.argv.slice(2);
  const opt = name => { const i = argv.indexOf(name); return i === -1 ? undefined : argv[i + 1]; };
  verify(new Connection(opt('--url') ?? 'https://api.devnet.solana.com', {commitment: 'finalized'}), {elfDir: opt('--elf-dir') ?? null}).then(rows => {
    for (const r of rows) console.log(`${r.ok ? 'ok  ' : 'FAIL'} ${r.name}${r.detail ? `  (${r.detail})` : ''}`);
    const failed = rows.filter(r => !r.ok).length;
    console.log(failed ? `${failed} check(s) failed` : `all ${rows.length} checks passed`);
    if (rows.some(r => !r.ok && r.name.includes('equals your local build'))) {
      console.log('hint: build.sh --profile draft and --profile release write the same directory (protocol/.build/generations/curve-first-1/elf);'
        + ' after a draft build, run build.sh --profile release again before comparing with --elf-dir');
    }
    process.exit(failed ? 1 : 0);
  }, error => { console.error(error.message); process.exit(1); });
}
