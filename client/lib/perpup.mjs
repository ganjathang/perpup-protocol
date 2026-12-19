// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * PerpUp v0.2-Alpha (generation `curve-first-1`) for the standalone client: the deployment's identities, every
 * address a curve uses, and the instructions of the Launch, FEED, fee splitter and the upstream Core calls an exit
 * needs. Instruction layouts come from the generation's own builders (`release/rehearse-lib.mjs` and
 * `release/rehearse-market.mjs`, the same code the release rehearsal ran); this module only adds addresses and the
 * standard SPL Token, Associated Token, System, Compute Budget and Address Lookup Table instructions.
 */
import {readFileSync} from 'node:fs';
import {LAUNCH_OP, RENT_SYSVAR, SYSTEM_PROGRAM, TOKEN_PROGRAM, accounts, data, globalTableKeys} from '../../protocol/generations/curve-first-1/release/rehearse-lib.mjs';
import {GRADUATE_CU_LIMIT, MIGRATION_TAGS, feedSeeds, ix, recordSeeds} from '../../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {decodeBase58, encodeBase58, findProgramAddress} from './solana.mjs';

export {GRADUATE_CU_LIMIT, LAUNCH_OP, RENT_SYSVAR, SYSTEM_PROGRAM, TOKEN_PROGRAM};
export const ATA_PROGRAM = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
export const ALT_PROGRAM = 'AddressLookupTab1e1111111111111111111111111';
export const LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111';
export const CLOCK_SYSVAR = 'SysvarC1ock11111111111111111111111111111111';

const MANIFEST = new URL('../../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json', import.meta.url);
const GENERATION = new URL('../../protocol/generations/curve-first-1/generation.json', import.meta.url);
const BRINGUP = new URL('../../protocol/devnet/releases/2026-12-18-curve-first-1-bringup.json', import.meta.url);

/** The published Devnet bring-up record: DEX, DEX vault, treasury token account and the global lookup table. */
export const bringupRecord = () => JSON.parse(readFileSync(BRINGUP, 'utf8'));

/** The generation's terms (fees, target, delays) as built. */
export const generation = JSON.parse(readFileSync(GENERATION, 'utf8'));

/**
 * The Devnet deployment of PerpUp v0.2-Alpha: program ids, DEX, quote mint, treasury owner, publisher, and the
 * Devnet accounts created once after deployment (DEX vault, treasury token account, global lookup table).
 */
export function devnetDeployment(manifest = JSON.parse(readFileSync(MANIFEST, 'utf8')), bringup = bringupRecord()) {
  const p = manifest.programs;
  if (bringup.genesisHash !== manifest.genesisHash || bringup.accounts.dex !== manifest.dex) throw new Error('the bring-up record does not belong to this release');
  return {
    cluster: 'devnet', genesisHash: manifest.genesisHash,
    launch: p.launch, core: p.core, adapter: p.adapter, vault: p.vault, matcher: p.matcher, splitter: p.feeSplitter, feed: p.feed,
    dex: manifest.dex, quoteMint: manifest.quoteMint, treasuryOwner: manifest.treasuryOwner, feedPublisher: manifest.feedPublisher,
    globalTable: bringup.accounts.lookupTable.address, treasuryAccount: bringup.accounts.treasuryUsdcAccount,
  };
}

/** Identities of a local build receipt (`build-receipt.json`), for the rehearsal. */
export const receiptDeployment = receipt => ({cluster: 'local', ...receipt.identities, globalTable: null});

const key = k => decodeBase58(k, 32);
const pda = (seeds, program) => findProgramAddress(seeds, program).address;

/** The DEX vault token account of Core: `["dvlt", dex]` under Core. */
export const dexVaultOf = ids => pda([Buffer.from('dvlt'), key(ids.dex)], ids.core);

/** Associated token account of `owner` for `mint` (classic SPL Token). */
export const associatedTokenAddress = (owner, mint) => pda([key(owner), key(TOKEN_PROGRAM), key(mint)], ATA_PROGRAM);

/** Curve, share mint and escrow of a Mainnet `mint` (base58) under the Launch. */
export function curveFor(ids, mint) {
  const mintBytes = key(mint);
  const curve = pda([Buffer.from('curv'), mintBytes], ids.launch);
  const sub = tag => pda([Buffer.from(tag), key(curve)], ids.launch);
  return {mint: mintBytes, mintBase58: mint, curve, shares: sub('shar'), escrow: sub('escr')};
}

/** Every account Graduate creates for a curve, plus the Adapter's oracle authority, the Vault authority and the splitter PDA. */
export function migrationFor(ids, c) {
  const curve = key(c.curve);
  const m = Object.fromEntries(Object.entries(MIGRATION_TAGS).map(([k, tag]) => [k, pda([Buffer.from(tag), curve], ids.launch)]));
  m.oracle = pda([Buffer.from('orac'), key(m.adapter)], ids.adapter);
  m.vaultAuth = pda([Buffer.from('pvlt'), key(m.vault)], ids.vault);
  m.recipient = pda([Buffer.from('fees'), key(m.market), key(m.vault)], ids.splitter);
  return m;
}

/** FEED's evidence record of `mint` for venue id `venue`, and its market feed. */
export const recordFor = (ids, mint, venue) => pda(recordSeeds(key(mint), venue), ids.feed);
export const marketFeedFor = (ids, mint) => pda(feedSeeds(key(mint)), ids.feed);

/** The 11 keys of the global lookup table Graduate and Claim share; a transaction loads those it names (Graduate 10, Claim 8). */
export const tableKeys = ids => globalTableKeys(ids);

/** Decoded curve account (layout in docs/ACCOUNTS.md). */
export function decodeCurveAccount(d) {
  if (d.subarray(0, 8).toString('latin1') !== 'PUCURVE1') throw new Error('not a curve account');
  const u64 = o => d.readBigUInt64LE(o);
  const k = o => encodeBase58(d.subarray(o, o + 32));
  const graduated = d[8] === 2;
  return {phase: ['open', 'frozen', 'graduated'][d[8]] ?? `unknown(${d[8]})`, phaseCode: d[8], bump: d[9], reopened: d[10] === 1, splitBump: d[11],
    mint: k(16), shares: k(48), escrow: k(80), vQuote: u64(112), vShares: u64(120), reserve: u64(128), frozenAt: u64(136), graduatedAt: u64(144),
    market: graduated ? k(152) : null, vault: graduated ? k(184) : null, receipt: graduated ? k(216) : null, portfolio: graduated ? k(248) : null,
    marketId: graduated ? u64(280) : null};
}

const meta = (pubkey, isSigner, isWritable) => ({pubkey, isSigner, isWritable});
const u64le = v => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };

/** Instruction builders. Every address is base58; amounts are bigint atoms. */
export const build = {
  open: (ids, payer, c) => ({programId: ids.launch, keys: accounts.open(payer, c, ids.quoteMint), data: data.open(c.mint)}),
  buy: (ids, owner, ownerShares, ownerQuote, c, treasury, amount, minShares) =>
    ({programId: ids.launch, keys: accounts.trade(owner, ownerShares, ownerQuote, c, ids.quoteMint, treasury), data: data.buy(amount, minShares)}),
  sell: (ids, owner, ownerShares, ownerQuote, c, treasury, shares, minQuote, flags = 0) =>
    ({programId: ids.launch, keys: accounts.trade(owner, ownerShares, ownerQuote, c, ids.quoteMint, treasury), data: data.sell(shares, minQuote, flags)}),
  reopen: (ids, c) => ({programId: ids.launch, keys: accounts.reopen(c), data: data.reopen()}),
  aggregate: (ids, payer, feed, a, b) => ix.aggregate(ids.feed, payer, feed, a, b),
  graduate: (ids, payer, c, m, ev) => ix.graduate({...ids, dexVault: dexVaultOf(ids)}, payer, c, m, ev),
  claim: (ids, holder, c, m, treasury, shares, minQuote, marketFeed = null, flags = 0) => {
    const i = ix.claim({...ids, dexVault: dexVaultOf(ids)}, holder, c, m, treasury, shares, minQuote, marketFeed);
    i.data[17] = flags;
    return i;
  },
  splitterCrank: (ids, m, treasury, bump) => ix.splitterCrank({...ids, dexVault: dexVaultOf(ids)}, m, treasury, bump),
  adapterCrank: (ids, m, feed) => ix.adapterCrank(ids, m, feed),
  refreshLeg: (ids, m, portfolio) => ix.refreshLeg({...ids, dexVault: dexVaultOf(ids)}, m, portfolio),
  startWindDown: (ids, m, caller) => ix.startWindDown(ids, m, caller),
  clearDeadLeg: (ids, m, portfolio) => ix.clearDeadLeg(ids, m, portfolio),
  resolveMarket: (ids, m) => ix.resolveMarket(ids, m),
  claimResolved: (ids, m, portfolio) => ix.claimResolved(ids, m, portfolio),
  computeLimit: units => ix.computeLimit(units),
  /** Associated token account, created only if missing (ATA program `CreateIdempotent`). */
  createAta: (payer, owner, mint) => ({programId: ATA_PROGRAM, data: Buffer.from([1]), keys: [meta(payer, true, true),
    meta(associatedTokenAddress(owner, mint), false, true), meta(owner, false, false), meta(mint, false, false),
    meta(SYSTEM_PROGRAM, false, false), meta(TOKEN_PROGRAM, false, false)]}),
  transfer: (from, to, lamports) => ({programId: SYSTEM_PROGRAM, keys: [meta(from, true, true), meta(to, false, true)],
    data: Buffer.concat([Buffer.from([2, 0, 0, 0]), u64le(lamports)])}),
  createAccount: (from, account, lamports, space, owner) => ({programId: SYSTEM_PROGRAM, keys: [meta(from, true, true), meta(account, true, true)],
    data: Buffer.concat([Buffer.from([0, 0, 0, 0]), u64le(lamports), u64le(space), key(owner)])}),
  /** SPL Token `InitializeAccount3` (owner in data). */
  initTokenAccount: (account, mint, owner) => ({programId: TOKEN_PROGRAM, keys: [meta(account, false, true), meta(mint, false, false)],
    data: Buffer.concat([Buffer.from([18]), key(owner)])}),
  /** SPL Token `MintTo` signed by the mint authority. */
  mintTo: (mint, dest, authority, amount) => ({programId: TOKEN_PROGRAM, keys: [meta(mint, false, true), meta(dest, false, true), meta(authority, true, false)],
    data: Buffer.concat([Buffer.from([7]), u64le(amount)])}),
  /** Address Lookup Table: create at `["authority", recentSlot]`, extend, freeze. */
  createLookupTable: (authority, payer, recentSlot) => {
    const {address, bump} = findProgramAddress([key(authority), u64le(recentSlot)], ALT_PROGRAM);
    return {table: address, instruction: {programId: ALT_PROGRAM, keys: [meta(address, false, true), meta(authority, true, false), meta(payer, true, true),
      meta(SYSTEM_PROGRAM, false, false)], data: Buffer.concat([Buffer.from([0, 0, 0, 0]), u64le(recentSlot), Buffer.from([bump])])}};
  },
  extendLookupTable: (table, authority, payer, addresses) => ({programId: ALT_PROGRAM, keys: [meta(table, false, true), meta(authority, true, false),
    meta(payer, true, true), meta(SYSTEM_PROGRAM, false, false)],
  data: Buffer.concat([Buffer.from([2, 0, 0, 0]), u64le(addresses.length), ...addresses.map(key)])}),
  freezeLookupTable: (table, authority) => ({programId: ALT_PROGRAM, keys: [meta(table, false, true), meta(authority, true, false)], data: Buffer.from([1, 0, 0, 0])}),
};

/** SPL token account amount and mint supply readers. */
export const tokenAmount = d => d.readBigUInt64LE(64);
export const mintSupply = d => d.readBigUInt64LE(36);

/** Upgradeable-loader program data: `{authority, bytes}` (authority null when immutable). */
export function decodeProgramData(d) {
  if (d.readUInt32LE(0) !== 3) throw new Error('not a program data account');
  return {slot: d.readBigUInt64LE(4), authority: d[12] === 1 ? encodeBase58(d.subarray(13, 45)) : null, bytes: d.subarray(45)};
}

/** Program account → its program data address. */
export function programDataAddress(d) {
  if (d.readUInt32LE(0) !== 2) throw new Error('not a program account');
  return encodeBase58(d.subarray(4, 36));
}
