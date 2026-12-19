// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Pure parts of the release rehearsal (not published; rehearsal/rehearse.mjs at the repository root is its public port): the curve arithmetic every balance assertion is recomputed from (the Launch's
// curve rules), the Launch instruction layouts, curve-state decoding, genesis-account fixtures and the validator
// argument list. No I/O.
import { findProgramAddress } from '../publisher/src/message.mjs';
import { base58Decode, base58Encode } from '../sources/launch/gen-terms.mjs';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

export const BPS = 10_000n;
export const LAUNCH_OP = { open: 0, buy: 1, sell: 3, reopen: 5, graduate: 6, claim: 7 };
export const LAUNCH_ERR = { badState: 900, badAccount: 901, badAmount: 902, belowMinimum: 903, tooEarly: 909, dust: 911 };
export const CURVE = { size: 288, phase: 8, reopened: 10, mint: 16, shareMint: 48, escrow: 80, vQuote: 112, vShares: 120, reserve: 128, frozenAt: 136 };
export const PHASE = { open: 0, frozen: 1, graduated: 2 };
export const TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
export const SYSTEM_PROGRAM = '11111111111111111111111111111111';
export const RENT_SYSVAR = 'SysvarRent111111111111111111111111111111111';
export const DEX_SIZE = 136;

const md = (a, b, d) => (a * b) / d;
const mdCeil = (a, b, d) => (a * b + d - 1n) / d;
// A trade never changes the reopened flag: the state after a quote carries it, so quotes can be chained.
const carried = s => (s.reopened === undefined ? {} : { reopened: s.reopened });

/**
 * Buy of `gross` quote atoms at curve state s = {vQuote, vShares, reserve, reopened}: what the buyer pays and receives.
 * `reachesTarget`: the reserve equals the target afterwards. `freezes`: the curve also enters Frozen, which after a
 * Reopen (`s.reopened` set) only the 12-account Buy with valid evidence does (`evidence`); the 9-account Buy then
 * leaves the curve Open at the target (Launch.lean freezeUnlessReopened).
 */
export function buyQuote(s, gross, { feeBps, target }, { evidence = false } = {}) {
  const spend = [md(gross, BPS, BPS + feeBps), target - s.reserve].reduce((a, b) => (a < b ? a : b));
  const fee = mdCeil(spend, feeBps, BPS);
  const shares = md(spend, s.vShares, s.vQuote + spend);
  const reachesTarget = s.reserve + spend === target;
  return { spend, fee, shares, paid: spend + fee,
    after: { vQuote: s.vQuote + spend, vShares: s.vShares - shares, reserve: s.reserve + spend, ...carried(s) },
    reachesTarget, freezes: reachesTarget && (!s.reopened || evidence) };
}

/** Gross amount that fills the curve exactly to the target (the Launch tests' `fill`). */
export const fillGross = (s, { feeBps, target }) => mdCeil(target - s.reserve, BPS + feeBps, BPS) + 1n;

/** Sale of `shares` with `supply` outstanding: the last share takes the whole reserve; a zero output carries no fee. */
export function sellQuote(s, shares, supply, { feeBps }) {
  const output = shares === supply ? s.reserve : md(shares, s.vQuote, s.vShares + shares);
  const fee = output > 0n ? [mdCeil(output, feeBps, BPS), output - 1n].reduce((a, b) => (a < b ? a : b)) : 0n;
  return { output, fee, net: output - fee,
    after: { vQuote: s.vQuote - output, vShares: s.vShares + shares, reserve: s.reserve - output, ...carried(s) } };
}

export function decodeCurve(data) {
  const u64 = o => data.readBigUInt64LE(o);
  if (data.subarray(0, 8).toString('latin1') !== 'PUCURVE1') throw new Error('not a curve account');
  return { phase: data[CURVE.phase], reopened: data[CURVE.reopened], vQuote: u64(CURVE.vQuote), vShares: u64(CURVE.vShares),
    reserve: u64(CURVE.reserve), frozenAt: u64(CURVE.frozenAt) };
}

export const tokenAmount = data => data.readBigUInt64LE(64);
export const mintSupply = data => data.readBigUInt64LE(36);

const u64le = v => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
export const data = {
  open: mint => Buffer.concat([Buffer.from([LAUNCH_OP.open]), Buffer.from(mint)]),
  buy: (amount, minShares) => Buffer.concat([Buffer.from([LAUNCH_OP.buy]), u64le(amount), u64le(minShares)]),
  sell: (shares, minQuote, flags = 0) => Buffer.concat([Buffer.from([LAUNCH_OP.sell]), u64le(shares), u64le(minQuote), Buffer.from([flags])]),
  reopen: () => Buffer.from([LAUNCH_OP.reopen]),
  initDex: (bump, decimals, rentLamports) => Buffer.concat([Buffer.from([0, bump, decimals, 0]), u64le(rentLamports)]),
};

const w = pubkey => ({ pubkey, isSigner: false, isWritable: true });
const r = pubkey => ({ pubkey, isSigner: false, isWritable: false });
const s = pubkey => ({ pubkey, isSigner: true, isWritable: true });

/** Account lists in instruction order (rehearsal/launch/launch_tests.rs). Keys as strings. */
export const accounts = {
  open: (payer, c, quoteMint) => [s(payer), w(c.curve), w(c.shares), w(c.escrow), r(quoteMint), r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM), r(RENT_SYSVAR)],
  trade: (holder, holderShares, holderQuote, c, quoteMint, treasury) => [s(holder), w(c.curve), w(c.shares), w(holderShares), r(quoteMint),
    w(c.escrow), w(holderQuote), w(treasury), r(TOKEN_PROGRAM)],
  reopen: c => [w(c.curve)],
  initDex: (dex, admin, quoteMint, dexVault) => [w(dex), s(admin), r(quoteMint), w(dexVault), r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM)],
};

/** An SPL mint account (82 bytes, initialized, no freeze authority) for `solana-test-validator --account`. */
export function mintAccountJson(address, { decimals, supply = 0n, mintAuthority, freezeAuthority = null, lamports }) {
  const d = Buffer.alloc(82);
  d.writeUInt32LE(1, 0); Buffer.from(mintAuthority).copy(d, 4);
  d.writeBigUInt64LE(BigInt(supply), 36); d[44] = decimals; d[45] = 1;
  if (freezeAuthority) { d.writeUInt32LE(1, 46); Buffer.from(freezeAuthority).copy(d, 50); }
  return genesisAccount(address, TOKEN_PROGRAM, d, lamports);
}

export function genesisAccount(address, owner, bytes, lamports) {
  return { pubkey: address, account: { lamports, data: [Buffer.from(bytes).toString('base64'), 'base64'], owner, executable: false,
    rentEpoch: 0, space: bytes.length } };
}

/** solana-test-validator arguments: every program through the upgradeable loader with no upgrade authority. */
export function validatorArgs({ ledger, rpcPort, programs, accountFiles, mint }) {
  // The RPC websocket listens on rpcPort + 1.
  return ['--reset', '--quiet', '--ledger', ledger, '--rpc-port', String(rpcPort), '--faucet-port', String(rpcPort + 3),
    '--gossip-port', String(rpcPort + 2), '--dynamic-port-range', `${rpcPort + 10}-${rpcPort + 60}`, '--mint', mint,
    ...programs.flatMap(p => ['--upgradeable-program', p.id, p.elf, 'none']),
    ...accountFiles.flatMap(a => ['--account', a.address, a.file])];
}

/**
 * Arguments that restart the same validator on its existing ledger at `warpSlot`: no --reset (the ledger and every
 * account persist) and no genesis-only options (programs and preloaded accounts already exist in the ledger).
 */
export function restartArgs(args, warpSlot) {
  const out = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i] === '--reset') continue;
    if (args[i] === '--upgradeable-program') { i += 3; continue; }
    if (args[i] === '--account') { i += 2; continue; }
    out.push(args[i]);
  }
  return [...out, '--warp-slot', String(warpSlot)];
}

/** The rehearsal's program set from a build receipt: program id from the receipt identities, ELF and hash from its rows. */
export const RECEIPT_PROGRAMS = { core: 'core', vault: 'vault', matcher: 'matcher', oracleAdapter: 'adapter', feeSplitter: 'splitter', launch: 'launch', feed: 'feed' };
export function programsFromReceipt(receipt) {
  return Object.entries(RECEIPT_PROGRAMS).filter(([key]) => receipt.programs?.[key]).map(([key, role]) => ({
    key, role, id: receipt.identities[role], elf: receipt.programs[key].elf, sha256: receipt.programs[key].sha256,
  }));
}

/** `passed` only when every journey ran; a run with journeys not run is `partial`, never passed (deploy requires passed). */
export const rehearsalOutcome = blocked => (blocked.length === 0 ? 'passed' : `partial: ${blocked.length} journeys not run`);

// Journeys the validator rehearsal does not run, each with its reason. Empty: all seven journeys are scripted.
export const NOT_RUN = [];

/** Whether a receipt may be rehearsed, and how its outcome is labelled. Pure; tested. */
export function rehearsalMode(receipt, draftFlag) {
  const draft = receipt?.identityProfile !== 'release' || !/^[0-9a-f]{64}$/.test(receipt?.configSha256 ?? '');
  if (draft && !draftFlag) throw new Error('this receipt is a draft or has no configSha256: rerun with --draft-rehearsal (its result can never satisfy the release deployment tool)');
  return { draft, label: outcome => (draft ? `draft rehearsal (never accepted by the release deployment tool): ${outcome}` : outcome) };
}

// The seven journeys a passed rehearsal completed, by name (the deploy preflight requires exactly these).
export const JOURNEYS = ['1 open by an unrelated wallet', '2 buy, sell part, buy to the target', '3 publisher round, then Aggregate + Graduate in one v0 transaction',
  '4 trade, then splitter Crank (80/20)', '5 claim by two holders', '6 disappearance: no publisher, reopen after 600 s, sell exit',
  '7 market wind-down without the publisher after a warp past the staleness limit'];

/**
 * Reads the receipt file ONCE: the parsed receipt and its SHA-256 come from the same bytes, so the receipt cannot
 * be replaced between parsing and hashing. `read` is injectable for tests.
 */
export function loadReceipt(path, read = readFileSync) {
  const bytes = Buffer.from(read(path));
  return { bytes, receipt: JSON.parse(bytes.toString('utf8')), receiptSha256: createHash('sha256').update(bytes).digest('hex') };
}

export const EVIDENCE_KEYS = ['identityProfile', 'receiptSha256', 'configSha256', 'programs', 'journeysCompleted', 'journeysNotRun', 'outcome'];

/** The binding block of a rehearsal result: what was rehearsed, with which receipt and ELFs, and with what outcome. */
export function rehearsalEvidence({ receipt, receiptSha256, loaded, completed, notRun, outcome }) {
  return {
    identityProfile: receipt.identityProfile, receiptSha256, configSha256: receipt.configSha256 ?? null,
    programs: Object.fromEntries(loaded.map(p => [p.key, { id: p.id, elfSha256: p.loadedSha256 }])),
    journeysCompleted: [...completed], journeysNotRun: [...notRun], outcome,
  };
}

/**
 * Strict check of a rehearsal result against the candidate receipt (used by the deploy preflight). The result file
 * is operator-written evidence, not an authenticated artifact: these checks bind it to the receipt, they cannot
 * prove that nobody rewrote it.
 */
export function rehearsalEvidenceErrors(result, { receipt, receiptSha256 }) {
  const e = result?.evidence;
  if (!e || typeof e !== 'object') return ['rehearsal: result has no evidence block'];
  const errors = [];
  const keys = Object.keys(e).sort(); const want = [...EVIDENCE_KEYS].sort();
  if (JSON.stringify(keys) !== JSON.stringify(want)) errors.push(`rehearsal: evidence fields ${keys.join(',')} are not exactly ${want.join(',')}`);
  if (e.identityProfile !== 'release') errors.push(`rehearsal: profile ${e.identityProfile}, not release`);
  if (e.receiptSha256 !== receiptSha256) errors.push('rehearsal: result belongs to another receipt');
  if (e.configSha256 !== receipt?.configSha256 || !/^[0-9a-f]{64}$/.test(e.configSha256 ?? '')) errors.push('rehearsal: configSha256 differs from the receipt');
  const progs = e.programs && typeof e.programs === 'object' ? e.programs : {};
  const expected = Object.keys(RECEIPT_PROGRAMS);
  if (JSON.stringify(Object.keys(progs).sort()) !== JSON.stringify([...expected].sort())) errors.push('rehearsal: program set is not exactly the seven programs');
  for (const [key, role] of Object.entries(RECEIPT_PROGRAMS)) {
    const p = progs[key];
    if (!p || JSON.stringify(Object.keys(p).sort()) !== '["elfSha256","id"]') { errors.push(`rehearsal: ${key} entry malformed`); continue; }
    if (p.id !== receipt?.identities?.[role]) errors.push(`rehearsal: ${key} program ID differs from the receipt`);
    if (p.elfSha256 !== receipt?.programs?.[key]?.sha256) errors.push(`rehearsal: ${key} ELF SHA-256 differs from the receipt`);
  }
  if (!Array.isArray(e.journeysCompleted) || JSON.stringify(e.journeysCompleted) !== JSON.stringify(JOURNEYS)) errors.push('rehearsal: completed journeys are not exactly the seven');
  if (!Array.isArray(e.journeysNotRun) || e.journeysNotRun.length !== 0) errors.push('rehearsal: journeysNotRun missing or not empty');
  if (e.outcome !== 'passed' || result.outcome !== 'passed') errors.push(`rehearsal: outcome ${e.outcome}, not passed`);
  return errors;
}

// ---- The DEX initialisation and the global lookup table, shared by the release rehearsal and the Devnet bring-up tool (neither published). ----

// Core InitDex requires the DEX vault's rent to be at least this (Core/SimpleOps.lean handleInitDex).
export const SPL_TOKEN_RENT_MIN = 2_039_280n;
// This generation's quote mint is Circle's Devnet USDC, which has a freeze authority. Core's InitDex accepts such a
// mint only with allowFreeze = 1; the rehearsal's stand-in mint carries a (never acting) freeze authority to match.
export const QUOTE_MINT_HAS_FREEZE_AUTHORITY = true;
export const dexVaultOf = ids => base58Encode(findProgramAddress([Buffer.from('dvlt'), base58Decode(ids.dex)], ids.core).address);

/** Every InitDex argument, derived from generation.json and the identities (receipt or release manifest). */
export function initDexArgs(generation, ids) {
  const { address, bump } = findProgramAddress([Buffer.from('dvlt'), base58Decode(ids.dex)], ids.core);
  return { core: ids.core, dex: ids.dex, quoteMint: ids.quoteMint, dexVault: base58Encode(address), vaultBump: bump,
    decimals: Number(generation.terms.launch.quoteDecimals), allowFreeze: QUOTE_MINT_HAS_FREEZE_AUTHORITY ? 1 : 0, rentLamports: SPL_TOKEN_RENT_MIN };
}

/** The one InitDex instruction (Core op 0; svm-runner ix_init_dex): data [0, bump, decimals, allowFreeze, rent u64]. */
export function initDexInstruction(a, admin) {
  const d = data.initDex(a.vaultBump, a.decimals, a.rentLamports);
  d[3] = a.allowFreeze;
  return { programId: a.core, keys: accounts.initDex(a.dex, admin, a.quoteMint, a.dexVault), data: d };
}

/** Keys every Graduate and Claim names that are the same for all curves (top-level programs cannot be looked up). */
export const globalTableKeys = ids => [SYSTEM_PROGRAM, TOKEN_PROGRAM, RENT_SYSVAR, ids.core, ids.adapter, ids.vault, ids.matcher, ids.splitter,
  ids.quoteMint, ids.dex, dexVaultOf(ids)];

/** The InitDex the rehearsal sends: the same function the Devnet bring-up tool (not published) called, for the same inputs. */
export const rehearsalInitDex = (generation, ids, admin) => initDexInstruction(initDexArgs(generation, ids), admin);
