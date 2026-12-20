#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Standalone PerpUp Generation 2 (`g0002`) CLI. Talks to any Solana RPC endpoint and signs with your own
 * Solana CLI key file; uses no PerpUp backend, service or key. Every transaction is simulated first and
 * only broadcast when `--send` is passed.
 *
 * Usage: node client/perpup-g2.mjs <command> [args] --deployment <manifest.json> [options]
 *
 * Options:
 *   --url <rpc>             Solana RPC endpoint (default: https://api.devnet.solana.com)
 *   --keypair <file>        Solana CLI keypair JSON file (required for signing)
 *   --deployment <file>     G2 release manifest JSON (programs, dex, quoteMint, treasuryOwner, genesisHash)
 *   --epoch <n>             Curve epoch (default: 0)
 *   --tier <n>              Curve tier id (default: 0)
 *   --nonce <n>             LP request nonce (default: 0)
 *   --min-out <atoms>       Minimum quote or share atoms (default: 0)
 *   --lot <n>               Lock lot id (default: 0)
 *   --flags <n>             Bitfield flags byte (default: 0)
 *   --owner <pubkey>        Owner override for read/keeper commands
 *   --portfolio <pubkey>    Portfolio PDA override for claim-resolved
 *   --treasury <pubkey>     Treasury quote token account override
 *   --accept-zero           Allow zero payout / dust (sets flag bit 0)
 *   --forfeit-pnl           Forfeit pending positive PnL on redeem (sets flag bit 1)
 *   --send                  Broadcast transaction after successful simulation
 *   --help                  Show this usage text
 *
 * Commands:
 *   info | curve <mint> | feed <mint>
 *   open <mint> | buy <mint> <quoteAtoms> | sell <mint> <shares> | reopen <mint>
 *   reset <mint> | refund-reset <mint> <resetNonce> <shares>
 *   graduate <mint> | request-deposit <mint> <quoteAtoms> | request-redeem <mint> <shares>
 *   execute-lp <mint> <user> | cancel-lp <mint> <user>
 *     (Note: while a market holds an open position, prepend adapterCrank + refreshLeg in the same slot before execute-lp/settle-locked/redeem-resolved.)
 *   settle-locked <mint> | collect-locked <mint> <lockEpoch> <lot>
 *   redeem-resolved <mint> <shares> | settle-fees <mint> | sweep <mint> | recover-orphan <mint>
 *   refresh-capacity <mint> | clear-active <mint> | relaunch <mint>
 *   start-wind-down <mint> | resolve <mint> | claim-resolved <mint>
 */
import { readFileSync, realpathSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { Connection, Keypair, sendAndConfirm, simulate } from './lib/solana.mjs';
import {
  G2_ERRORS,
  G2_GRADUATE_CU_LIMIT,
  associatedTokenAddress,
  buildG2,
  curveFor,
  decodeCurveV2,
  decodeFeedV2,
  decodeLpRequestV2,
  epochEndFor,
  feedFor,
  graduationFor,
  lockLotFor,
  lpRequestFor,
  resetAccountsFor,
} from './lib/g0002.mjs';

export const DEFAULT_URL = 'https://api.devnet.solana.com';
const BOOLEAN_FLAGS = new Set(['--send', '--accept-zero', '--forfeit-pnl', '--help']);

/** Parses CLI argv into `{ command, args, opts }`. */
export function parseG2Args(argv) {
  const args = [];
  const opts = {};
  for (let i = 0; i < argv.length; i += 1) {
    const token = argv[i];
    if (!token.startsWith('--')) { args.push(token); continue; }
    if (BOOLEAN_FLAGS.has(token)) opts[token.slice(2)] = true;
    else if (i + 1 < argv.length) opts[token.slice(2)] = argv[++i];
    else throw new Error(`${token} needs a value`);
  }
  return { command: args.shift(), args, opts };
}

const uint = (v, name, fallback = 0, max = 0xffffffff) => {
  const s = v === undefined ? String(fallback) : String(v);
  if (!/^\d+$/.test(s)) throw new Error(`${name} must be a non-negative integer`);
  const n = Number(s);
  if (!Number.isSafeInteger(n) || n > max) throw new Error(`${name} out of range (0..${max})`);
  return n;
};
const requireArg = (v, name) => {
  if (!v) throw new Error(`missing required argument <${name}>`);
  return v;
};
const atoms = (v, name) => {
  if (!/^\d+$/.test(String(v ?? ''))) throw new Error(`${name} must be a whole number of atoms`);
  return BigInt(v);
};

export function loadG2Deployment(path) {
  if (!path) throw new Error('--deployment <g0002-manifest.json> is required');
  const m = JSON.parse(readFileSync(path, 'utf8'));
  const p = m.programs ?? {};
  for (const k of ['launch', 'feed', 'core', 'adapter', 'matcher']) {
    if (!p[k]) throw new Error(`deployment manifest missing programs.${k}`);
  }
  if (!m.dex || !m.quoteMint || !m.treasuryOwner) {
    throw new Error('deployment manifest missing dex, quoteMint or treasuryOwner');
  }
  return {
    cluster: m.cluster ?? 'local',
    genesisHash: m.genesisHash ?? null,
    launch: p.launch,
    feed: p.feed,
    core: p.core,
    adapter: p.adapter,
    matcher: p.matcher,
    dex: m.dex,
    quoteMint: m.quoteMint,
    treasuryOwner: m.treasuryOwner,
  };
}

const signer = opts => {
  if (!opts.keypair) throw new Error('--keypair <Solana CLI key file> is required to sign');
  return Keypair.fromFile(opts.keypair);
};

const flagsOf = opts => {
  if (opts.flags !== undefined) return uint(opts.flags, '--flags', 0, 255);
  return (opts['accept-zero'] ? 1 : 0) | (opts['forfeit-pnl'] ? 2 : 0);
};

async function context(opts) {
  const ids = loadG2Deployment(opts.deployment);
  const conn = new Connection(opts.url ?? DEFAULT_URL);
  if (ids.cluster === 'devnet') {
    if (!ids.genesisHash) {
      throw new Error('devnet deployment manifest must include genesisHash');
    }
    const genesis = await conn.getGenesisHash();
    if (genesis !== ids.genesisHash) {
      throw new Error(`endpoint genesis ${genesis} does not match manifest (${ids.genesisHash})`);
    }
  }
  return { ids, conn, opts };
}

async function readCurveState(cx, mint, epoch = 0) {
  const base = curveFor(cx.ids, mint, epoch, 0);
  const acc = await cx.conn.getAccountInfo(base.curve);
  if (!acc) throw new Error(`no curve found at ${base.curve} for mint ${mint} epoch ${epoch}`);
  if (acc.owner !== cx.ids.launch) throw new Error(`${base.curve} is not owned by Launch v2`);
  const state = decodeCurveV2(acc.data);
  const c = curveFor(cx.ids, mint, epoch, state.resetNonce);
  const g = graduationFor(cx.ids, c.curve, state.matcherVersion);
  return { c, g, state };
}

async function submit(cx, label, instructions, payer, signers = []) {
  const sim = await simulate(cx.conn, instructions, payer, signers);
  if (sim.code !== null) {
    const name = G2_ERRORS[sim.code] ? ` (${G2_ERRORS[sim.code]})` : '';
    console.log(`${label}: simulation refused with error ${sim.code}${name}`);
    if (Array.isArray(sim.logs) && sim.logs.length > 0) {
      for (const line of sim.logs.slice(-8)) console.log(`  ${line}`);
    }
    return { refused: sim.code };
  }
  if (!cx.opts.send) {
    console.log(`${label}: simulation ok (${sim.unitsConsumed ?? '?'} CU). Pass --send to broadcast.`);
    return { simulated: true };
  }
  const res = await sendAndConfirm(cx.conn, instructions, payer, signers);
  console.log(`${label}: confirmed ${res.signature} at slot ${res.slot}`);
  return res;
}

const stringifyBigInt = value =>
  JSON.stringify(value, (_, v) => (typeof v === 'bigint' ? v.toString() : v), 2);

const COMMANDS = {
  async info(cx) { console.log(stringifyBigInt(cx.ids)); },

  async curve(cx, [mint]) {
    const epoch = uint(cx.opts.epoch, '--epoch');
    const { c, g, state } = await readCurveState(cx, mint, epoch);
    console.log(stringifyBigInt({ addresses: c, graduation: g, state }));
  },

  async feed(cx, [mint]) {
    const addr = feedFor(cx.ids, requireArg(mint, 'mint'));
    const acc = await cx.conn.getAccountInfo(addr);
    if (!acc) throw new Error(`no FEED v2 account at ${addr}`);
    if (acc.owner !== cx.ids.feed) throw new Error(`${addr} is not owned by FEED v2 (${cx.ids.feed})`);
    console.log(stringifyBigInt({ address: addr, state: decodeFeedV2(acc.data) }));
  },

  async open(cx, [mint]) {
    const w = signer(cx.opts);
    const tier = uint(cx.opts.tier, '--tier');
    const c = curveFor(cx.ids, mint, 0, 0);
    return submit(cx, 'open', [buildG2.open(cx.ids, w.publicKey, c, tier)], w);
  },

  async buy(cx, [mint, amountArg]) {
    const w = signer(cx.opts);
    const epoch = uint(cx.opts.epoch, '--epoch', 0, 65535);
    const amount = atoms(amountArg, 'quoteAtoms');
    if (cx.opts['min-out'] === undefined) throw new Error('--min-out <shareAtoms> is required for buy (explicit slippage floor)');
    const minShares = atoms(cx.opts['min-out'], '--min-out');
    const { c, state } = await readCurveState(cx, requireArg(mint, 'mint'), epoch);
    const buyerQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    const buyerShares = associatedTokenAddress(w.publicKey, c.shares);
    const ixs = [
      buildG2.createAtaIdempotent(w.publicKey, w.publicKey, c.shares),
      buildG2.buy(cx.ids, w.publicKey, buyerQuote, buyerShares, c, amount, minShares, state.tier, state.epoch, state.resetNonce),
    ];
    return submit(cx, 'buy', ixs, w);
  },

  async sell(cx, [mint, sharesArg]) {
    const w = signer(cx.opts);
    const epoch = uint(cx.opts.epoch, '--epoch', 0, 65535);
    const shares = atoms(sharesArg, 'shares');
    if (cx.opts['min-out'] === undefined) throw new Error('--min-out <quoteAtoms> is required for sell (explicit slippage floor)');
    const minOut = atoms(cx.opts['min-out'], '--min-out');
    const { c } = await readCurveState(cx, requireArg(mint, 'mint'), epoch);
    const sellerShares = associatedTokenAddress(w.publicKey, c.shares);
    const sellerQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    return submit(cx, 'sell', [buildG2.sell(cx.ids, w.publicKey, sellerShares, sellerQuote, c, shares, minOut, flagsOf(cx.opts))], w);
  },

  async reopen(cx, [mint]) {
    const w = signer(cx.opts);
    const { c } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    return submit(cx, 'reopen', [buildG2.reopen(cx.ids, c)], w);
  },

  async reset(cx, [mint]) {
    const w = signer(cx.opts);
    if (cx.opts.tier === undefined) throw new Error('--tier <n> is required for reset');
    const tier = uint(cx.opts.tier, '--tier', 0, 255);
    const { c, state } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    const resetAccs = resetAccountsFor(cx.ids, c.curve, state.resetNonce);
    return submit(cx, 'reset', [buildG2.resetUnderfundedCurve(cx.ids, w.publicKey, c, resetAccs, tier)], w);
  },

  async 'refund-reset'(cx, [mint, resetNonceArg, sharesArg]) {
    const w = signer(cx.opts);
    const epoch = uint(cx.opts.epoch, '--epoch');
    const resetNonce = uint(resetNonceArg, 'resetNonce');
    const shares = atoms(sharesArg, 'shares');
    const c = curveFor(cx.ids, mint, epoch, resetNonce);
    const resetAccs = resetAccountsFor(cx.ids, c.curve, resetNonce);
    const holderOldShares = associatedTokenAddress(w.publicKey, c.shares);
    const holderQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    return submit(cx, 'refund-reset', [
      buildG2.refundResetHolder(cx.ids, w.publicKey, c.curve, resetAccs.resetRecord, c.shares, holderOldShares, resetAccs.resetEscrow, holderQuote, shares),
    ], w);
  },

  async graduate(cx, [mint]) {
    const w = signer(cx.opts);
    const { c, g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    return submit(cx, 'graduate', [buildG2.computeLimit(G2_GRADUATE_CU_LIMIT), buildG2.graduate(cx.ids, w.publicKey, c, g)], w);
  },

  async 'request-deposit'(cx, [mint, amountArg]) {
    const w = signer(cx.opts);
    const nonce = uint(cx.opts.nonce, '--nonce');
    const amount = atoms(amountArg, 'quoteAtoms');
    if (cx.opts['min-out'] === undefined) throw new Error('--min-out <shareAtoms> is required for request-deposit (explicit slippage floor)');
    const minOut = atoms(cx.opts['min-out'], '--min-out');
    const { c, g } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    const lpReq = lpRequestFor(cx.ids, c.curve, w.publicKey, nonce);
    const userQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    const userShares = associatedTokenAddress(w.publicKey, c.shares);
    return submit(cx, 'request-deposit', [
      buildG2.createAtaIdempotent(w.publicKey, w.publicKey, c.shares),
      buildG2.requestDeposit(cx.ids, w.publicKey, c, g, lpReq, userQuote, userShares, amount, minOut, nonce),
    ], w);
  },

  async 'request-redeem'(cx, [mint, sharesArg]) {
    const w = signer(cx.opts);
    const nonce = uint(cx.opts.nonce, '--nonce');
    const lot = uint(cx.opts.lot, '--lot');
    const shares = atoms(sharesArg, 'shares');
    if (cx.opts['min-out'] === undefined) throw new Error('--min-out <quoteAtoms> is required for request-redeem (explicit slippage floor)');
    const minOut = atoms(cx.opts['min-out'], '--min-out');
    const { c, g } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    const lpReq = lpRequestFor(cx.ids, c.curve, w.publicKey, nonce);
    const userShares = associatedTokenAddress(w.publicKey, c.shares);
    const userQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    return submit(cx, 'request-redeem', [
      buildG2.createAtaIdempotent(w.publicKey, w.publicKey, cx.ids.quoteMint),
      buildG2.requestRedeem(cx.ids, w.publicKey, c, g, lpReq, userShares, userQuote, shares, minOut, flagsOf(cx.opts), lot, nonce),
    ], w);
  },

  async 'execute-lp'(cx, [mint, user]) {
    const w = signer(cx.opts);
    const nonce = uint(cx.opts.nonce, '--nonce');
    const { c, g, state } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    const lpReq = lpRequestFor(cx.ids, c.curve, requireArg(user, 'user'), nonce);
    const acc = await cx.conn.getAccountInfo(lpReq);
    if (!acc) throw new Error(`no lpRequest found at ${lpReq}`);
    if (acc.owner !== cx.ids.launch) throw new Error(`${lpReq} is not owned by Launch v2 (${cx.ids.launch})`);
    const req = decodeLpRequestV2(acc.data);
    if (req.state !== 0 || (req.kind !== 0 && req.kind !== 1)) {
      throw new Error(`lpRequest ${lpReq} is not pending (state=${req.state}, kind=${req.kind})`);
    }
    const escrow = req.kind === 0 ? g.depositEscrow : g.shareEscrow;
    const lockLot = lockLotFor(cx.ids, c.curve, req.user, state.lockEpoch, req.lockLot);
    return submit(cx, 'execute-lp', [
      buildG2.executeLpRequest(cx.ids, w.publicKey, c, g, lpReq, req.user, req.quoteAcc, req.shareAcc, escrow, lockLot),
    ], w);
  },

  async 'cancel-lp'(cx, [mint, user]) {
    const w = signer(cx.opts);
    const nonce = uint(cx.opts.nonce, '--nonce');
    const { c, g } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    const lpReq = lpRequestFor(cx.ids, c.curve, requireArg(user, 'user'), nonce);
    const acc = await cx.conn.getAccountInfo(lpReq);
    if (!acc) throw new Error(`no lpRequest found at ${lpReq}`);
    if (acc.owner !== cx.ids.launch) throw new Error(`${lpReq} is not owned by Launch v2 (${cx.ids.launch})`);
    const req = decodeLpRequestV2(acc.data);
    if (req.state !== 0 || (req.kind !== 0 && req.kind !== 1)) {
      throw new Error(`lpRequest ${lpReq} is not pending (state=${req.state}, kind=${req.kind})`);
    }
    const isDeposit = req.kind === 0;
    const escrow = isDeposit ? g.depositEscrow : g.shareEscrow;
    const dest = isDeposit ? req.quoteAcc : req.shareAcc;
    const tokenMint = isDeposit ? cx.ids.quoteMint : c.shares;
    return submit(cx, 'cancel-lp', [
      buildG2.cancelLpRequest(cx.ids, w.publicKey, c, g, lpReq, req.user, escrow, dest, tokenMint),
    ], w);
  },

  async 'settle-locked'(cx, [mint]) {
    const w = signer(cx.opts);
    const { c, g, state } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    const epEnd = epochEndFor(cx.ids, c.curve, state.lockEpoch);
    return submit(cx, 'settle-locked', [buildG2.settleLocked(cx.ids, w.publicKey, c, g, epEnd)], w);
  },

  async 'collect-locked'(cx, [mint, lockEpochArg, lotArg]) {
    const w = signer(cx.opts);
    const lockEpoch = atoms(lockEpochArg, 'lockEpoch');
    const lot = uint(lotArg, 'lot');
    const { c, g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    const lockLot = lockLotFor(cx.ids, c.curve, w.publicKey, lockEpoch, lot);
    const epEnd = epochEndFor(cx.ids, c.curve, lockEpoch);
    const holderQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    return submit(cx, 'collect-locked', [buildG2.collectLocked(cx.ids, w.publicKey, c, g, lockLot, epEnd, holderQuote)], w);
  },

  async 'redeem-resolved'(cx, [mint, sharesArg]) {
    const w = signer(cx.opts);
    const shares = atoms(sharesArg, 'shares');
    if (cx.opts['min-out'] === undefined) throw new Error('--min-out <quoteAtoms> is required for redeem-resolved (explicit slippage floor)');
    const minOut = atoms(cx.opts['min-out'], '--min-out');
    const lot = uint(cx.opts.lot, '--lot');
    const { c, g, state } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    const holderShares = associatedTokenAddress(w.publicKey, c.shares);
    const holderQuote = associatedTokenAddress(w.publicKey, cx.ids.quoteMint);
    const lockLot = lockLotFor(cx.ids, c.curve, w.publicKey, state.lockEpoch, lot);
    return submit(cx, 'redeem-resolved', [
      buildG2.redeemResolved(cx.ids, w.publicKey, holderShares, holderQuote, lockLot, c, g, shares, minOut, flagsOf(cx.opts), lot),
    ], w);
  },

  async 'settle-fees'(cx, [mint]) {
    const w = signer(cx.opts);
    const { c, g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    return submit(cx, 'settle-fees', [buildG2.settleFees(cx.ids, c, g)], w);
  },

  async sweep(cx, [mint]) {
    const w = signer(cx.opts);
    const { c } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    const treasury = cx.opts.treasury ?? associatedTokenAddress(cx.ids.treasuryOwner, cx.ids.quoteMint);
    return submit(cx, 'sweep', [buildG2.sweep(cx.ids, c, treasury)], w);
  },

  async 'recover-orphan'(cx, [mint]) {
    const w = signer(cx.opts);
    const { c, g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    const treasury = cx.opts.treasury ?? associatedTokenAddress(cx.ids.treasuryOwner, cx.ids.quoteMint);
    return submit(cx, 'recover-orphan', [buildG2.recoverOrphan(cx.ids, c, g, treasury)], w);
  },

  async 'refresh-capacity'(cx, [mint]) {
    const w = signer(cx.opts);
    const { c, g, state } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    const nextMatcher = graduationFor(cx.ids, c.curve, state.matcherVersion + 1).matcherCtx;
    return submit(cx, 'refresh-capacity', [buildG2.refreshCapacity(cx.ids, w.publicKey, c, g, nextMatcher)], w);
  },

  async 'clear-active'(cx, [mint]) {
    const w = signer(cx.opts);
    const { c, g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    return submit(cx, 'clear-active', [buildG2.clearActiveMarket(cx.ids, c, g)], w);
  },

  async relaunch(cx, [mint]) {
    const w = signer(cx.opts);
    const tier = uint(cx.opts.tier, '--tier');
    const prevEpoch = uint(cx.opts.epoch, '--epoch');
    const prev = await readCurveState(cx, mint, prevEpoch);
    const nextCurve = curveFor(cx.ids, mint, prevEpoch + 1, 0);
    return submit(cx, 'relaunch', [buildG2.relaunch(cx.ids, w.publicKey, nextCurve, prev.c.curve, prev.g.market, tier)], w);
  },

  async 'start-wind-down'(cx, [mint]) {
    const w = signer(cx.opts);
    const { g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    return submit(cx, 'start-wind-down', [buildG2.startWindDown(cx.ids, g, w.publicKey)], w);
  },

  async resolve(cx, [mint]) {
    const w = signer(cx.opts);
    const { g } = await readCurveState(cx, mint, uint(cx.opts.epoch, '--epoch'));
    return submit(cx, 'resolve', [buildG2.resolveMarket(cx.ids, g)], w);
  },

  async 'claim-resolved'(cx, [mint]) {
    const w = signer(cx.opts);
    const { g } = await readCurveState(cx, requireArg(mint, 'mint'), uint(cx.opts.epoch, '--epoch', 0, 65535));
    return submit(cx, 'claim-resolved', [buildG2.claimResolved(cx.ids, g, cx.opts.portfolio ?? g.portfolio)], w);
  },
};

export const helpText = () =>
  readFileSync(new URL(import.meta.url), 'utf8')
    .split('\n */')[0]
    .split('\n')
    .filter(l => l.startsWith(' * '))
    .map(l => l.slice(3))
    .join('\n');

export const exitCodeOf = error => (error?.outcomeUnknown ? 3 : error?.expired ? 4 : 1);

export async function main(argv) {
  const { command, args, opts } = parseG2Args(argv);
  if (!command || opts.help || !COMMANDS[command]) {
    console.log(helpText());
    if (command && !COMMANDS[command]) console.error(`unknown command: ${command}`);
    return opts.help && !command ? 0 : 2;
  }
  const cx = await context(opts);
  const res = await COMMANDS[command](cx, args);
  return res?.refused !== undefined ? 1 : 0;
}

const IS_MAIN = (() => {
  try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); }
  catch { return false; }
})();
if (IS_MAIN) {
  main(process.argv.slice(2)).then(
    code => process.exit(code),
    err => { console.error(err.message); process.exit(exitCodeOf(err)); },
  );
}
