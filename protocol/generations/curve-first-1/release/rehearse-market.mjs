// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Pure instruction builders and account readers for the market journeys of the release rehearsal (public port: rehearsal/rehearse.mjs at the repository root): FEED observations
// and aggregation, Graduate, the Adapter crank, a Core trade through the OracleAmmMatcher, the fee-splitter Crank and
// Claim. Every layout is taken from an existing source, never invented:
//   FEED message, Ed25519 data, record and feed PDAs  sources/feed/feed_tests.rs (Obs, ed25519_ix, record_address,
//                                                     feed_address, ix_observe, ix_aggregate) and the publisher's
//                                                     src/message.mjs / src/transaction.mjs (feat/curve-first-1-publisher)
//   Graduate, Claim, migration PDAs, adapter crank    rehearsal/launch/launch_tests.rs (ix_graduate, ix_claim,
//                                                     migration_for, the crank in launch_graduate_claim_trade_and_refusals)
//   Core portfolio, deposit, trade, refresh           upstream svm-runner main.rs at the pin (ix_init_portfolio,
//                                                     ix_deposit_collateral, ix_trade_with_matcher, ix_refresh_leg)
//   splitter Crank                                    sources/fee-splitter/fee_splitter_tests.rs crank_ix
// Accounts are {pubkey (base58), isSigner, isWritable}; data are Buffers. No I/O.
import { createHash } from 'node:crypto';
import { TOKEN_PROGRAM, SYSTEM_PROGRAM, RENT_SYSVAR } from './rehearse-lib.mjs';

export const ED25519_PROGRAM = 'Ed25519SigVerify111111111111111111111111111';
export const INSTRUCTIONS_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';
export const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';
export const GRADUATE_CU_LIMIT = 1_400_000;
export const DOMAIN_TAG = Buffer.from('PERPUP_FEED_OBS1', 'ascii');
export const MSG_LEN = 256;
export const POS_SCALE = 1_000_000n;
// Account offsets (upstream svm-runner main.rs and the Launch tests).
export const MKT = { status: 4, markPrice: 80, lastOracleSlot: 88, windDownSlot: 96, insurance: 184, oiLong: 208, oiShort: 216,
  rewardAccrued: 304, rewardRecipient: 312, buffer: 400 };
export const MKT_STATUS = { active: 0, windDown: 1, resolved: 2 };
export const DEX = { vaultBalance: 88, totalCapital: 96, totalInsurance: 104, totalResidual: 112, totalRewards: 120, totalBuffer: 128 };
// Core errors (Percolator/Layout.lean PErr) the rehearsal asserts.
export const CORE_ERR = { oracleNotStale: 105, insufficientFunds: 108, legNotFound: 125 };
export const PFL = { size: 976, lockedMm: 16, freeCapital: 88 };
export const PV = { totalShares: 152, totalPending: 296 };
export const PVR = { shares: 72 };
export const RECORD = { size: 224, magic: 'PUEVID02', price: 112, signedSlot: 144 };
export const FEED = { size: 216, price: 73, publishTime: 93, postedSlot: 125, recordA: 136, recordB: 168 };

const w = pubkey => ({ pubkey, isSigner: false, isWritable: true });
const r = pubkey => ({ pubkey, isSigner: false, isWritable: false });
const sw = pubkey => ({ pubkey, isSigner: true, isWritable: true });
const sr = pubkey => ({ pubkey, isSigner: true, isWritable: false });
const u64 = v => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
const i64 = v => { const b = Buffer.alloc(8); b.writeBigInt64LE(BigInt(v)); return b; };

/** feed_tests.rs pool_of: the deterministic stand-in for the Mainnet pool of `mint` on venue `venue`. */
export function poolOf(mint, venue) {
  const v = Buffer.alloc(2); v.writeUInt16LE(venue);
  return createHash('sha256').update('pool').update(Buffer.from(mint)).update(v).digest();
}

/** The 256 bytes the publisher signs (feed_tests.rs Obs::message; publisher src/message.mjs encodeObservation). */
export function observationMessage(o) {
  const v = Buffer.alloc(2); v.writeUInt16LE(o.venue);
  const m = Buffer.concat([DOMAIN_TAG, o.genesis, o.program, o.mint, o.quote, v, Buffer.from([o.baseDecimals, o.quoteDecimals]),
    Buffer.alloc(4), o.dex, o.pool, u64(o.price), u64(o.conf), u64(o.obsSlot), i64(o.obsTime), u64(o.signedSlot)]);
  if (m.length !== MSG_LEN) throw new Error('observation is not 256 bytes');
  return m;
}

/** Ed25519 precompile data for one signature with every offset inside the instruction (feed_tests.rs ed25519_ix). */
export function ed25519Data(publicKey, signature, message) {
  const h = Buffer.alloc(16);
  h[0] = 1; h[1] = 0;
  [48, 0xffff, 16, 0xffff, 112, message.length, 0xffff].forEach((x, i) => h.writeUInt16LE(x, 2 + 2 * i));
  return Buffer.concat([h, publicKey, signature, message]);
}

export const recordSeeds = (mint, venue) => [Buffer.from([0x65, 0x76, venue & 0xff, venue >> 8]), Buffer.from(mint)];
export const feedSeeds = mint => [Buffer.from('mfed'), Buffer.from(mint)];

export const ix = {
  ed25519: (publicKey, signature, message) => ({ programId: ED25519_PROGRAM, keys: [], data: ed25519Data(publicKey, signature, message) }),
  observe: (feed, payer, record) => ({ programId: feed, data: Buffer.from([0]), keys: [sw(payer), w(record), r(INSTRUCTIONS_SYSVAR), r(SYSTEM_PROGRAM), r(RENT_SYSVAR)] }),
  aggregate: (feed, payer, marketFeed, a, b) => ({ programId: feed, data: Buffer.from([1]), keys: [sw(payer), w(marketFeed), r(a), r(b), r(SYSTEM_PROGRAM), r(RENT_SYSVAR)] }),
  computeLimit: units => { const d = Buffer.alloc(5); d[0] = 2; d.writeUInt32LE(units, 1); return { programId: COMPUTE_BUDGET, keys: [], data: d }; },
  graduate: (p, caller, c, m, ev) => ({ programId: p.launch, data: Buffer.from([6]), keys: [
    sw(caller), w(c.curve), r(SYSTEM_PROGRAM), r(TOKEN_PROGRAM), r(p.core), r(p.adapter), r(p.vault), r(p.matcher), r(p.quoteMint),
    w(c.escrow), w(c.shares), w(p.dex), w(p.dexVault), w(m.market), r(m.oracle), w(m.adapter), w(m.vault), w(m.portfolio), r(m.vaultAuth),
    w(m.vaultFee), w(m.ctx), w(m.receipt), r(ev.feed), r(ev.a), r(ev.b), r(RENT_SYSVAR), w(m.splitEscrow)] }),
  adapterCrank: (p, m, marketFeed) => ({ programId: p.adapter, data: Buffer.from([1]), keys: [r(m.adapter), w(m.market), r(marketFeed), r(m.oracle), r(p.core)] }),
  initPortfolio: (p, pfl, owner) => ({ programId: p.core, data: Buffer.from([5]), keys: [w(p.dex), w(pfl), sr(owner)] }),
  depositCollateral: (p, pfl, owner, ownerToken, amount) => ({ programId: p.core, data: Buffer.concat([Buffer.from([6]), u64(amount)]),
    keys: [w(p.dex), w(pfl), sr(owner), w(ownerToken), r(p.quoteMint), w(p.dexVault), r(TOKEN_PROGRAM)] }),
  // ix_trade_with_matcher_batch with one offer: [23, 1, mode, taker_is_long, max_qty u64, limit_price u64].
  trade: (p, m, takerPfl, taker, marketFeed, { mode = 4, long = true, maxQty, limitPrice }) => ({ programId: p.core,
    data: Buffer.concat([Buffer.from([23, 1, mode, long ? 1 : 0]), u64(maxQty), u64(limitPrice)]),
    keys: [w(p.dex), w(takerPfl), sr(taker), w(m.portfolio), r(p.matcher), w(m.ctx), w(m.market), r(marketFeed)] }),
  refreshLeg: (p, m, pfl) => ({ programId: p.core, data: Buffer.from([10, 0]), keys: [w(p.dex), w(m.market), w(pfl)] }),
  splitterCrank: (p, m, treasury, bump) => ({ programId: p.splitter, data: Buffer.from([0, bump]), keys: [
    w(m.market), r(m.vault), r(m.recipient), w(m.splitEscrow), w(treasury), w(p.dex), w(m.portfolio), r(p.quoteMint), w(p.dexVault),
    r(TOKEN_PROGRAM), r(p.core)] }),
  // Wind-down without the publisher (svm-runner ix_start_wind_down, ix_clear_dead_leg, ix_resolve_market,
  // ix_claim_resolved; docs/EXITS.md section B) and the trader's withdrawal (ix_withdraw_collateral).
  startWindDown: (p, m, caller) => ({ programId: p.core, data: Buffer.from([14]), keys: [w(m.market), sr(caller)] }),
  clearDeadLeg: (p, m, pfl) => ({ programId: p.core, data: Buffer.from([13]), keys: [w(p.dex), w(m.market), w(pfl)] }),
  resolveMarket: (p, m) => ({ programId: p.core, data: Buffer.from([16]), keys: [w(p.dex), w(m.market)] }),
  claimResolved: (p, m, pfl) => ({ programId: p.core, data: Buffer.from([17]), keys: [w(p.dex), w(m.market), w(pfl)] }),
  withdrawCollateral: (p, pfl, owner, destToken, amount) => ({ programId: p.core, data: Buffer.concat([Buffer.from([7]), u64(amount)]),
    keys: [w(p.dex), w(pfl), sr(owner), w(destToken), r(p.quoteMint), w(p.dexVault), r(TOKEN_PROGRAM)] }),
  claim: (p, holder, c, m, treasury, shares, minQuote, marketFeed = null) => ({ programId: p.launch,
    data: Buffer.concat([Buffer.from([7]), u64(shares), u64(minQuote), Buffer.from([0])]),
    keys: [sr(holder.owner), w(c.curve), w(c.shares), w(holder.shares), w(holder.quote), r(p.vault), w(m.vault), w(m.receipt), w(p.dex),
      w(m.portfolio), r(m.vaultAuth), r(p.quoteMint), w(p.dexVault), r(TOKEN_PROGRAM), r(p.core), w(m.market), r(p.splitter), r(m.recipient),
      w(m.splitEscrow), w(treasury), ...(marketFeed ? [r(m.ctx), r(marketFeed)] : [])] }),
};

/** Seeds of every migration account (launch_tests.rs migration_for): [tag, curve] under the Launch unless noted. */
export const MIGRATION_TAGS = { market: 'mrkt', adapter: 'adpt', vault: 'vlt_', portfolio: 'pfl_', vaultFee: 'vfee', ctx: 'mctx', receipt: 'rcpt', splitEscrow: 'sesc' };

const md = (a, b, d) => (a * b) / d;
const mdCeil = (a, b, d) => (a * b + d - 1n) / d;

/** Trading fee a trade accrues to the market's reward (launch_tests.rs: 30 bps on both opening sides). */
export const tradeFee = (qty, price, feeBps) => 2n * mdCeil(md(qty, price, POS_SCALE), feeBps, 10_000n);
/** The splitter's split of `fee`: floor(fee * 2000 / 10000) to the treasury, the rest into LP capital. */
export const splitFee = (fee, treasuryBps = 2_000n) => { const t = md(fee, treasuryBps, 10_000n); return { treasury: t, lp: fee - t }; };
/** Claim payout: vault shares burned (all held for the last holder) priced at total capital / total shares. */
export function claimPayout({ shares, supply, held, totalShares, capital }) {
  const burn = shares === supply ? held : md(shares, held, supply);
  return { burn, payout: md(burn, capital, totalShares) };
}
