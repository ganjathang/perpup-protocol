// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * PerpUp Generation 2 (`g0002`) standalone protocol library.
 * Zero external dependencies: uses only Node built-ins and `./solana.mjs`.
 * Every PDA seed, account layout, opcode, wire length and math helper mirrors
 * `protocol/generations/g0002/sources/{launch,feed}/*.lean` and `spec/terms.json`.
 */
import { readFileSync } from 'node:fs';
import { decodeBase58, encodeBase58, findProgramAddress } from './solana.mjs';

export const G2_TERMS = JSON.parse(
  readFileSync(new URL('../../protocol/generations/g0002/spec/terms.json', import.meta.url), 'utf8'),
);

const termBig = id => {
  const entry = G2_TERMS.constants.find(c => c.id === id);
  if (!entry) throw new Error(`missing G2 term: ${id}`);
  return BigInt(entry.value);
};

export const TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
export const SYSTEM_PROGRAM = '11111111111111111111111111111111';
export const ATA_PROGRAM = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
export const ED25519_PROGRAM = 'Ed25519SigVerify111111111111111111111111111';
export const INSTRUCTIONS_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';
export const COMPUTE_BUDGET_PROGRAM = 'ComputeBudget111111111111111111111111111111';
export const WSOL_MINT = 'So11111111111111111111111111111111111111112';
export const FEED_DOMAIN = 'PERPUP_FEED_OBS3';
export const G2_GRADUATE_CU_LIMIT = 400_000;
export const G2_BPS = termBig('BPS');
export const G2_POS_SCALE = termBig('POS_SCALE');
export const G2_CURVE_FEE_BPS = termBig('CURVE_FEE_BPS');
export const G2_BUFFER_SEED_BPS = termBig('BUFFER_SEED_BPS');
export const G2_CURVE_RESET_MAX_BPS = termBig('CURVE_RESET_MAX_BPS');
export const G2_CURVE_RESET_GRACE_SECONDS = termBig('CURVE_RESET_GRACE_SECONDS');
export const G2_REQUEST_MIN_CANCEL_SLOTS = termBig('REQUEST_MIN_CANCEL_SLOTS');
export const G2_REQUEST_EXPIRY_SLOTS = termBig('REQUEST_EXPIRY_SLOTS');
export const G2_DEPOSIT_MAX_PENDING_PROFIT_BPS = termBig('DEPOSIT_MAX_PENDING_PROFIT_BPS');
export const G2_CAPACITY_REFRESH_MIN_DELTA_BPS = termBig('CAPACITY_REFRESH_MIN_DELTA_BPS');
export const G2_QUOTE_DECIMALS = Number(termBig('QUOTE_DECIMALS'));
export const G2_SHARE_DECIMALS = Number(termBig('SHARE_DECIMALS'));

export const G2_LAUNCH_OP = {
  open: 0,
  buy: 1,
  sell: 3,
  reopen: 5,
  graduate: 6,
  redeemResolved: 7,
  relaunch: 8,
  settleFees: 9,
  sweep: 10,
  resetUnderfundedCurve: 11,
  requestDeposit: 12,
  settleLocked: 13,
  collectLocked: 14,
  recoverOrphan: 15,
  requestRedeem: 16,
  assertPosition: 17,
  refundResetHolder: 18,
  refreshCapacity: 19,
  clearActiveMarket: 20,
  executeLpRequest: 21,
  cancelLpRequest: 22,
};

export const G2_FEED_OP = {
  observe: 0,
  aggregate: 1,
  armBreaker: 2,
};

export const G2_CORE_OP = {
  startWindDown: 14,
  resolveMarket: 16,
  claimResolved: 17,
};

export const G2_MAGICS = {
  curve: 'PUCURVE4',
  mintState: 'PUMINT01',
  lpRequest: 'PULPRQ01',
  resetRecord: 'PURST001',
  lockLot: 'PULOT001',
  epochEnd: 'PULEND01',
  feedDisc: 0xcdf47e9d6323f122n,
};

export const G2_SIZES = {
  curve: 464,
  mintState: 72,
  lpRequest: 184,
  resetRecord: 96,
  lockLot: 104,
  epochEnd: 32,
  feed: 288,
};

export const G2_ERRORS = {
  900: 'badState',
  901: 'badAccount',
  902: 'badAmount',
  903: 'slippage',
  904: 'badAccounting',
  905: 'badEvidence',
  906: 'staleEvidence',
  909: 'tooEarly',
  911: 'dust',
  912: 'residualPending',
  913: 'noHolders',
  914: 'badPrice',
  915: 'cap',
  919: 'hasShares',
  920: 'badTier',
  921: 'previousActive',
  922: 'staleLeg',
  925: 'marketImbalance',
  926: 'positionMismatch',
  927: 'spotMismatch',
  928: 'zeroEquity',
  929: 'notSettleable',
  930: 'lotUsed',
  931: 'termMismatch',
  932: 'requestNotReady',
  933: 'requestExpired',
  934: 'resetThresholdNotMet',
  935: 'destinationForbidden',
  936: 'capacityUnchanged',
  937: 'pendingProfitTooHigh',
  1021: 'circuitBreaker',
  1022: 'lotExpLocked',
  1023: 'badRefFeed',
};

const key = k => decodeBase58(k, 32);
const pda = (seeds, program) => findProgramAddress(seeds, program).address;
const meta = (pubkey, isSigner, isWritable) => ({ pubkey, isSigner, isWritable });
const u16le = n => { const b = Buffer.alloc(2); b.writeUInt16LE(Number(n)); return b; };
const u32le = n => { const b = Buffer.alloc(4); b.writeUInt32LE(Number(n)); return b; };
const u64le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
const readKey = (buf, off) => encodeBase58(buf.subarray(off, off + 32));
const mulDivFloor = (a, b, d) => (BigInt(a) * BigInt(b)) / BigInt(d);
const mulDivCeil = (a, b, d) => (BigInt(a) * BigInt(b) + BigInt(d) - 1n) / BigInt(d);

export function tierTargetV2(tier) {
  const found = G2_TERMS.tiers.find(t => t.id === Number(tier));
  if (!found) throw new Error(`unknown G2 tier: ${tier}`);
  return BigInt(found.target);
}

// ============================================================================
// PDA helpers
// ============================================================================

export const dexVaultOf = ids => pda([Buffer.from('dvlt'), key(ids.dex)], ids.core);
export const associatedTokenAddress = (owner, mint) =>
  pda([key(owner), key(TOKEN_PROGRAM), key(mint)], ATA_PROGRAM);

export const mintStateFor = (ids, mint) =>
  pda([Buffer.from('mnts'), key(mint)], ids.launch);

export function curveFor(ids, mint, epoch = 0, resetNonce = 0) {
  const mintBytes = key(mint);
  const curve = pda([Buffer.from('curv'), mintBytes, u16le(epoch)], ids.launch);
  const curveBytes = key(curve);
  const shares = pda([Buffer.from('shar'), curveBytes, u16le(resetNonce)], ids.launch);
  const escrow = pda([Buffer.from('escr'), curveBytes], ids.launch);
  const feeEscrow = pda([Buffer.from('fesc'), curveBytes], ids.launch);
  const mintState = mintStateFor(ids, mint);
  return { mint: mintBytes, mintBase58: mint, epoch, resetNonce, mintState, curve, shares, escrow, feeEscrow };
}

export function resetAccountsFor(ids, curve, resetNonce) {
  const c = key(curve);
  return {
    resetEscrow: pda([Buffer.from('rste'), c, u16le(resetNonce)], ids.launch),
    resetRecord: pda([Buffer.from('rstr'), c, u16le(resetNonce)], ids.launch),
    nextShares: pda([Buffer.from('shar'), c, u16le(resetNonce + 1)], ids.launch),
  };
}

export function graduationFor(ids, curve, matcherVersion = 0) {
  const c = key(curve);
  const market = pda([Buffer.from('mrkt'), c], ids.launch);
  const adapter = pda([Buffer.from('adpt'), c], ids.launch);
  const oracle = pda([Buffer.from('orac'), key(adapter)], ids.adapter);
  const portfolio = pda([Buffer.from('pfl_'), c], ids.launch);
  const matcherCtx = pda([Buffer.from('mctx'), c, u32le(matcherVersion)], ids.launch);
  const releaseEscrow = pda([Buffer.from('resc'), c], ids.launch);
  const reward = pda([Buffer.from('rwrd'), c], ids.launch);
  const depositEscrow = pda([Buffer.from('desc'), c], ids.launch);
  const shareEscrow = pda([Buffer.from('sesc'), c], ids.launch);
  return { market, adapter, oracle, portfolio, matcherCtx, releaseEscrow, reward, depositEscrow, shareEscrow, matcherVersion };
}

export const lpRequestFor = (ids, curve, user, nonce) =>
  pda([Buffer.from('lprq'), key(curve), key(user), u32le(nonce)], ids.launch);

export const lockLotFor = (ids, curve, holder, lockEpoch, lot) =>
  pda([Buffer.from('lot_'), key(curve), key(holder), u64le(lockEpoch), u32le(lot)], ids.launch);

export const epochEndFor = (ids, curve, lockEpoch) =>
  pda([Buffer.from('lend'), key(curve), u64le(lockEpoch)], ids.launch);

export const feedFor = (ids, mint) =>
  pda([Buffer.from('mfed'), key(mint)], ids.feed);

export const feedRecordFor = (ids, mint, venue, pool) => {
  const tag = Buffer.from([0x65, 0x76, venue & 0xff, (venue >> 8) & 0xff]);
  return pda([tag, key(mint), key(pool)], ids.feed);
};

// ============================================================================
// Decoders
// ============================================================================

function requireHeader(raw, size, magic, label) {
  const buf = Buffer.from(raw);
  if (buf.length !== size) throw new Error(`${label}: expected ${size} bytes, got ${buf.length}`);
  if (typeof magic === 'string') {
    if (buf.subarray(0, 8).toString('latin1') !== magic) throw new Error(`${label}: bad magic`);
  } else if (buf.readBigUInt64LE(0) !== magic) {
    throw new Error(`${label}: bad magic`);
  }
  return buf;
}

export function decodeCurveV2(raw) {
  const d = requireHeader(raw, G2_SIZES.curve, G2_MAGICS.curve, 'curve');
  const u64 = o => d.readBigUInt64LE(o);
  return {
    phaseCode: d[8],
    phase: ['open', 'frozen', 'graduated'][d[8]] ?? `unknown(${d[8]})`,
    bump: d[9],
    reopened: d[10] === 1,
    tier: d[11],
    epoch: d.readUInt16LE(12),
    lotExp: d.readInt8(14),
    rewardBump: d[15],
    mint: readKey(d, 16),
    shares: readKey(d, 48),
    escrow: readKey(d, 80),
    feeEscrow: readKey(d, 112),
    target: u64(144),
    virtualQuote: u64(152),
    virtualShares: u64(160),
    reserve: u64(168),
    frozenAt: u64(176),
    graduatedAt: u64(184),
    market: readKey(d, 192),
    portfolio: readKey(d, 224),
    matcherCtx: readKey(d, 256),
    releaseEscrow: readKey(d, 288),
    feed: readKey(d, 320),
    marketId: u64(352),
    migrationPrice: u64(360),
    migrationDepth: u64(368),
    bufferSeed: u64(376),
    feeCarry: u64(384),
    lockedShares: u64(392),
    lockEpoch: u64(400),
    matcherVersion: d.readUInt32LE(408),
    resetNonce: d.readUInt16LE(412),
    lastRiskBase: u64(416),
    treasuryAccrued: u64(424),
    orphanEscrowed: u64(432),
    pendingDepositQuote: u64(440),
    pendingRedeemShares: u64(448),
    openedAt: u64(456),
  };
}

export function decodeMintStateV2(raw) {
  const d = requireHeader(raw, G2_SIZES.mintState, G2_MAGICS.mintState, 'mintState');
  return {
    bump: d[8],
    epoch: d.readUInt16LE(10),
    mint: readKey(d, 16),
    activeMarket: d[48],
  };
}

export function decodeLpRequestV2(raw) {
  const d = requireHeader(raw, G2_SIZES.lpRequest, G2_MAGICS.lpRequest, 'lpRequest');
  return {
    bump: d[8],
    kind: d[9],
    kindName: ['deposit', 'redeem'][d[9]] ?? `unknown(${d[9]})`,
    flags: d[10],
    state: d[11],
    nonce: d.readUInt32LE(12),
    curve: readKey(d, 16),
    user: readKey(d, 48),
    quoteAcc: readKey(d, 80),
    shareAcc: readKey(d, 112),
    amount: d.readBigUInt64LE(144),
    minOut: d.readBigUInt64LE(152),
    requestSlot: d.readBigUInt64LE(160),
    requestTime: d.readBigInt64LE(168),
    lockLot: d.readUInt32LE(176),
  };
}

export function decodeResetRecordV2(raw) {
  const d = requireHeader(raw, G2_SIZES.resetRecord, G2_MAGICS.resetRecord, 'resetRecord');
  return {
    bump: d[8],
    resetNonce: d.readUInt16LE(10),
    curve: readKey(d, 16),
    oldShareMint: readKey(d, 48),
    remainingSupply: d.readBigUInt64LE(80),
    remainingReserve: d.readBigUInt64LE(88),
  };
}

export function decodeLockLotV2(raw) {
  const d = requireHeader(raw, G2_SIZES.lockLot, G2_MAGICS.lockLot, 'lockLot');
  return {
    bump: d[8],
    collected: d[9] === 1,
    lot: d.readUInt32LE(12),
    epoch: d.readBigUInt64LE(16),
    curve: readKey(d, 24),
    holder: readKey(d, 56),
    start: d.readBigUInt64LE(88),
    lockedShares: d.readBigUInt64LE(96),
  };
}

export function decodeEpochEndV2(raw) {
  const d = requireHeader(raw, G2_SIZES.epochEnd, G2_MAGICS.epochEnd, 'epochEnd');
  return {
    epoch: d.readBigUInt64LE(8),
    locked: d.readBigUInt64LE(16),
    payout: d.readBigUInt64LE(24),
  };
}

export function decodeFeedV2(raw) {
  const d = requireHeader(raw, G2_SIZES.feed, G2_MAGICS.feedDisc, 'feed');
  return {
    writeAuthority: readKey(d, 8),
    status: d[40],
    mint: readKey(d, 41),
    price: d.readBigUInt64LE(73),
    conf: d.readBigUInt64LE(81),
    expo: d.readInt32LE(89),
    publishTime: d.readBigInt64LE(93),
    prevPublishTime: d.readBigInt64LE(101),
    emaPrice: d.readBigUInt64LE(109),
    emaConf: d.readBigUInt64LE(117),
    postedSlot: d.readBigUInt64LE(125),
    recordA: readKey(d, 136),
    recordB: readKey(d, 168),
    obsSlot: d.readBigUInt64LE(200),
    signedSlot: d.readBigUInt64LE(208),
    depthA: d.readBigUInt64LE(216),
    depthB: d.readBigUInt64LE(224),
    lotExp: d.readInt8(232),
    bump: d[233],
    venueA: d.readUInt16LE(234),
    venueB: d.readUInt16LE(236),
    flags: d[238],
    breakerState: d[239],
    refObsSlot: d.readBigUInt64LE(240),
    pendingBreakerPrice: d.readBigUInt64LE(248),
    pendingBreakerTime: d.readBigInt64LE(256),
    lastPairDigest: d.subarray(264, 288).toString('hex'),
  };
}

// ============================================================================
// Pure BigInt math helpers (mirroring PoolMath.lean & Pre.lean)
// ============================================================================

export function buyQuoteV2({ reserve, target, virtualQuote, virtualShares }, amount) {
  const r = BigInt(reserve);
  const t = BigInt(target);
  const vq = BigInt(virtualQuote);
  const vs = BigInt(virtualShares);
  const amt = BigInt(amount);
  const budget = mulDivFloor(amt, G2_BPS, G2_BPS + G2_CURVE_FEE_BPS);
  const rem = t > r ? t - r : 0n;
  const spend = budget < rem ? budget : rem;
  if (spend === 0n) return { spend: 0n, fee: 0n, minted: 0n, totalCost: 0n };
  const nextQuote = vq + spend;
  const minted = mulDivFloor(spend, vs, nextQuote);
  const fee = mulDivCeil(spend, G2_CURVE_FEE_BPS, G2_BPS);
  return { spend, fee, minted, totalCost: spend + fee };
}

export function sellQuoteV2({ reserve, virtualQuote, virtualShares }, supply, shares) {
  const r = BigInt(reserve);
  const vq = BigInt(virtualQuote);
  const vs = BigInt(virtualShares);
  const sup = BigInt(supply);
  const s = BigInt(shares);
  if (s <= 0n || s > sup) throw new Error('shares out of range');
  const output = s === sup ? r : mulDivFloor(s, vq, vs + s);
  const rawFee = output === 0n ? 0n : mulDivCeil(output, G2_CURVE_FEE_BPS, G2_BPS);
  const fee = output === 0n ? 0n : (rawFee < output - 1n ? rawFee : output - 1n);
  return { output, fee, net: output - fee };
}

export function availableQuoteV2(capital, equity, initialMargin) {
  const f = BigInt(capital);
  const e = BigInt(equity);
  const i = BigInt(initialMargin);
  if (i > e / 5n) return 0n;
  const slack = e - 5n * i;
  return f < slack ? f : slack;
}

export function lotPaymentV2(start, shares, total, quote) {
  const st = BigInt(start);
  const sh = BigInt(shares);
  const tot = BigInt(total);
  const q = BigInt(quote);
  const stop = st + sh;
  if (stop > tot) throw new Error('lot interval exceeds total');
  return mulDivFloor(q, stop, tot) - mulDivFloor(q, st, tot);
}

export function resetRefundV2(shares, remSupply, remReserve) {
  const s = BigInt(shares);
  const sup = BigInt(remSupply);
  const res = BigInt(remReserve);
  if (s <= 0n || s > sup) throw new Error('shares exceed remaining supply');
  return s === sup ? res : mulDivFloor(s, res, sup);
}

export function feeSplitV2(accrued, carry) {
  const a = BigInt(accrued);
  const c = BigInt(carry);
  const tail = (a % 5n) * 8000n + c;
  return { lpPart: (a / 5n) * 4n + tail / G2_BPS, nextCarry: tail % G2_BPS };
}

// ============================================================================
// Instruction builders (exact account counts & wire layouts)
// ============================================================================

const poolKeys = (ids, c, g) => [
  meta(c.curve, false, true),
  meta(c.shares, false, true),
  meta(g.market, false, true),
  meta(g.portfolio, false, true),
  meta(feedFor(ids, c.mintBase58), false, false),
  meta(g.reward, false, false),
  meta(c.feeEscrow, false, true),
  meta(ids.dex, false, true),
  meta(dexVaultOf(ids), false, true),
  meta(ids.quoteMint, false, false),
  meta(TOKEN_PROGRAM, false, false),
  meta(ids.core, false, false),
];

const requireU8 = (v, name) => {
  const n = Number(v);
  if (!Number.isInteger(n) || n < 0 || n > 255) throw new Error(`${name} must be a u8 (0..255)`);
  return n;
};

export const buildG2 = {
  open(ids, payer, c, tier = 0) {
    const data = Buffer.alloc(34);
    data[0] = G2_LAUNCH_OP.open;
    c.mint.copy(data, 1);
    data[33] = requireU8(tier, 'tier');
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(payer, true, true),
        meta(c.mintState, false, true),
        meta(c.curve, false, true),
        meta(c.shares, false, true),
        meta(c.escrow, false, true),
        meta(c.feeEscrow, false, true),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(SYSTEM_PROGRAM, false, false),
        meta(ids.dex, false, false),
        meta(dexVaultOf(ids), false, false),
      ],
    };
  },

  buy(ids, buyer, buyerQuote, buyerShares, c, amount, minShares, expectedTier, expectedEpoch, expectedResetNonce) {
    const data = Buffer.alloc(22);
    data[0] = G2_LAUNCH_OP.buy;
    data.writeBigUInt64LE(BigInt(amount), 1);
    data.writeBigUInt64LE(BigInt(minShares), 9);
    data[17] = requireU8(expectedTier, 'expectedTier');
    data.writeUInt16LE(Number(expectedEpoch), 18);
    data.writeUInt16LE(Number(expectedResetNonce), 20);
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(buyer, true, false),
        meta(c.curve, false, true),
        meta(c.shares, false, true),
        meta(buyerShares, false, true),
        meta(ids.quoteMint, false, false),
        meta(c.escrow, false, true),
        meta(buyerQuote, false, true),
        meta(c.feeEscrow, false, true),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  sell(ids, seller, sellerShares, sellerQuote, c, shares, minOut, flags = 0) {
    const data = Buffer.alloc(18);
    data[0] = G2_LAUNCH_OP.sell;
    data.writeBigUInt64LE(BigInt(shares), 1);
    data.writeBigUInt64LE(BigInt(minOut), 9);
    data[17] = requireU8(flags, 'flags');
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(seller, true, false),
        meta(c.curve, false, true),
        meta(c.shares, false, true),
        meta(sellerShares, false, true),
        meta(ids.quoteMint, false, false),
        meta(c.escrow, false, true),
        meta(sellerQuote, false, true),
        meta(c.feeEscrow, false, true),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  reopen(ids, c) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.reopen]),
      keys: [meta(c.curve, false, true)],
    };
  },

  graduate(ids, payer, c, g = graduationFor(ids, c.curve, 0)) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.graduate]),
      keys: [
        meta(payer, true, true),
        meta(c.curve, false, true),
        meta(SYSTEM_PROGRAM, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(ids.core, false, false),
        meta(ids.adapter, false, false),
        meta(ids.matcher, false, false),
        meta(ids.quoteMint, false, false),
        meta(c.escrow, false, true),
        meta(c.shares, false, false),
        meta(ids.dex, false, true),
        meta(dexVaultOf(ids), false, true),
        meta(g.market, false, true),
        meta(g.oracle, false, false),
        meta(g.adapter, false, true),
        meta(g.portfolio, false, true),
        meta(g.matcherCtx, false, true),
        meta(g.releaseEscrow, false, true),
        meta(feedFor(ids, c.mintBase58), false, false),
        meta(c.feeEscrow, false, true),
        meta(c.mintState, false, true),
        meta(g.depositEscrow, false, true),
        meta(g.shareEscrow, false, true),
      ],
    };
  },

  redeemResolved(ids, holder, holderShares, holderQuote, lockLot, c, g, shares, minOut, flags = 0, lot = 0) {
    const data = Buffer.alloc(22);
    data[0] = G2_LAUNCH_OP.redeemResolved;
    data.writeBigUInt64LE(BigInt(shares), 1);
    data.writeBigUInt64LE(BigInt(minOut), 9);
    data[17] = Number(flags);
    data.writeUInt32LE(Number(lot), 18);
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(holder, true, true),
        ...poolKeys(ids, c, g),
        meta(holderShares, false, true),
        meta(lockLot, false, true),
        meta(holderQuote, false, true),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  relaunch(ids, payer, c, prevCurve, prevMarket, tier = 0) {
    const data = Buffer.alloc(34);
    data[0] = G2_LAUNCH_OP.relaunch;
    c.mint.copy(data, 1);
    data[33] = requireU8(tier, 'tier');
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(payer, true, true),
        meta(c.mintState, false, true),
        meta(c.curve, false, true),
        meta(c.shares, false, true),
        meta(c.escrow, false, true),
        meta(c.feeEscrow, false, true),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(SYSTEM_PROGRAM, false, false),
        meta(ids.dex, false, false),
        meta(dexVaultOf(ids), false, false),
        meta(prevCurve, false, false),
        meta(prevMarket, false, false),
      ],
    };
  },

  settleFees(ids, c, g) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.settleFees]),
      keys: [
        meta(c.curve, false, true),
        meta(g.market, false, true),
        meta(g.portfolio, false, true),
        meta(g.reward, false, false),
        meta(c.feeEscrow, false, true),
        meta(ids.dex, false, true),
        meta(dexVaultOf(ids), false, true),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(ids.core, false, false),
      ],
    };
  },

  sweep(ids, c, treasuryAccount) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.sweep]),
      keys: [
        meta(c.curve, false, true),
        meta(c.feeEscrow, false, true),
        meta(ids.quoteMint, false, false),
        meta(treasuryAccount, false, true),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  resetUnderfundedCurve(ids, payer, c, resetAccs, newTier) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.resetUnderfundedCurve, requireU8(newTier, 'newTier')]),
      keys: [
        meta(payer, true, true),
        meta(c.curve, false, true),
        meta(c.shares, false, false),
        meta(resetAccs.nextShares, false, true),
        meta(c.escrow, false, true),
        meta(c.feeEscrow, false, true),
        meta(resetAccs.resetEscrow, false, true),
        meta(resetAccs.resetRecord, false, true),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  requestDeposit(ids, user, c, g, lpRequest, userQuote, userShares, amount, minOut, nonce) {
    const data = Buffer.alloc(21);
    data[0] = G2_LAUNCH_OP.requestDeposit;
    data.writeBigUInt64LE(BigInt(amount), 1);
    data.writeBigUInt64LE(BigInt(minOut), 9);
    data.writeUInt32LE(Number(nonce), 17);
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(user, true, true),
        meta(c.curve, false, true),
        meta(g.market, false, false),
        meta(g.depositEscrow, false, true),
        meta(lpRequest, false, true),
        meta(userQuote, false, true),
        meta(userShares, false, false),
        meta(c.shares, false, false),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  settleLocked(ids, payer, c, g, epochEnd) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.settleLocked]),
      keys: [
        meta(payer, true, true),
        ...poolKeys(ids, c, g),
        meta(g.releaseEscrow, false, true),
        meta(epochEnd, false, true),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  collectLocked(ids, holder, c, g, lockLot, epochEnd, holderQuote) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.collectLocked]),
      keys: [
        meta(holder, true, true),
        meta(c.curve, false, false),
        meta(lockLot, false, true),
        meta(epochEnd, false, false),
        meta(g.releaseEscrow, false, true),
        meta(holderQuote, false, true),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  recoverOrphan(ids, c, g, treasuryAccount) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.recoverOrphan]),
      keys: [...poolKeys(ids, c, g), meta(treasuryAccount, false, true)],
    };
  },

  requestRedeem(ids, user, c, g, lpRequest, userShares, userQuote, shares, minOut, flags, lockLotId, nonce) {
    const data = Buffer.alloc(26);
    data[0] = G2_LAUNCH_OP.requestRedeem;
    data.writeBigUInt64LE(BigInt(shares), 1);
    data.writeBigUInt64LE(BigInt(minOut), 9);
    data[17] = requireU8(flags, 'flags');
    data.writeUInt32LE(Number(lockLotId), 18);
    data.writeUInt32LE(Number(nonce), 22);
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(user, true, true),
        meta(c.curve, false, true),
        meta(g.market, false, false),
        meta(g.shareEscrow, false, true),
        meta(lpRequest, false, true),
        meta(userShares, false, true),
        meta(userQuote, false, false),
        meta(c.shares, false, false),
        meta(TOKEN_PROGRAM, false, false),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  assertPosition(ids, portfolio, market, side, basis) {
    const data = Buffer.alloc(10);
    data[0] = G2_LAUNCH_OP.assertPosition;
    data[1] = requireU8(side, 'side');
    data.writeBigUInt64LE(BigInt(basis), 2);
    return {
      programId: ids.launch,
      data,
      keys: [meta(portfolio, false, false), meta(market, false, false)],
    };
  },

  refundResetHolder(ids, holder, curve, resetRecord, oldShares, holderOldShares, resetEscrow, holderQuote, shares) {
    const data = Buffer.alloc(9);
    data[0] = G2_LAUNCH_OP.refundResetHolder;
    data.writeBigUInt64LE(BigInt(shares), 1);
    return {
      programId: ids.launch,
      data,
      keys: [
        meta(holder, true, false),
        meta(curve, false, false),
        meta(resetRecord, false, true),
        meta(oldShares, false, true),
        meta(holderOldShares, false, true),
        meta(resetEscrow, false, true),
        meta(holderQuote, false, true),
        meta(ids.quoteMint, false, false),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  refreshCapacity(ids, payer, c, g, newMatcherCtx) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.refreshCapacity]),
      keys: [
        meta(payer, true, true),
        meta(c.curve, false, true),
        meta(g.market, false, false),
        meta(g.portfolio, false, true),
        meta(g.adapter, false, false),
        meta(feedFor(ids, c.mintBase58), false, false),
        meta(newMatcherCtx, false, true),
        meta(ids.core, false, false),
        meta(ids.matcher, false, false),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  clearActiveMarket(ids, c, g) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.clearActiveMarket]),
      keys: [
        meta(c.mintState, false, true),
        meta(c.curve, false, false),
        meta(g.market, false, false),
      ],
    };
  },

  executeLpRequest(ids, payer, c, g, lpRequest, reqUser, reqQuote, reqShares, escrow, lockLot) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.executeLpRequest]),
      keys: [
        meta(payer, true, true),
        ...poolKeys(ids, c, g),
        meta(lpRequest, false, true),
        meta(reqUser, false, true),
        meta(reqQuote, false, true),
        meta(reqShares, false, true),
        meta(escrow, false, true),
        meta(lockLot, false, true),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  cancelLpRequest(ids, caller, c, g, lpRequest, reqUser, escrow, dest, mint) {
    return {
      programId: ids.launch,
      data: Buffer.from([G2_LAUNCH_OP.cancelLpRequest]),
      keys: [
        meta(caller, true, false),
        meta(c.curve, false, true),
        meta(g.market, false, false),
        meta(feedFor(ids, c.mintBase58), false, false),
        meta(lpRequest, false, true),
        meta(reqUser, false, true),
        meta(escrow, false, true),
        meta(dest, false, true),
        meta(mint, false, false),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  feedObserve(ids, payer, record) {
    return {
      programId: ids.feed,
      data: Buffer.from([G2_FEED_OP.observe]),
      keys: [
        meta(payer, true, true),
        meta(record, false, true),
        meta(INSTRUCTIONS_SYSVAR, false, false),
        meta(SYSTEM_PROGRAM, false, false),
      ],
    };
  },

  feedAggregate(ids, payer, feed, recA, recB, extras = [], armOnly = false) {
    return {
      programId: ids.feed,
      data: Buffer.from([armOnly ? G2_FEED_OP.armBreaker : G2_FEED_OP.aggregate]),
      keys: [
        meta(payer, true, true),
        meta(feed, false, true),
        meta(recA, false, false),
        meta(recB, false, false),
        meta(SYSTEM_PROGRAM, false, false),
        ...extras.map(e => meta(e, false, false)),
      ],
    };
  },

  adapterCrank(ids, g, feed) {
    return {
      programId: ids.adapter,
      data: Buffer.from([1]),
      keys: [
        meta(g.adapter, false, false),
        meta(g.market, false, true),
        meta(feed, false, false),
        meta(g.oracle, false, false),
        meta(ids.core, false, false),
      ],
    };
  },

  refreshLeg(ids, g) {
    return {
      programId: ids.core,
      data: Buffer.from([10, 0]),
      keys: [
        meta(ids.dex, false, true),
        meta(g.market, false, true),
        meta(g.portfolio, false, true),
      ],
    };
  },

  startWindDown(ids, g, caller) {
    return {
      programId: ids.core,
      data: Buffer.from([G2_CORE_OP.startWindDown]),
      keys: [meta(g.market, false, true), meta(caller, true, false)],
    };
  },

  resolveMarket(ids, g) {
    return {
      programId: ids.core,
      data: Buffer.from([G2_CORE_OP.resolveMarket]),
      keys: [meta(ids.dex, false, true), meta(g.market, false, true)],
    };
  },

  claimResolved(ids, g, portfolio = g.portfolio) {
    return {
      programId: ids.core,
      data: Buffer.from([G2_CORE_OP.claimResolved]),
      keys: [
        meta(ids.dex, false, true),
        meta(g.market, false, true),
        meta(portfolio, false, true),
      ],
    };
  },

  createAtaIdempotent(payer, owner, mint) {
    const ata = associatedTokenAddress(owner, mint);
    return {
      programId: ATA_PROGRAM,
      data: Buffer.from([1]),
      keys: [
        meta(payer, true, true),
        meta(ata, false, true),
        meta(owner, false, false),
        meta(mint, false, false),
        meta(SYSTEM_PROGRAM, false, false),
        meta(TOKEN_PROGRAM, false, false),
      ],
    };
  },

  computeLimit(units) {
    const data = Buffer.alloc(5);
    data[0] = 2;
    data.writeUInt32LE(Number(units), 1);
    return { programId: COMPUTE_BUDGET_PROGRAM, data, keys: [] };
  },
};
