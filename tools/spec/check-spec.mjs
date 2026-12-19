#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Validates the machine-readable specification of a generation (`spec/*.json`) and the generated sections of its
 * SPEC.md: structure (ids, layouts, references between the files) and arithmetic (every tier's derived terms and
 * every stated integer bound, recomputed with BigInt).
 *
 * Usage: node tools/spec/check-spec.mjs [generation directory]
 *        (default: protocol/generations/g0001, relative to the repository root)
 * Exit status: 0 when the specification is consistent, 1 otherwise.
 */
import {readFileSync, realpathSync} from 'node:fs';
import {releaseIdentityErrors, executableErrors} from './release-elf.mjs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {DEFAULT_DIR, DOCUMENTS, SPEC_FILES, staleSections} from './render-spec.mjs';
import {checkLockLifecycle, checkTransferAmounts} from './check-contracts.mjs';

const U64 = (1n << 64n) - 1n;
const U128 = (1n << 128n) - 1n;
const LEVELS = ['model', 'source definition', 'source semantics', 'test', 'conformance fixture'];
const TYPE_SIZE = {u8: 1, i8: 1, u16: 2, u32: 4, i32: 4, u64: 8, i64: 8, u128: 16, pubkey: 32};
const TYPE_MAX = {u8: 255n, u16: 65535n, u32: 4294967295n, u64: U64};
/** Constants that restate a value fixed in the unmodified upstream programs or in the token standard. */
export const UPSTREAM_MIRRORS = {BPS: 10_000n, POS_SCALE: 1_000_000n, QUOTE_DECIMALS: 6n, MAX_PRICE: 10n ** 12n, UPSTREAM_MAX_OI: 10n ** 13n, RESERVE_MULTIPLE: 5n};
/** Every constant and identity the specification text relies on, by id: removing one is an error even where the rules spell its value. */
export const REQUIRED_CONSTANTS = ['BPS', 'POS_SCALE', 'QUOTE_DECIMALS', 'SHARE_DECIMALS', 'CURVE_FEE_BPS', 'VIRTUAL_QUOTE_MULT', 'VIRTUAL_SHARES_MULT', 'BUFFER_SEED_BPS', 'REOPEN_DELAY_SECONDS',
  'MIN_PRICE', 'MAX_PRICE', 'GRADUATE_MIN_PRICE', 'GRADUATE_MAX_PRICE', 'LOT_EXP_MIN', 'LOT_EXP_MAX', 'PRICE_AGREEMENT_BPS', 'MAX_CONF_BPS', 'EVIDENCE_MAX_AGE_SLOTS', 'MAX_OBSERVATION_AGE_SECONDS',
  'MAX_CLOCK_SKEW_SECONDS', 'MAX_DEPTH', 'PUBLISHER_COUNT', 'PUBLISHER_THRESHOLD', 'DEPTH_RISK_NUM', 'DEPTH_RISK_DEN', 'INVENTORY_DEN', 'OI_NUM', 'OI_DEN', 'FILL_DEN', 'UPSTREAM_MAX_OI',
  'MAX_GRADUATION_OI_NOTIONAL', 'MARKET_IM_BPS', 'MARKET_MM_BPS', 'MARKET_LIQ_FEE_BPS', 'MARKET_TRADE_FEE_BPS', 'MARKET_MAX_MOVE_BPS', 'MARKET_MAX_STALENESS_SLOTS', 'MARKET_MIN_MM', 'MARKET_FUNDING_CFG',
  'ADAPTER_MAX_FEED_AGE_SECONDS', 'ADAPTER_MAX_CONF_BPS', 'ADAPTER_FUNDING_BPS_PER_STEP', 'MATCHER_BASE_SPREAD_BPS', 'MATCHER_REDUCE_SPREAD_BPS', 'MATCHER_MAX_SKEW_BPS', 'MATCHER_IMPACT_BPS',
  'MATCHER_CONF_MULT_BPS', 'MATCHER_MAX_UTIL_BPS', 'MATCHER_PAUSED', 'MATCHER_CROSS_BETA_BPS', 'MATCHER_TOXIC_FLOW_MAX_BPS', 'MATCHER_BASIS_SURCHARGE_BPS', 'MATCHER_QUAD_IMPACT_BPS', 'MATCHER_VOL_MULT_BPS',
  'MATCHER_EWMA_DECAY_SLOTS', 'MATCHER_CORR_GROUP', 'MATCHER_MAX_FEED_AGE_SECONDS', 'MATCHER_MAX_CONF_BPS', 'MATCHER_COOLDOWN_SLOTS', 'RESERVE_MULTIPLE', 'LP_FEE_SHARE_BPS', 'FLAG_ACCEPT_ZERO', 'FLAG_FORFEIT_RESIDUAL'];
export const REQUIRED_IDENTITIES = ['LAUNCH_PROGRAM', 'FEED_PROGRAM', 'CORE_PROGRAM', 'MATCHER_PROGRAM', 'ADAPTER_PROGRAM', 'DEX', 'QUOTE_MINT', 'TREASURY_OWNER', 'PUBLISHER_0', 'GENESIS_HASH',
  'FEED_QUOTE_MINT', 'TOKEN_PROGRAM', 'INCINERATOR', 'SYSTEM_PROGRAM', 'ED25519_PROGRAM', 'INSTRUCTIONS_SYSVAR'];
const group = v => String(v).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
/**
 * Where a rule spells the value of a constant: [constant, instruction, text built from the constant's value].
 * The rules stay readable with numbers in them, and a constant cannot drift away from the rule that uses it.
 */
export const LITERALS = [
  ['CURVE_FEE_BPS', 'launch.buy', v => `ceil(spend x ${v} / 10,000)`],
  ['CURVE_FEE_BPS', 'launch.buy', v => `floor(amount x 10,000 / ${group(10000n + v)})`],
  ['CURVE_FEE_BPS', 'launch.sell', v => `ceil(output x ${v} / 10,000)`],
  ['REOPEN_DELAY_SECONDS', 'launch.reopen', v => `now - curve.frozenAt >= ${v}`],
  ['BUFFER_SEED_BPS', 'launch.graduate', v => `floor(target x ${v} / 10,000)`],
  ['BUFFER_SEED_BPS', 'launch.sweep', v => `floor(target x ${v} / 10,000)`],
  ['DEPTH_RISK_NUM', 'launch.graduate', v => `floor(depth x ${v} / `],
  ['DEPTH_RISK_DEN', 'launch.graduate', v => ` / ${v}))`],
  ['INVENTORY_DEN', 'launch.graduate', v => `floor(riskBase / ${v})`],
  ['OI_NUM', 'launch.graduate', v => `floor(riskBase x ${v} / `],
  ['OI_DEN', 'launch.graduate', v => ` / ${v})`],
  ['FILL_DEN', 'launch.graduate', v => `floor(riskBase / ${v})`],
  ['POS_SCALE', 'launch.graduate', v => `floor(notional x ${group(v)} / price)`],
  ['UPSTREAM_MAX_OI', 'launch.graduate', v => `oiQuantity <= ${group(v)}`],
  ['MAX_GRADUATION_OI_NOTIONAL', 'launch.graduate', v => `<= ${group(v)}`],
  ['MAX_CONF_BPS', 'launch.graduate', v => `floor(price x ${v} / 10,000)`],
  ['MAX_CONF_BPS', 'feed.observe', v => `floor(message.price x ${v} / 10,000)`],
  ['MAX_CONF_BPS', 'feed.aggregate', v => `floor(price x ${v} / 10,000)`],
  ['PRICE_AGREEMENT_BPS', 'feed.aggregate', v => `floor(lo x ${v} / 10,000)`],
  ['EVIDENCE_MAX_AGE_SLOTS', 'launch.graduate', v => `slot - signedSlot <= ${v}`],
  ['MAX_CLOCK_SKEW_SECONDS', 'feed.aggregate', v => `obsTime - now <= ${v}`],
  ['EVIDENCE_MAX_AGE_SLOTS', 'feed.observe', v => `slot - signedSlot <= ${v}`],
  ['EVIDENCE_MAX_AGE_SLOTS', 'feed.aggregate', v => `slot - signedSlot <= ${v}`],
  ['MAX_OBSERVATION_AGE_SECONDS', 'feed.observe', v => `now - obsTime <= ${v}`],
  ['MAX_OBSERVATION_AGE_SECONDS', 'feed.aggregate', v => `now - obsTime <= ${v}`],
  ['MAX_CLOCK_SKEW_SECONDS', 'feed.observe', v => `obsTime - now <= ${v}`],
  ['MAX_CLOCK_SKEW_SECONDS', 'launch.graduate', v => `publishTime - now <= ${v}`],
  ['MATCHER_MAX_FEED_AGE_SECONDS', 'launch.graduate', v => `now - publishTime <= ${v}`],
  ['QUOTE_DECIMALS', 'feed.observe', v => `message.quoteDecimals = ${v}`],
  ...['launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'].map(id => ['MAX_CLOCK_SKEW_SECONDS', id, v => `publishTime - now <= ${v}`]),
  ...['launch.settleFees', 'launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'].map(id => ['LP_FEE_SHARE_BPS', id, v => `total = accrued x ${group(v)} + curve.feeCarry`]),
  ...['launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'].flatMap(id => [['RESERVE_MULTIPLE', id, v => `I > floor(E / ${v})`], ['RESERVE_MULTIPLE', id, v => `min(F, E - ${v} x I)`], ['MATCHER_MAX_FEED_AGE_SECONDS', id, v => `now - publishTime <= ${v}`], ['MAX_CONF_BPS', id, v => `floor(price x ${v} / 10,000)`]]),
  ['SHARE_DECIMALS', 'launch.open', v => `Token InitializeMint2 of shareMint: ${v} decimals`],
  ['QUOTE_DECIMALS', 'launch.buy', v => `authority buyer, ${v} decimals`],
];
/** Account counts of upstream instructions that have a short and a long form, from the pinned source (Core/VaultOps.lean:59-61: seven accounts and trailing market accounts). */
export const CALLEE_FORMS = {'core.withdrawCollateral': [7, 8]};
const NAME = /\b[A-Z][A-Z0-9]*(?:_[A-Z0-9]+)+\b/g;
/** Every UPPER_SNAKE name in the strings of `value`, recursively; text inside double quotes is a literal, not a name. */
export function namesIn(value, found = new Set()) {
  if (typeof value === 'string') for (const m of value.replace(/"[^"]*"/g, '').matchAll(NAME)) found.add(m[0]);
  else if (value && typeof value === 'object') for (const v of Object.values(value)) namesIn(v, found);
  return found;
}

export const typeSize = type => TYPE_SIZE[type] ?? (/^bytes\[(\d+)\]$/.test(type) ? Number(/^bytes\[(\d+)\]$/.exec(type)[1]) : null);
const ceilDiv = (a, b) => (a + b - 1n) / b;
const min = (a, b) => (a < b ? a : b);
const max = (a, b) => (a > b ? a : b);

/** floor(a x b / d) as lean-svm computes it: 128-bit product, error when the quotient does not fit u64. */
export function mulDiv(a, b, d, ceil = false) {
  if (d === 0n) throw new Error('mulDiv: division by zero');
  const product = a * b;
  if (product > U128) throw new Error('mulDiv: product exceeds 128 bits');
  const q = ceil ? ceilDiv(product, d) : product / d;
  if (q > U64) throw new Error('mulDiv: quotient exceeds u64');
  return q;
}

/** The three notional and quantity caps Graduate derives from a tier target, the signed depth and the price. */
export function deriveMarketTerms(k, target, depth, price) {
  const riskBase = min(target, mulDiv(depth, k.DEPTH_RISK_NUM, k.DEPTH_RISK_DEN));
  const notional = {inventory: riskBase / k.INVENTORY_DEN, oi: mulDiv(riskBase, k.OI_NUM, k.OI_DEN), fill: riskBase / k.FILL_DEN};
  const quantity = Object.fromEntries(Object.entries(notional).map(([name, n]) => [name, mulDiv(n, k.POS_SCALE, price)]));
  const oiNotionalAtPrice = mulDiv(quantity.oi, price, k.POS_SCALE, true);
  const ok = quantity.fill > 0n && quantity.oi <= k.UPSTREAM_MAX_OI && oiNotionalAtPrice <= k.MAX_GRADUATION_OI_NOTIONAL;
  return {riskBase, notional, quantity, oiNotionalAtPrice, ok};
}

/** Opening ask and bid of the upstream Matcher for mark = feed = price, at inventory `postInv` of `maxInv`. */
export function openingQuotes(k, price, conf, edgeBps) {
  const confPad = conf > 0n ? mulDiv(conf, k.MATCHER_CONF_MULT_BPS, k.BPS, true) : 0n;
  const band = mulDiv(price, k.MARKET_IM_BPS - k.MARKET_MM_BPS, k.BPS);
  const markHi = price + band;
  const markLo = price > band ? price - band : 1n;
  const refBuy = price + confPad;
  const ask = refBuy + mulDiv(refBuy, edgeBps, k.BPS, true);
  const refSell = price > confPad ? price - confPad : 0n;
  const bidDelta = mulDiv(refSell, edgeBps, k.BPS, true);
  const bid = refSell > bidDelta ? refSell - bidDelta : 0n;
  return {ask, bid, markHi, markLo, askOk: ask <= markHi && ask <= k.MAX_PRICE, bidOk: refSell > 0n && bid > 0n && bid >= markLo};
}

function readJson(dir, name, errors) {
  try { return JSON.parse(readFileSync(join(dir, 'spec', `${name}.json`), 'utf8')); } catch (e) { errors.push(`spec/${name}.json: ${e.message}`); return null; }
}

function unique(list, label, errors) {
  const seen = new Set();
  for (const item of list) { if (seen.has(item)) errors.push(`${label}: duplicate ${JSON.stringify(item)}`); seen.add(item); }
  return seen;
}

/** Fields must start at 0, follow each other without gap or overlap and end at `size`. */
export function tilingErrors(fields, size, label) {
  const errors = [];
  let offset = 0;
  for (const f of fields) {
    const s = typeSize(f.type);
    if (s === null) errors.push(`${label}.${f.name}: unknown type ${f.type}`);
    else if (f.size !== s) errors.push(`${label}.${f.name}: size ${f.size} does not match type ${f.type}`);
    if (f.offset < offset) errors.push(`${label}.${f.name}: offset ${f.offset} overlaps the previous field (ends at ${offset})`);
    if (f.offset > offset) errors.push(`${label}.${f.name}: gap before offset ${f.offset} (previous field ends at ${offset})`);
    offset = f.offset + f.size;
  }
  if (offset !== size) errors.push(`${label}: fields end at ${offset}, size is ${size}`);
  return errors;
}

/** A partial view: fields inside the size, no two overlapping. */
export function viewErrors(fields, size, label) {
  const errors = [];
  const sorted = [...fields].sort((a, b) => a.offset - b.offset);
  let end = 0;
  for (const f of sorted) {
    if (typeSize(f.type) !== f.size) errors.push(`${label}.${f.name}: size ${f.size} does not match type ${f.type}`);
    if (f.offset < end) errors.push(`${label}.${f.name}: offset ${f.offset} overlaps the previous field`);
    end = f.offset + f.size;
    if (end > size) errors.push(`${label}.${f.name}: ends at ${end}, beyond size ${size}`);
  }
  return errors;
}

function checkTerms(terms, errors) {
  const E = msg => errors.push(`terms: ${msg}`);
  unique(terms.constants.map(c => c.id), 'terms.constants', errors);
  unique(terms.tiers.map(t => t.id), 'terms.tiers', errors);
  const k = {};
  for (const c of terms.constants) {
    let v;
    try { v = BigInt(c.value); } catch { E(`${c.id}: value ${c.value} is not an integer`); continue; }
    if (c.type === 'i8') { if (v < -128n || v > 127n) E(`${c.id}: out of range for i8`); } else if (!(c.type in TYPE_MAX)) E(`${c.id}: unknown type ${c.type}`);
    else if (v < 0n || v > TYPE_MAX[c.type]) E(`${c.id}: ${c.value} out of range for ${c.type}`);
    if (!c.unit || !c.derivation) E(`${c.id}: unit and derivation are required`);
    k[c.id] = v;
  }
  const need = ['BPS', 'POS_SCALE', 'CURVE_FEE_BPS', 'VIRTUAL_QUOTE_MULT', 'VIRTUAL_SHARES_MULT', 'BUFFER_SEED_BPS', 'MIN_PRICE', 'MAX_PRICE', 'GRADUATE_MIN_PRICE', 'GRADUATE_MAX_PRICE',
    'PRICE_AGREEMENT_BPS', 'MAX_CONF_BPS', 'MAX_DEPTH', 'DEPTH_RISK_NUM', 'DEPTH_RISK_DEN', 'INVENTORY_DEN', 'OI_NUM', 'OI_DEN', 'FILL_DEN', 'UPSTREAM_MAX_OI', 'MAX_GRADUATION_OI_NOTIONAL',
    'MARKET_IM_BPS', 'MARKET_MM_BPS', 'MARKET_LIQ_FEE_BPS', 'MARKET_TRADE_FEE_BPS', 'MARKET_MAX_MOVE_BPS', 'MARKET_MAX_STALENESS_SLOTS', 'MARKET_MIN_MM', 'ADAPTER_MAX_FEED_AGE_SECONDS',
    'ADAPTER_MAX_CONF_BPS', 'ADAPTER_FUNDING_BPS_PER_STEP', 'MATCHER_BASE_SPREAD_BPS', 'MATCHER_REDUCE_SPREAD_BPS', 'MATCHER_MAX_SKEW_BPS', 'MATCHER_IMPACT_BPS', 'MATCHER_CONF_MULT_BPS',
    'MATCHER_MAX_UTIL_BPS', 'MATCHER_PAUSED', 'MATCHER_CROSS_BETA_BPS', 'MATCHER_TOXIC_FLOW_MAX_BPS', 'MATCHER_BASIS_SURCHARGE_BPS', 'MATCHER_QUAD_IMPACT_BPS', 'MATCHER_VOL_MULT_BPS',
    'MATCHER_MAX_FEED_AGE_SECONDS', 'MATCHER_MAX_CONF_BPS', 'MATCHER_COOLDOWN_SLOTS', 'RESERVE_MULTIPLE', 'LP_FEE_SHARE_BPS', 'LOT_EXP_MIN', 'LOT_EXP_MAX', 'PUBLISHER_COUNT', 'PUBLISHER_THRESHOLD'];
  const missing = [...new Set([...need, ...REQUIRED_CONSTANTS])].filter(id => !(id in k));
  if (missing.length) { E(`missing constants: ${missing.join(', ')}`); return {k, tiers: []}; }
  const missingIdentities = REQUIRED_IDENTITIES.filter(id => !terms.identities.some(i => i.id === id));
  if (missingIdentities.length) E(`missing identities: ${missingIdentities.join(', ')}`);
  unique(terms.venues.map(v => v.id), 'terms.venues ids', errors);
  unique(terms.venues.map(v => v.dexProgram), 'terms.venues DEX programs', errors);
  for (const v of terms.venues) if (!Number.isInteger(v.id) || v.id < 1 || v.id > 65535) E(`venue id ${v.id} does not fit the u16 of the message (0 is not a venue)`);
  for (const t of terms.tiers) if (!Number.isInteger(t.id) || t.id < 0 || t.id > 255) E(`tier id ${t.id} does not fit one byte`);
  const req = (cond, msg) => { if (!cond) E(msg); };
  for (const [id, value] of Object.entries(UPSTREAM_MIRRORS)) req(k[id] === value, `${id} must be ${value}: it restates a value fixed upstream`);

  // Price domain: the mark can always move and the agreement band is never empty.
  const halfStep = k.MARKET_MAX_MOVE_BPS >> 1n;
  req(mulDiv(k.MIN_PRICE, halfStep, k.BPS) >= halfStep, 'at MIN_PRICE the per-slot half step is below its bps count (the mark could stall)');
  req(mulDiv(k.MIN_PRICE, k.PRICE_AGREEMENT_BPS, k.BPS) >= k.PRICE_AGREEMENT_BPS, 'at MIN_PRICE the agreement band is coarser than 1 bp');
  req(k.MIN_PRICE <= k.GRADUATE_MIN_PRICE && k.GRADUATE_MIN_PRICE <= k.GRADUATE_MAX_PRICE && k.GRADUATE_MAX_PRICE <= k.MAX_PRICE, 'price bounds are not ordered');
  req(k.GRADUATE_MIN_PRICE / k.MIN_PRICE >= 1000n, 'less than three decimal orders between the floor and the migration window');
  req(k.MAX_PRICE / (k.GRADUATE_MAX_PRICE + 1n) >= 1000n, 'less than three decimal orders between the migration window and MAX_PRICE');
  req(k.LOT_EXP_MIN < 0n && k.LOT_EXP_MAX > 0n, 'lot exponent range must include both signs');
  req(k.MAX_CONF_BPS <= k.ADAPTER_MAX_CONF_BPS && k.MAX_CONF_BPS <= k.MATCHER_MAX_CONF_BPS, 'FEED could write a feed the Adapter or Matcher refuses as wide');
  req(2n * k.MAX_DEPTH <= U64, 'the sum of two depths can exceed u64');
  req(k.PUBLISHER_THRESHOLD >= 1n && k.PUBLISHER_THRESHOLD <= k.PUBLISHER_COUNT, 'signer threshold out of range');

  // Upstream parameter rules, recomputed (Core CreateMarket, Matcher InitOracleAmm, Vault InitVault, Adapter InitAdapter).
  const k5 = 5n * k.MARKET_MAX_MOVE_BPS + (k.MARKET_MAX_MOVE_BPS * k.MARKET_MAX_MOVE_BPS * 12n + 9999n) / 10000n;
  const liqAtP5 = k.MARKET_LIQ_FEE_BPS + (k.MARKET_LIQ_FEE_BPS * k5 + 9999n) / 10000n;
  req(k.MARKET_MIN_MM > 0n, 'Core: minMm must be positive');
  req(k.MARKET_MM_BPS > 0n && k.MARKET_MM_BPS < k.MARKET_IM_BPS && k.MARKET_IM_BPS <= k.BPS, 'Core: margin bps out of order');
  req(k.MARKET_LIQ_FEE_BPS <= k.MARKET_MM_BPS && k.MARKET_MAX_MOVE_BPS <= 1500n, 'Core: liquidation fee or move limit out of range');
  req(k5 + liqAtP5 <= k.MARKET_MM_BPS && k.MARKET_MM_BPS + k.MARKET_MAX_MOVE_BPS <= k.MARKET_IM_BPS, 'Core: five-step move plus liquidation fee exceeds the maintenance margin');
  req(k.MARKET_TRADE_FEE_BPS <= 1000n, 'Core: trade fee above 1,000 bps');
  req(k.MARKET_MAX_STALENESS_SLOTS >= 1n && k.MARKET_MAX_STALENESS_SLOTS <= 9000n, 'Core: staleness limit out of range');
  req(k.MATCHER_BASE_SPREAD_BPS >= 1n && k.MATCHER_REDUCE_SPREAD_BPS <= k.MATCHER_BASE_SPREAD_BPS && k.MATCHER_BASE_SPREAD_BPS <= k.BPS, 'Matcher: spreads out of range');
  req(k.MATCHER_CROSS_BETA_BPS <= k.MATCHER_BASE_SPREAD_BPS && k.MATCHER_MAX_SKEW_BPS + k.MATCHER_CROSS_BETA_BPS <= k.MATCHER_BASE_SPREAD_BPS + k.MATCHER_REDUCE_SPREAD_BPS, 'Matcher: skew exceeds the spreads');
  req(k.MATCHER_MAX_SKEW_BPS <= k.BPS, 'Matcher: maximum skew above 10,000 bps');
  const funding = k.MARKET_FUNDING_CFG ?? 0n;
  const maxFund = (funding >> 32n) & 0xFFFFn;
  req(funding === 0n || (maxFund >= 1n && maxFund <= 1000n), 'Core: packed funding configuration out of range');
  req(k.MATCHER_IMPACT_BPS <= k.BPS && k.MATCHER_QUAD_IMPACT_BPS <= k.BPS && k.MATCHER_TOXIC_FLOW_MAX_BPS <= k.BPS && k.MATCHER_BASIS_SURCHARGE_BPS <= 50000n && k.MATCHER_VOL_MULT_BPS <= 50000n, 'Matcher: surcharge terms out of range');
  req(k.MATCHER_CONF_MULT_BPS >= 10000n && k.MATCHER_CONF_MULT_BPS <= 50000n && k.MATCHER_MAX_UTIL_BPS >= 1n && k.MATCHER_MAX_UTIL_BPS <= 20000n, 'Matcher: confidence multiplier or utilisation out of range');
  req(k.MATCHER_MAX_FEED_AGE_SECONDS >= 1n && k.MATCHER_MAX_FEED_AGE_SECONDS <= 300n && k.MATCHER_MAX_CONF_BPS <= 500n && k.MATCHER_COOLDOWN_SLOTS <= 1512000n && k.MATCHER_PAUSED <= 1n, 'Matcher: market descriptor out of range');
  req(k.ADAPTER_MAX_FEED_AGE_SECONDS >= 1n && k.ADAPTER_MAX_FEED_AGE_SECONDS <= 9000n && k.ADAPTER_MAX_CONF_BPS <= k.BPS && k.ADAPTER_FUNDING_BPS_PER_STEP <= k.BPS, 'Adapter: parameters out of range');
  req(k.BUFFER_SEED_BPS <= k.CURVE_FEE_BPS, 'the buffer seed exceeds what the curve fee collects at the target');

  // Opening quotes stay inside the band Core hands the Matcher, at the worst edge and the widest confidence.
  const edge = k.MATCHER_BASE_SPREAD_BPS + k.MATCHER_MAX_SKEW_BPS + k.MATCHER_IMPACT_BPS + k.MATCHER_QUAD_IMPACT_BPS + 2n * k.MATCHER_TOXIC_FLOW_MAX_BPS + k.MATCHER_BASIS_SURCHARGE_BPS + k.MARKET_TRADE_FEE_BPS;
  for (const price of [k.MIN_PRICE, k.GRADUATE_MIN_PRICE, k.GRADUATE_MAX_PRICE, k.MAX_PRICE / 2n]) {
    for (const conf of [0n, mulDiv(price, k.MAX_CONF_BPS, k.BPS)]) {
      const q = openingQuotes(k, price, conf, edge);
      req(q.askOk && q.bidOk, `opening quote outside the band at price ${price}, confidence ${conf} (ask ${q.ask} vs ${q.markHi}, bid ${q.bid} vs ${q.markLo})`);
    }
  }

  // Tiers.
  const tiers = [];
  for (const t of terms.tiers) {
    const label = `tier ${t.id}`;
    const T = BigInt(t.targetUsdc) * 1_000_000n;
    if (String(T) !== t.target) E(`${label}: target ${t.target} is not ${t.targetUsdc} USDC in atoms`);
    const expect = {
      virtualQuote: k.VIRTUAL_QUOTE_MULT * T,
      virtualShares: k.VIRTUAL_SHARES_MULT * T,
      bufferSeed: T * k.BUFFER_SEED_BPS / k.BPS,
      fullInventoryNotional: T / k.INVENTORY_DEN,
      fullOiNotional: T * k.OI_NUM / k.OI_DEN,
      fullFillNotional: T / k.FILL_DEN,
      depthForFullCapacity: ceilDiv(T * k.DEPTH_RISK_DEN, k.DEPTH_RISK_NUM),
      sharesAtTargetSingleBuy: T * (k.VIRTUAL_SHARES_MULT * T) / (k.VIRTUAL_QUOTE_MULT * T + T),
    };
    for (const [name, value] of Object.entries(expect)) if (String(value) !== t.derived?.[name]) E(`${label}: derived.${name} is ${t.derived?.[name]}, computed ${value}`);
    if (!Array.isArray(t.clusters) || t.clusters.length === 0) E(`${label}: clusters missing`);
    if (t.clusters.length !== 1 || t.clusters[0] !== terms.releaseProfile?.cluster) E(`${label}: a tier is compiled for the cluster of the release profile only`);
    try {
      const vq = expect.virtualQuote, vs = expect.virtualShares;
      req(vq + T <= U64 && vs <= U64, `${label}: virtual reserves exceed u64`);
      // Buy at the extremes: the whole target in one purchase, and the largest possible input amount.
      const sharesAll = mulDiv(T, vs, vq + T);
      req(sharesAll > 0n && sharesAll < vs, `${label}: a purchase of the whole target mints no shares or all virtual shares`);
      req(mulDiv(U64, k.BPS, k.BPS + k.CURVE_FEE_BPS) <= U64, `${label}: buy budget overflows`);
      const feeAll = mulDiv(T, k.CURVE_FEE_BPS, k.BPS, true);
      req(T + feeAll <= U64, `${label}: spend plus fee overflows`);
      // The smallest purchase mints at least one share atom per quote atom at the end of the curve.
      req(mulDiv(1n, vs - sharesAll, vq + T) >= 1n, `${label}: one quote atom buys no share at the end of the curve`);
      // Sell and Claim products with the largest operands.
      req(sharesAll * (vq + T) <= U128 && sharesAll * U64 <= U128, `${label}: sell or claim product exceeds 128 bits`);
      req(expect.bufferSeed > 0n && expect.bufferSeed <= mulDiv(T, k.CURVE_FEE_BPS, k.BPS), `${label}: buffer seed is zero or not covered by the curve fee`);
      // Caps at both edges of the migration window, at full depth and at the admission depth.
      const admissionDepth = BigInt(terms.admission.minimumQuoteUsdTogether) * 1_000_000n;
      for (const depth of [expect.depthForFullCapacity, admissionDepth, 2n * k.MAX_DEPTH]) {
        for (const price of [k.GRADUATE_MIN_PRICE, k.GRADUATE_MAX_PRICE]) {
          const m = deriveMarketTerms(k, T, depth, price);
          req(m.ok, `${label}: caps out of bounds at depth ${depth}, price ${price}`);
          req(m.quantity.fill <= m.quantity.inventory && m.quantity.inventory <= m.quantity.oi, `${label}: caps not ordered at depth ${depth}, price ${price}`);
          req(m.notional.inventory <= mulDiv(depth, 1n, 100n) || m.riskBase === T, `${label}: inventory cap above 1 % of depth`);
          // Core CreateMarket and every later oracle update: notional at up to 1,000 times the price stays below 10^17.
          const later = min(price * 1000n, k.MAX_PRICE);
          req(mulDiv(m.quantity.oi, later, k.POS_SCALE, true) <= 10n ** 17n, `${label}: open-interest notional exceeds the upstream market limit after a 1,000-fold rise`);
        }
      }
      const full = deriveMarketTerms(k, T, expect.depthForFullCapacity, k.GRADUATE_MIN_PRICE);
      req(full.riskBase === T && full.notional.inventory === expect.fullInventoryNotional, `${label}: depthForFullCapacity does not give full capacity`);
      // No accepted price makes Core refuse an oracle update: the notional at MAX_PRICE of the largest cap stays below 10^17.
      const widest = deriveMarketTerms(k, T, 2n * k.MAX_DEPTH, k.GRADUATE_MIN_PRICE);
      req(mulDiv(widest.quantity.oi, k.MAX_PRICE, k.POS_SCALE, true) < 10n ** 17n, `${label}: open-interest notional reaches the upstream market limit at MAX_PRICE`);
      // Settlement and collection multiply a share count or lot endpoint by full-width equity.
      req(U64 * U64 <= U128, `${label}: settlement product exceeds 128 bits`);
      req(mulDiv(U64, U64, U64) === U64, `${label}: full-epoch payout differs from equity`);
    } catch (e) { E(`${label}: ${e.message}`); }
    tiers.push({id: t.id, target: T, ...expect});
  }
  return {k, tiers};
}

function checkAccounts(accounts, pdas, identities, errors) {
  unique([...accounts.accounts, ...accounts.messages].map(a => a.id), 'accounts ids', errors);
  unique(accounts.foreignViews.map(a => a.id), 'accounts.foreignViews ids', errors);
  unique(pdas.pdas.map(p => p.id), 'pdas ids', errors);
  const pdaIds = new Set(pdas.pdas.map(p => p.id));
  for (const a of [...accounts.accounts, ...accounts.messages]) {
    unique(a.fields.map(f => f.name), `accounts.${a.id} fields`, errors);
    errors.push(...tilingErrors(a.fields, a.size, `accounts.${a.id}`));
    if (a.pda && !pdaIds.has(a.pda)) errors.push(`accounts.${a.id}: unknown PDA ${a.pda}`);
  }
  for (const v of accounts.foreignViews) errors.push(...viewErrors(v.fields, v.size, `accounts.foreignViews.${v.id}`));
  for (const a of accounts.accounts) if (!identities.has(a.owner)) errors.push(`accounts.${a.id}: unknown owner identity ${a.owner}`);
  for (const p of pdas.pdas) if (!identities.has(p.program)) errors.push(`pdas.${p.id}: unknown program identity ${p.program}`);
  for (const t of [...accounts.tokenAccounts, ...accounts.upstreamAccounts]) if (!pdaIds.has(t.pda)) errors.push(`accounts.${t.id}: unknown PDA ${t.pda}`);
  const holders = new Set([...accounts.accounts.map(a => `accounts.${a.id}`), ...accounts.tokenAccounts.map(a => `tokenAccounts.${a.id}`), ...accounts.upstreamAccounts.map(a => `upstreamAccounts.${a.id}`)]);
  for (const p of pdas.pdas) {
    if (/^(accounts|tokenAccounts|upstreamAccounts)\./.test(p.holds) && !holders.has(p.holds)) errors.push(`pdas.${p.id}: holds unknown ${p.holds}`);
    if (!Array.isArray(p.seeds) || p.seeds.length === 0) errors.push(`pdas.${p.id}: no seeds`);
  }
  // A view that mirrors a PerpUp account must have its size and, field by field, its offsets and types.
  for (const v of accounts.foreignViews.filter(x => x.mirrors)) {
    const source = accounts.accounts.find(a => a.id === v.mirrors);
    if (!source) { errors.push(`accounts.foreignViews.${v.id}: mirrors unknown account ${v.mirrors}`); continue; }
    if (v.size !== source.size) errors.push(`accounts.foreignViews.${v.id}: size ${v.size} differs from accounts.${source.id} (${source.size})`);
    for (const f of v.fields) {
      const m = source.fields.find(x => x.name === f.name);
      if (!m || m.offset !== f.offset || m.type !== f.type) errors.push(`accounts.foreignViews.${v.id}.${f.name}: does not match accounts.${source.id}`);
    }
  }
}

function checkInstructions(instructions, errorsFile, cpi, pdas, terms, identities, errors) {
  const ids = unique(instructions.instructions.map(i => i.id), 'instructions ids', errors);
  const cpiIds = unique(cpi.contracts.map(c => c.id), 'cpi ids', errors);
  const contractById = Object.fromEntries(cpi.contracts.map(c => [c.id, c]));
  const createSequence = cpi.procedures?.create?.contracts ?? [];
  const tokens = new Set(errorsFile.tokens ?? []);
  const kinds = new Set(Object.keys(instructions.accountKinds ?? {}));
  const forms = [];
  const programIdentity = {launch: 'LAUNCH_PROGRAM', feed: 'FEED_PROGRAM'};
  for (const i of instructions.instructions) {
    const program = i.id.split('.')[0];
    // Only an address derived by the calling program can sign with seeds.
    const ownPdas = new Set(pdas.pdas.filter(p => p.program === programIdentity[program]).map(p => p.id));
    const signingPdas = new Set(pdas.pdas.filter(p => p.program === programIdentity[program] && p.signs).map(p => p.id));
    const table = errorsFile.programs[program];
    if (!table) { errors.push(`${i.id}: no error table for program ${program}`); continue; }
    const codes = new Set(table.codes.map(c => c.code));
    if (!Number.isInteger(i.opcode) || i.opcode < 0 || i.opcode > 255) errors.push(`${i.id}: opcode ${i.opcode} does not fit one byte`);
    // The first check is the dispatch: it names the opcode, the account counts and the data length of the forms.
    const first = String(i.checks[0]?.rule ?? '');
    const counts = i.forms.map(f => f.accounts).join(' or ');
    const dispatch = new RegExp(`[Oo]pcode ${i.opcode} with ${counts} accounts?\\b`);
    if (!dispatch.test(first) || !new RegExp(`\\b${i.forms[0].dataLength} data bytes?\\b`).test(first)) errors.push(`${i.id}: the first check must state opcode ${i.opcode}, ${counts} accounts and ${i.forms[0].dataLength} data bytes`);
    i.accounts.forEach((a, n) => {
      if (a.index !== n) errors.push(`${i.id}: account ${a.name} has index ${a.index}, expected ${n}`);
      if (!kinds.has(a.kind)) errors.push(`${i.id}: account ${a.name} has unknown kind ${a.kind}`);
      if ((a.kind === 'signer') !== a.signer) errors.push(`${i.id}: account ${a.name}: kind signer and the signer flag must go together`);
    });
    unique(i.accounts.map(a => a.name), `${i.id} accounts`, errors);

    // Data: consecutive fields, the opcode first; forms: the long form uses every account, a short form drops exactly the optional ones.
    const dataLength = i.data.reduce((sum, d) => sum + d.size, 0);
    let offset = 0;
    for (const d of i.data) { if (d.offset !== offset || typeSize(d.type) !== d.size) errors.push(`${i.id}: data field ${d.name} is not at offset ${offset} or has the wrong size`); offset += d.size; }
    if (i.data[0]?.name !== 'opcode' || i.data[0].type !== 'u8') errors.push(`${i.id}: the first data byte must be the opcode`);
    const optional = i.accounts.filter(a => a.optional).length;
    const firstOptional = i.accounts.findIndex(a => a.optional);
    if (firstOptional !== -1 && i.accounts.slice(firstOptional).some(a => !a.optional)) errors.push(`${i.id}: optional accounts must be the last accounts`);
    const allowed = optional ? [i.accounts.length - optional, i.accounts.length] : [i.accounts.length];
    if (JSON.stringify(i.forms.map(f => f.accounts)) !== JSON.stringify(allowed)) errors.push(`${i.id}: forms have ${i.forms.map(f => f.accounts).join(' and ')} accounts, the account list allows ${allowed.join(' and ')}`);
    for (const f of i.forms) {
      if (f.dataLength !== dataLength) errors.push(`${i.id}: form data length ${f.dataLength}, fields sum to ${dataLength}`);
      forms.push(`${program}:${i.opcode}:${f.accounts}`);
    }

    // Checks: sequence, errors, and the CPI invocations of callee and create rows.
    i.checks.forEach((c, n) => {
      if (c.n !== n + 1) errors.push(`${i.id}: check ${c.n} is out of sequence`);
      const known = typeof c.error === 'number' ? codes.has(c.error) : (table.builtin.includes(c.error) || tokens.has(c.error));
      if (!known) errors.push(`${i.id}: check ${c.n} uses unknown error ${c.error}`);
      for (const m of String(c.rule).matchAll(/\bcpi ([a-zA-Z0-9.]+[a-zA-Z0-9])/g)) if (!cpiIds.has(m[1])) errors.push(`${i.id}: check ${c.n} names unknown CPI contract ${m[1]}`);
      const invokes = c.error === 'callee' || c.error === 'create';
      if (invokes !== Array.isArray(c.cpi) || (invokes && c.cpi.length === 0)) { errors.push(`${i.id}: check ${c.n} must list its CPI invocations exactly when its error is callee or create`); return; }
      if (c.error === 'create' && JSON.stringify(c.cpi.map(x => x.contract)) !== JSON.stringify(createSequence)) errors.push(`${i.id}: check ${c.n} does not follow the create procedure of cpi.json`);
      const conditional = /^When [^:]+:/.exec(String(c.rule));
      if (c.error === 'create' && (conditional ? c.when !== conditional[0].slice(5, -1) : c.when !== undefined)) errors.push(`${i.id}: check ${c.n}: a conditional create row carries its condition as "when", an unconditional one carries none`);
      if (c.error !== 'create' && c.when !== undefined) errors.push(`${i.id}: check ${c.n}: only create rows carry a check-level "when"`);
      for (const x of c.cpi ?? []) {
        const contract = contractById[x.contract];
        if (!contract) { errors.push(`${i.id}: check ${c.n} invokes unknown CPI contract ${x.contract}`); continue; }
        if (x.form !== undefined && !(contract.forms ?? []).includes(x.form)) { errors.push(`${i.id}: check ${c.n} uses ${x.contract} with ${x.form} accounts, which is none of its forms`); continue; }
        if (contract.forms && x.form === undefined) { errors.push(`${i.id}: check ${c.n} must say which account form of ${x.contract} it uses`); continue; }
        const names = contract.accounts.slice(0, x.form ?? contract.accounts.length).map(a => a.name);
        if (JSON.stringify(Object.keys(x.accounts ?? {})) !== JSON.stringify(names)) { errors.push(`${i.id}: check ${c.n} must map exactly the accounts of ${x.contract} in order`); continue; }
        const bindings = contract.data.flatMap(d => d.binding === undefined ? [] : [d.binding]);
        for (const f of Object.keys(x.bind ?? {})) {
          if (!bindings.includes(f)) errors.push(`${i.id}: check ${c.n} binds ${f}, which is no variable data field of ${x.contract}`);
        }
        for (const f of bindings) {
          if (typeof x.bind?.[f] !== 'string' || x.bind[f].trim() === '') errors.push(`${i.id}: check ${c.n} must bind the ${f} of ${x.contract}`);
        }
        const passedNames = Object.values(x.accounts);
        if (new Set(passedNames).size !== passedNames.length) errors.push(`${i.id}: check ${c.n} passes one account for two accounts of ${x.contract}`);
        for (const a of contract.accounts.slice(0, x.form ?? contract.accounts.length)) {
          const passed = i.accounts.find(p => p.name === x.accounts[a.name]);
          if (!passed) { errors.push(`${i.id}: check ${c.n} passes unknown account ${x.accounts[a.name]} to ${x.contract} as ${a.name}`); continue; }
          // A CPI cannot be given a privilege the calling instruction does not hold.
          if (a.writable && !passed.writable) errors.push(`${i.id}: check ${c.n} passes ${passed.name} read-only but ${x.contract} writes ${a.name}`);
          // An account the short form lacks can only fill a slot the callee's short form lacks too.
          if (passed.optional && !a.optional) errors.push(`${i.id}: check ${c.n} passes optional account ${passed.name} for ${a.name}, which ${x.contract} always needs`);
          // Seeds sign for an address the calling program derives: in the create procedure for the account being created,
          // elsewhere only for a PDA that pdas.json declares as a signer.
          const viaSeeds = createSequence.includes(x.contract) ? ownPdas.has(passed.name) : signingPdas.has(passed.name);
          if (a.signedBy === 'transaction' && !passed.signer) errors.push(`${i.id}: check ${c.n} passes ${passed.name} without a signature but ${x.contract} needs ${a.name} to sign`);
          if (a.signedBy === 'pda' && !viaSeeds) errors.push(`${i.id}: check ${c.n}: ${x.contract} needs ${a.name} signed with seeds, but ${passed.name} is no program-derived account`);
          if (a.signedBy === 'either' && !passed.signer && !viaSeeds) errors.push(`${i.id}: check ${c.n}: nobody can sign for ${passed.name} as ${a.name} of ${x.contract}`);
        }
      }
    });
    const order = errorsFile.checkOrder?.[i.id];
    if (JSON.stringify(order) !== JSON.stringify(i.checks.map(c => c.error))) errors.push(`${i.id}: errors.json checkOrder differs from the checks of instructions.json`);
    if (i.phases) {
      i.phases.forEach((p, n) => { if (p.id !== n + 1) errors.push(`${i.id}: phase ${p.id} is out of sequence`); });
      const phaseIds = new Set(i.phases.map(p => p.id));
      const used = new Set(i.checks.map(c => c.phase));
      for (const c of i.checks) if (!phaseIds.has(c.phase)) errors.push(`${i.id}: check ${c.n} belongs to no phase of the phase list`);
      for (const p of i.phases) {
        if (!used.has(p.id)) errors.push(`${i.id}: phase ${p.id} has no check`);
        const expected = [...new Set(i.checks.filter(c => c.phase === p.id).flatMap(c => (c.cpi ?? []).map(x => x.contract)))];
        if (JSON.stringify(p.cpi) !== JSON.stringify(expected)) errors.push(`${i.id}: phase ${p.id} lists CPI contracts that differ from those of its checks`);
      }
      let last = 0;
      for (const c of i.checks) { if (c.phase < last) errors.push(`${i.id}: check ${c.n} goes back to phase ${c.phase}`); last = c.phase; }
    } else if (i.checks.some(c => c.phase !== undefined)) errors.push(`${i.id}: checks name phases but the instruction has no phase list`);
    if (!Array.isArray(i.effects) || i.effects.length === 0) errors.push(`${i.id}: effects missing`);
  }
  unique(forms, 'instruction forms (program:opcode:accounts)', errors);

  // The invocation sequence of every instruction is recorded a second time in cpi.json: contract, accounts passed, condition.
  const invocationKey = (x, c) => `${x.contract}(${Object.values(x.accounts ?? {}).join(', ')})${x.bind ? ` with ${Object.entries(x.bind).map(([f, v]) => `${f} = ${v}`).join(', ')}` : ''}${[c.when, x.when].filter(Boolean).map(w => ` when ${w}`).join('')}`;
  const sequences = Object.fromEntries(instructions.instructions
    .map(i => [i.id, i.checks.flatMap(c => (c.cpi ?? []).map(x => invocationKey(x, c)))]).filter(([, list]) => list.length));
  const recorded = cpi.invocationOrder ?? {};
  for (const id of new Set([...Object.keys(sequences), ...Object.keys(recorded)])) {
    if (JSON.stringify(sequences[id]) !== JSON.stringify(recorded[id])) errors.push(`${id}: the CPI invocations of its checks differ from cpi.json invocationOrder`);
  }

  // Checks two instructions share are one definition: each instruction contains exactly these rows, contiguously and in order.
  const REQUIRED_SHARED = {settle: ['launch.settleFees', 'launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'], nav: ['launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan']};
  for (const [id, text] of REQUIRED_RULES) {
    const ix = instructions.instructions.find(i => i.id === id);
    if (!ix || !ix.checks.some(c => String(c.rule).includes(text))) errors.push(`${id}: no check contains the required rule "${text.slice(0, 80)}${text.length > 80 ? '...' : ''}"`);
  }
  for (const [id, effect] of [['launch.settleLocked', 'epoch = curve.lockEpoch, shares = L, quote = pay. Curve: lockedShares = 0; lockEpoch += 1'], ['launch.redeem', 'start = curve.lockedShares (before this redemption), shares = lock, collected = 0. Curve: lockedShares += lock'], ['launch.collectLocked', 'lot.collected = 1'], ['launch.settleFees', 'curve.feeCarry = carry'], ['launch.deposit', 'curve.feeCarry = carry'], ['launch.redeem', 'curve.feeCarry = carry'], ['launch.settleLocked', 'curve.feeCarry = carry'], ['launch.recoverOrphan', 'curve.feeCarry = carry']]) {
    if (!(instructions.instructions.find(i => i.id === id)?.effects ?? []).some(e => e.includes(effect))) errors.push(`${id}: the effect "${effect}" is missing`);
  }
  for (const c of cpi.contracts) if (c.accounts.some(a => a.signedBy === 'pda') && (c.signerSeeds ?? []).length === 0) errors.push(`cpi.${c.id}: an account signs with seeds but no signer seeds are given`);
  // Custody: only these instructions take collateral out of the pool portfolio, and the matcher binding is written once.
  const usersOf = id => cpi.contracts.find(c => c.id === id)?.usedBy ?? [];
  if (JSON.stringify(usersOf('core.withdrawCollateral')) !== JSON.stringify(['launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'])) errors.push('cpi.core.withdrawCollateral: only Redeem, SettleLocked and RecoverOrphan may withdraw from the pool portfolio');
  if (JSON.stringify(usersOf('core.setPortfolioMatcher')) !== JSON.stringify(['launch.graduate']) || JSON.stringify(usersOf('core.initPortfolio')) !== JSON.stringify(['launch.graduate'])) errors.push('cpi: the pool portfolio is created and bound to its matcher in Graduate only');
  for (const [id, users] of Object.entries(REQUIRED_SHARED)) {
    const shared = (instructions.sharedChecks ?? []).find(x => x.id === id);
    if (!shared || JSON.stringify(shared.in) !== JSON.stringify(users) || shared.rows.length !== SHARED_ROWS[id]) errors.push(`instructions.sharedChecks: the ${id} checks must be shared by ${users.join(', ')}`);
  }
  for (const shared of instructions.sharedChecks ?? []) {
    const want = JSON.stringify(shared.rows.map(r => [r.error, r.rule]));
    for (const id of shared.in) {
      const ix = instructions.instructions.find(i => i.id === id);
      const rows = (ix?.checks ?? []).map(c => [c.error, c.rule]);
      const at = rows.findIndex(r => JSON.stringify(r) === JSON.stringify([shared.rows[0].error, shared.rows[0].rule]));
      if (at === -1 || JSON.stringify(rows.slice(at, at + shared.rows.length)) !== want) errors.push(`${id}: its checks do not contain the shared checks "${shared.id}" unchanged`);
    }
  }

  // A rule that spells the value of a constant must spell the value the constant has.
  const k = Object.fromEntries(terms.constants.map(c => [c.id, c.value]));
  for (const [constant, instructionId, text] of LITERALS) {
    const ix = instructions.instructions.find(i => i.id === instructionId);
    if (!ix || !(constant in k)) { errors.push(`validator: literal rule for ${constant} in ${instructionId} names an unknown constant or instruction`); continue; }
    const expected = text(/^-?\d+$/.test(k[constant]) ? BigInt(k[constant]) : k[constant]);
    const haystack = [...ix.checks.map(c => c.rule), ...ix.effects].join('\n');
    // The text must stand as written: a number that merely continues (150 in 1500) is another number.
    const escaped = expected.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const found = new RegExp(`${/^[\d]/.test(expected) ? '(?<![\\d,])' : ''}${escaped}${/\d$/.test(expected) ? '(?![\\d,]*\\d)' : ''}`).test(haystack);
    if (!found) errors.push(`${instructionId}: no rule contains "${expected}", the text that follows from ${constant} = ${k[constant]}`);
  }
  // Decimals are spelled wherever a rule names them: only the compiled values may appear.
  const decimals = new Set([k.SHARE_DECIMALS, k.QUOTE_DECIMALS]);
  for (const ix of instructions.instructions) for (const c of ix.checks) for (const m of String(c.rule).matchAll(/\b(\d+) decimals\b/g)) {
    if (!decimals.has(m[1])) errors.push(`${ix.id}: check ${c.n} spells ${m[1]} decimals, the constants say ${[...decimals].join(' or ')}`);
  }

  for (const [program, table] of Object.entries(errorsFile.programs)) {
    unique(table.codes.map(c => c.code), `errors.${program} codes`, errors);
    unique(table.codes.map(c => c.name), `errors.${program} names`, errors);
    const used = new Set(instructions.instructions.filter(i => i.id.startsWith(`${program}.`)).flatMap(i => i.checks.map(c => c.error)));
    for (const c of table.codes) if (!used.has(c.code)) errors.push(`errors.${program}: code ${c.code} (${c.name}) is used by no check`);
    for (const r of table.retired ?? []) if (table.codes.some(c => c.code === r)) errors.push(`errors.${program}: retired code ${r} is defined`);
  }
  for (const id of Object.keys(errorsFile.checkOrder ?? {})) if (!ids.has(id)) errors.push(`errors.checkOrder: unknown instruction ${id}`);

  for (const c of cpi.contracts) {
    if (!identities.has(c.callee)) errors.push(`cpi.${c.id}: unknown callee identity ${c.callee}`);
    c.accounts.forEach((a, n) => { if (a.index !== n) errors.push(`cpi.${c.id}: account ${a.name} has index ${a.index}`); });
    unique(c.accounts.map(a => a.name), `cpi.${c.id} accounts`, errors);
    for (const a of c.accounts) if (a.signer !== (a.signedBy !== undefined) || (a.signer && !['pda', 'transaction', 'either'].includes(a.signedBy))) errors.push(`cpi.${c.id}: account ${a.name} must say how it signs`);
    unique(c.data.flatMap(d => d.binding === undefined ? [] : [d.binding]), `cpi.${c.id} data bindings`, errors);
    let offset = 0;
    for (const d of c.data) {
      if (d.offset !== offset || typeSize(d.type) !== d.size) errors.push(`cpi.${c.id}: data at ${d.offset} is not at offset ${offset} or has the wrong size`);
      offset += d.size;
      if (d.binding !== undefined && !/^[a-z][A-Za-z0-9]*$/.test(d.binding)) errors.push(`cpi.${c.id}: invalid binding at byte ${d.offset}`);
      const literal = /^(-?\d+)\b/.exec(String(d.value));
      if (literal && d.type in TYPE_MAX && (BigInt(literal[1]) < 0n || BigInt(literal[1]) > TYPE_MAX[d.type])) errors.push(`cpi.${c.id}: value ${literal[1]} at offset ${d.offset} does not fit ${d.type}`);
      // A field filled from constants: every constant named must fit the field by type and by value.
      if (d.type in TYPE_MAX) for (const name of namesIn(String(d.value))) {
        const constant = terms.constants.find(t => t.id === name);
        if (!constant) continue;
        const fits = /^\d+$/.test(constant.value) && BigInt(constant.value) <= TYPE_MAX[d.type] && (TYPE_SIZE[constant.type] ?? 99) <= TYPE_SIZE[d.type];
        if (!fits) errors.push(`cpi.${c.id}: ${name} (${constant.type} ${constant.value}) does not fit the ${d.type} at offset ${d.offset}`);
      }
    }
    if (offset !== c.dataLength) errors.push(`cpi.${c.id}: data fields end at ${offset}, dataLength is ${c.dataLength}`);
    const optionalCount = c.accounts.filter(a => a.optional).length;
    const expectedForms = optionalCount ? [c.accounts.length - optionalCount, c.accounts.length] : undefined;
    if (JSON.stringify(c.forms) !== JSON.stringify(expectedForms)) errors.push(`cpi.${c.id}: forms must list the account counts with and without its optional accounts`);
    if (optionalCount && c.accounts.slice(0, c.accounts.length - optionalCount).some(a => a.optional)) errors.push(`cpi.${c.id}: optional accounts must be the last accounts`);
    if (c.id in CALLEE_FORMS && JSON.stringify(c.forms) !== JSON.stringify(CALLEE_FORMS[c.id])) errors.push(`cpi.${c.id}: the callee takes ${CALLEE_FORMS[c.id].join(' or ')} accounts`);
    for (const u of c.usedBy) if (!ids.has(u)) errors.push(`cpi.${c.id}: used by unknown instruction ${u}`);
    const users = instructions.instructions.filter(i => i.checks.some(x => (x.cpi ?? []).some(v => v.contract === c.id))).map(i => i.id);
    if (JSON.stringify(users) !== JSON.stringify(c.usedBy)) errors.push(`cpi.${c.id}: usedBy differs from the instructions whose checks invoke it (${users.join(', ') || 'none'})`);
    for (const key of ['preconditions', 'permittedMutations', 'postconditions']) if (!Array.isArray(c[key])) errors.push(`cpi.${c.id}: ${key} missing`);
    if (!c.source || !c.failure) errors.push(`cpi.${c.id}: source and failure are required`);
  }
  if (cpi.upstream?.percolatorLean !== terms.upstream?.percolatorLean || cpi.upstream?.leanSvm !== terms.upstream?.leanSvm) errors.push('cpi.upstream differs from terms.upstream');
  for (const id of createSequence) if (!cpiIds.has(id)) errors.push(`cpi.procedures.create: unknown contract ${id}`);
  // Every compiled name a rule or a CPI argument uses must be a constant or an identity.
  const known = new Set([...terms.constants.map(c => c.id), ...identities]);
  for (const name of namesIn([instructions.instructions.map(i => [i.checks.map(c => c.rule), i.effects, i.accounts.map(a => a.desc)]), cpi.contracts.map(c => [c.data, c.accounts])])) {
    if (!known.has(name)) errors.push(`unknown constant or identity ${name} in instructions.json or cpi.json`);
  }
  const envelopeIds = unique(cpi.envelopes.map(e => e.instruction), 'cpi.envelopes', errors);
  for (const id of ids) if (!envelopeIds.has(id)) errors.push(`cpi.envelopes: no envelope for ${id}`);
  for (const e of cpi.envelopes) {
    if (!ids.has(e.instruction)) errors.push(`cpi.envelopes: unknown instruction ${e.instruction}`);
    if (e.maxInvokeHeight > cpi.runtimeLimits.maxInvokeHeightAllowed - 1) errors.push(`cpi.envelopes: ${e.instruction} leaves no room for a wrapping program`);
    const ix = instructions.instructions.find(i => i.id === e.instruction);
    const callsOut = (ix?.checks ?? []).some(c => (c.cpi ?? []).length > 0);
    const nested = (ix?.checks ?? []).some(c => (c.cpi ?? []).some(x => NESTED_CPI.includes(x.contract)));
    if (nested && e.maxInvokeHeight < 3) errors.push(`cpi.envelopes: ${e.instruction} invoke height ${e.maxInvokeHeight} is below its nested CPIs`);
    if (!Number.isInteger(e.maxInvokeHeight) || e.maxInvokeHeight < (callsOut ? 2 : 1) || (!callsOut && e.maxInvokeHeight !== 1)) errors.push(`cpi.envelopes: ${e.instruction} invoke height ${e.maxInvokeHeight} does not match its CPIs`);
    if (!Number.isInteger(e.computeBudget)) errors.push(`cpi.envelopes: ${e.instruction} compute budget must be an integer`);
    if (!(e.computeBudget > 0 && e.computeBudget <= 1_400_000)) errors.push(`cpi.envelopes: ${e.instruction} compute budget out of range`);
  }
  for (const p of pdas.pdas) for (const m of String(p.createdBy).matchAll(/\b(launch|feed)\.[a-zA-Z]+/g)) if (!ids.has(m[0])) errors.push(`pdas.${p.id}: created by unknown instruction ${m[0]}`);
  return ids;
}

function checkGuarantees(guarantees, instructions, ids, errors) {
  const list = guarantees.guarantees;
  unique(list.map(g => g.id), 'guarantees ids', errors);
  list.forEach((g, n) => {
    const expected = `G-${String(n + 1).padStart(3, '0')}`;
    if (g.id !== expected) errors.push(`guarantees: ${g.id} should be ${expected}`);
    if (!g.title || !g.statement) errors.push(`${g.id}: title and statement are required`);
    for (const i of g.instructions) if (!ids.has(i)) errors.push(`${g.id}: unknown instruction ${i}`);
    if (!Array.isArray(g.evidence) || g.evidence.length === 0) errors.push(`${g.id}: no evidence`);
    for (const e of g.evidence ?? []) if (!LEVELS.includes(e.level) || !e.what) errors.push(`${g.id}: evidence level ${JSON.stringify(e.level)} is not one of ${LEVELS.join(', ')}`);
    if (g.status !== 'intended' && g.status !== 'established') errors.push(`${g.id}: status must be intended or established`);
    if (g.status === 'established' && !(g.evidence ?? []).every(e => typeof e.artifact === 'string' && e.artifact.length > 0)) errors.push(`${g.id}: status established needs an artifact for every evidence entry`);
    if (/\bprove[nd]\b/i.test(`${g.title} ${g.statement}`) && !LEVELS.some(l => `${g.statement}`.includes(l))) errors.push(`${g.id}: says proven without naming a level`);
  });
  for (const level of LEVELS) if (!guarantees.levels?.[level]) errors.push(`guarantees.levels: ${level} is not described`);
  // G-028 is checkable here: no exit instruction lists a treasury account.
  const exits = ['launch.buy', 'launch.sell', 'launch.reopen', 'launch.redeem', 'launch.settleLocked', 'launch.collectLocked'];
  for (const id of exits) {
    const i = instructions.instructions.find(x => x.id === id);
    if (!i) { errors.push(`${id}: exit instruction missing`); continue; }
    if (i.accounts.some(a => /treasury/i.test(a.name) || a.kind === 'treasury')) errors.push(`${i.id}: an exit instruction must not take a treasury account`);
  }
  // The guarantee inventory of this revision.
  const wanted = Array.from({length: 31}, (_, n) => `G-${String(n + 1).padStart(3, '0')}`);
  if (JSON.stringify(guarantees.guarantees.map(g => g.id)) !== JSON.stringify(wanted)) errors.push('guarantees: the inventory must be G-001 to G-031');
}

/** Validates the specification below `dir`. Returns `{errors, summary}`; `errors` is empty when it is consistent. */
/**
 * Rules of the pool that the validator holds a second time, independently of the authoring scripts: an instruction must
 * contain a check whose rule contains the text. A change of the arithmetic or of an account predicate in instructions.json
 * without the same change here is an error.
 */
export const REQUIRED_RULES = [
  ['launch.redeem', 'num = 0 when reserve x T <= L x E, else reserve x T - L x E; den = A x E; lock = 0 when num = 0, lock = shares when num >= den, else ceil(shares x num / den); pay = floor((shares - lock) x E / T)'],
  ['launch.redeem', 'forfeit = floor((shares - lock) x residual / T)'],
  ['launch.redeem', 'lockLot is PDA lockLot of (curve, holder, curve.lockEpoch, lot)'],
  ['launch.redeem', 'lockLot has no data'],
  ['launch.redeem', 'curve.lockEpoch < 18,446,744,073,709,551,615'],
  ['launch.settleLocked', 'L > 0, I = 0 and F = E'],
  ['launch.settleLocked', 'residual = 0'],
  ['launch.settleLocked', 'pay = floor(L x E / T)'],
  ['launch.settleLocked', 'lockEpochEnd is PDA lockEpochEnd of (curve, curve.lockEpoch) and has no data'],
  ['launch.settleLocked', 'releaseEscrow = curve.releaseEscrow'],
  ['launch.collectLocked', 'due = floor(P x b / U) - floor(P x a / U)'],
  ['launch.collectLocked', 'a + lot.shares <= U, where a = lot.start and U = lockEpochEnd.shares'],
  ['launch.collectLocked', 'lot.collected = 0'],
  ['launch.collectLocked', 'with lot.curve = the curve and lot.holder = holder, and it is PDA lockLot of (curve, holder, lot.epoch, lot.lot); releaseEscrow = curve.releaseEscrow'],
  ['launch.collectLocked', 'lockEpochEnd is PDA lockEpochEnd of (curve, lot.epoch)'],
  ['launch.collectLocked', 'its epoch field = lot.epoch'],
  ['launch.resetEmptyCurve', 'The share mint supply is 0'],
  ['launch.deposit', 'market.lastOracleSlot = Clock.slot'],
  ['launch.deposit', 'minted = floor(amount x T / E)'],
  ['launch.deposit', 'T + minted <= 18,446,744,073,709,551,615'],
  ['launch.deposit', 'cost = ceil(minted x E / T)'],
  ['launch.deposit', 'residual = 0'],
  ['launch.deposit', 'E > 0 and T > 0'],
  ['launch.recoverOrphan', 'T = 0'],
  ...['launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'].flatMap(id => [
    [id, 'A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm'],
    [id, 'Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q'],
    [id, 'postedSlot <= Clock.slot'],
    [id, 'market.markPrice = price'],
    [id, 'lastRefreshSlot = Clock.slot, bankruptMark = 0'],
    [id, 'lockedMm >= cachedMm, cachedMm = margin(market.mmBps) and cachedIm = margin(market.imBps)'],
  ]),
  ...['launch.settleFees', 'launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan'].map(id => [id, 'total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000']),
  ...[['launch.sell', 'sellerShares'], ['launch.redeem', 'holderShares']].map(([id, account]) => [id, `${account} is owned by SPL Token and 165 bytes long, and its token owner field is neither the System program nor the incinerator address`]),
];
/** Contracts whose callee makes a Token CPI of its own: an instruction that invokes one reaches invoke height 3. */
const NESTED_CPI = ['core.depositCollateral', 'core.withdrawCollateral', 'core.claimReward', 'core.depositBuffer'];
/** Rows the shared check blocks must have. */
const SHARED_ROWS = {settle: 3, nav: 6};

/** Reference model of the pool values and of Redeem (SPEC 10.1, 10.4), in exact integers. Returns null where the instruction fails. */
export function poolRedeem({A, L, E, F, I}, shares) {
  const T = A + L;
  if (T > U64 || shares <= 0n || shares > A) return null;
  const Q = I > E / 5n ? 0n : (F < E - 5n * I ? F : E - 5n * I);
  const reserve = E - Q;
  const num = reserve * T <= L * E ? 0n : reserve * T - L * E;
  const den = A * E;
  const lock = num === 0n ? 0n : num >= den ? shares : (shares * num + den - 1n) / den;
  const pay = (shares - lock) * E / T;
  return {lock, pay, Q, reserve, next: {A: A - shares, L: L + lock, E: E - pay, F: F - pay, I}};
}
/**
 * Reference model of the lock epochs (SPEC 10.5). `cls` is {epoch, escrow, settled: Map(epoch -> {shares, quote})} next to
 * the pool state (whose L is the locked shares of the current epoch); a lot is {epoch, start, shares, collected}.
 */
export const newLockClass = () => ({epoch: 0n, escrow: 0n, settled: new Map()});
/** The lock part of Redeem: a new lot of `lock` shares. Null where the instruction fails. */
export function lockInto(state, cls, lock) {
  if (lock <= 0n || cls.epoch >= U64 || state.L + lock > U64) return null;
  return {epoch: cls.epoch, start: state.L, shares: lock, collected: false};
}
/** SettleLocked. Null where the instruction fails (929, 912). `residual` is the pool's pending profit. */
export function settleLocked({A, L, E, F, I}, cls, residual = 0n) {
  if (L === 0n || I !== 0n || F !== E || residual !== 0n || cls.settled.has(cls.epoch)) return null;
  const pay = L * E / (A + L);
  const settled = new Map(cls.settled); settled.set(cls.epoch, {shares: L, quote: pay});
  return {pay, next: {A, L: 0n, E: E - pay, F: F - pay, I}, cls: {epoch: cls.epoch + 1n, escrow: cls.escrow + pay, settled}};
}
/** CollectLocked. Null where the instruction fails (930, 929, 904). */
export function collectLocked(cls, lot) {
  const end = cls.settled.get(lot.epoch);
  if (lot.collected || !end || lot.start + lot.shares > end.shares) return null;
  const due = end.quote * (lot.start + lot.shares) / end.shares - end.quote * lot.start / end.shares;
  if (due > cls.escrow) return null;
  return {due, cls: {...cls, escrow: cls.escrow - due}, lot: {...lot, collected: true}};
}

/** Reference model of Deposit (SPEC 10.3). Returns null where the instruction fails. */
export function poolDeposit({A, L, E, F, I}, amount) {
  const T = A + L;
  if (E === 0n || T === 0n || amount <= 0n) return null;
  const minted = amount * T / E;
  if (minted === 0n || minted > U64 || T + minted > U64) return null;
  const cost = (minted * E + T - 1n) / T;
  return {minted, cost, next: {A: A + minted, L, E: E + cost, F: F + cost, I}};
}

/** The release boundary of this generation, fixed here and not read from the profile it judges. */
export const RELEASE = {
  cluster: 'devnet',
  genesis: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
  forbiddenGenesis: ['5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'],
  forbiddenCollateral: ['EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', 'Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB'],
};
const BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
/** True when `text` is the base58 encoding of exactly 32 bytes (a public key or hash). */
export function isKey32(text) {
  if (typeof text !== 'string' || text.length === 0 || [...text].some(ch => !BASE58.includes(ch))) return false;
  let n = 0n;
  for (const ch of text) n = n * 58n + BigInt(BASE58.indexOf(ch));
  let bytes = 0;
  for (; n > 0n; n >>= 8n) bytes += 1;
  const leadingZeros = text.length - text.replace(/^1+/, '').length;
  return bytes + leadingZeros === 32;
}
/** Problems of a build input {cluster, genesisHash, quoteMint} against the release profile of terms.json. */
export function checkReleaseInput(terms, input) {
  const p = terms.releaseProfile;
  const out = [];
  if (!p) return ['terms.json has no release profile'];
  if (input.profile !== undefined && !['draft','release'].includes(input.profile)) out.push('unknown build profile');
  if (input.profile === 'release') {
    out.push(...releaseIdentityErrors(input, isKey32));
    for (const pin of ['percolatorLean','leanSvm'])
      if (!terms.upstream?.[pin] || input.upstream?.[pin] !== terms.upstream[pin]) out.push('build upstream mismatch for ' + pin);
  }
  if (input.cluster !== RELEASE.cluster || input.cluster !== p.cluster) out.push(`cluster ${input.cluster} is not the release profile's cluster ${RELEASE.cluster}`);
  if (input.genesisHash !== RELEASE.genesis || input.genesisHash !== p.genesis) out.push(`genesis hash ${input.genesisHash} is not the release profile's genesis`);
  if (RELEASE.forbiddenGenesis.includes(input.genesisHash)) out.push('the genesis hash of an excluded cluster is not permitted');
  if (!isKey32(input.quoteMint)) out.push('collateral mint is not a 32-byte public key');
  else if (RELEASE.forbiddenCollateral.includes(input.quoteMint) || (p.forbiddenCollateral ?? []).some(c => c.mint === input.quoteMint)) out.push('real collateral is not permitted');
  return out;
}
/**
 * Problems of a release manifest against the build input it claims to come from, and of the cluster the release tooling
 * actually reads (`observed`: the genesis hash returned by the target RPC and the quote mint stored in the finalized DEX account).
 */
export function checkReleaseManifest(terms, build, manifest, observed) {
  const out = [...checkReleaseInput(terms, build).map(e => `build input: ${e}`), ...checkReleaseInput(terms, {cluster:manifest.cluster, genesisHash:manifest.genesisHash, quoteMint:manifest.quoteMint}).map(e => `manifest: ${e}`)];
  if (build.profile !== 'release') out.push('explicit release build required');
  if (manifest.generation !== 'g0001' || manifest.profile !== 'release' || manifest.feedProfile !== 'release')
    out.push('explicit G1 release manifest required');
  out.push(...executableErrors(terms, build, manifest, observed));
  for (const key of ['cluster', 'genesisHash', 'quoteMint']) if (build[key] !== manifest[key]) out.push(`manifest ${key} differs from the build input`);
  if (!observed) out.push('no observation of the target cluster');
  else {
    if (observed.genesisHash !== build.genesisHash) out.push('the target cluster\'s genesis hash differs from the build input');
    if (observed.dexQuoteMint !== build.quoteMint) out.push('the quote mint stored in the DEX differs from the build input');
  }
  return out;
}

function checkReleaseProfile(terms, errors) {
  const p = terms.releaseProfile;
  if (!p) { errors.push('terms.releaseProfile missing'); return; }
  const identity = id => terms.identities.find(i => i.id === id)?.value ?? null;
  if (p.cluster !== RELEASE.cluster) errors.push('terms.releaseProfile: this generation is released for devnet only');
  if (p.genesis !== RELEASE.genesis || identity('GENESIS_HASH') !== p.genesis) errors.push('terms.releaseProfile: GENESIS_HASH must be the genesis hash of the release profile, the Devnet genesis hash');
  for (const mint of RELEASE.forbiddenCollateral) if (!(p.forbiddenCollateral ?? []).some(c => c.mint === mint)) errors.push(`terms.releaseProfile: forbiddenCollateral must contain ${mint}`);
  for (const hash of RELEASE.forbiddenGenesis) if (!(p.forbiddenGenesis ?? []).some(g => g.hash === hash)) errors.push(`terms.releaseProfile: forbiddenGenesis must contain ${hash}`);
  if (!(k => /^\d+$/.test(k ?? '') && BigInt(k) >= 1n && BigInt(k) <= 10000n)(terms.constants.find(c => c.id === 'LP_FEE_SHARE_BPS')?.value)) errors.push('terms: LP_FEE_SHARE_BPS must be between 1 and 10,000');
  if ((p.forbiddenGenesis ?? []).length === 0 || p.forbiddenGenesis.some(g => g.hash === p.genesis)) errors.push('terms.releaseProfile: forbiddenGenesis must name the excluded clusters and cannot contain the permitted genesis');
  const forbidden = new Set((p.forbiddenCollateral ?? []).map(c => c.mint));
  if (!forbidden.has(identity('FEED_QUOTE_MINT'))) errors.push('terms.releaseProfile: forbiddenCollateral must contain FEED_QUOTE_MINT (Mainnet USDC)');
  if (forbidden.has(identity('QUOTE_MINT'))) errors.push('terms.releaseProfile: QUOTE_MINT is a forbidden collateral mint');
  if (!Array.isArray(p.rules) || p.rules.length === 0) errors.push('terms.releaseProfile: rules missing');
}

export function checkSpec(dir) {
  const errors = [];
  const spec = Object.fromEntries(SPEC_FILES.map(name => [name, readJson(dir, name, errors)]));
  if (errors.length) return {errors, summary: null};
  for (const [name, value] of Object.entries(spec)) {
    if (value.schemaVersion !== 1) errors.push(`spec/${name}.json: schemaVersion must be 1`);
    if (!/^g\d{4}$/.test(value.generation ?? '')) errors.push(`spec/${name}.json: generation id missing`);
    if (value.generation !== spec.terms.generation) errors.push(`spec/${name}.json: generation differs from terms.json`);
  }
  const {tiers} = checkTerms(spec.terms, errors);
  checkReleaseProfile(spec.terms, errors);
  const identities = unique(spec.terms.identities.map(i => i.id), 'terms.identities', errors);
  checkAccounts(spec.accounts, spec.pdas, identities, errors);
  checkLockLifecycle(spec.instructions.instructions, spec.accounts.accounts, spec.pdas.pdas, errors);
  checkTransferAmounts(spec.instructions.instructions, spec.cpi.contracts, errors);
  const ids = checkInstructions(spec.instructions, spec.errors, spec.cpi, spec.pdas, spec.terms, identities, errors);
  checkGuarantees(spec.guarantees, spec.instructions, ids, errors);
  let specText = null;
  try { specText = readFileSync(join(dir, 'SPEC.md'), 'utf8'); } catch { errors.push('SPEC.md is missing'); }
  if (specText !== null) {
    try { for (const name of staleSections(specText, spec)) errors.push(`SPEC.md: generated section "${name}" is out of date (run node tools/spec/render-spec.mjs)`); } catch (e) { errors.push(`SPEC.md: ${e.message}`); }
    for (const g of spec.guarantees.guarantees) if (!specText.includes(`**${g.id}.`)) errors.push(`SPEC.md does not list ${g.id}`);
  }
  try {
    const cpiText = readFileSync(join(dir, 'CPI.md'), 'utf8');
    for (const name of staleSections(cpiText, spec, DOCUMENTS['CPI.md'])) errors.push(`CPI.md: generated section "${name}" is out of date (run node tools/spec/render-spec.mjs)`);
  } catch { errors.push('CPI.md is missing'); }
  const summary = {generation: spec.terms.generation, tiers: tiers.length, instructions: spec.instructions.instructions.length, contracts: spec.cpi.contracts.length, guarantees: spec.guarantees.guarantees.length};
  return {errors, summary};
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const root = fileURLToPath(new URL('../../', import.meta.url));
  const dir = join(root, process.argv[2] ?? DEFAULT_DIR);
  const {errors, summary} = checkSpec(dir);
  for (const e of errors) console.error(`FAIL    ${e}`);
  if (errors.length === 0) console.log(`spec ok: ${summary.generation}, ${summary.tiers} tiers, ${summary.instructions} instructions, ${summary.contracts} CPI contracts, ${summary.guarantees} guarantees`);
  else console.error(`spec: ${errors.length} problem${errors.length === 1 ? '' : 's'}`);
  process.exit(errors.length === 0 ? 0 : 1);
}
