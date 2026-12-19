// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The one identity and constant source of the curve-first programs. Writes, from generation.json (rule values,
// release program IDs, treasury) and identities.json (draft fixtures, release DEX and quote mint):
//   <out>/PerpUpCurveFirst/LaunchTerms.lean          imported by Launch.lean
//   <out>/PerpUpCurveFirst/FeeSplitterConfig.lean    imported by FeeSplitter.lean (same treasury and Vault ID)
//   <out>/perpup_launch_terms.rs                     included by the LiteSVM tests
//   <out>/PerpUpCurveFirst/FeedConfig.lean           imported by Feed.lean (publisher, quote, genesis, venues, terms)
//   <out>/perpup_feed_terms.rs                       included by the FEED LiteSVM tests
//   <out>/identities.resolved.json                   every baked-in address, by role, for the build receipt
// Usage: node gen-terms.mjs --profile draft|release [--set terms.path=value ...] <out-dir>
// draft: labelled fixture addresses (no private key; never deployable). release: program IDs from
// generation.json programs.*.id, the treasury owner and the splitter's Vault program from
// terms.fees.tradeFeeSplit, DEX and quote mint from identities.json release; any placeholder or any cross-mismatch
// (splitter Vault program vs programs.vault.id, duplicate program IDs) is fatal. --set overrides one numeric term
// for a draft variant only.
import {createHash} from 'node:crypto';
import {mkdirSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {join} from 'node:path';
import {renderFeed} from '../feed/feed-constants.mjs';
import {configPaths} from './config-paths.mjs';

// Configuration files: config-paths.mjs (the copies build.sh froze, the fixture override, or the checkout's files).
const generation = JSON.parse(readFileSync(configPaths().generation, 'utf8'));
const identities = JSON.parse(readFileSync(configPaths().identities, 'utf8'));
const IDENTITIES = identities;

const BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function base58Encode(bytes) {
  let value = BigInt(`0x${Buffer.from(bytes).toString('hex') || '0'}`);
  let text = '';
  while (value > 0n) { text = BASE58[Number(value % 58n)] + text; value /= 58n; }
  for (const b of bytes) { if (b !== 0) break; text = `1${text}`; }
  return text;
}

export function base58Decode(text) {
  let value = 0n;
  for (const ch of text) {
    const digit = BASE58.indexOf(ch);
    if (digit < 0) throw new Error(`not base58: ${text}`);
    value = value * 58n + BigInt(digit);
  }
  const bytes = [];
  while (value > 0n) { bytes.unshift(Number(value & 0xffn)); value >>= 8n; }
  for (const ch of text) { if (ch !== '1') break; bytes.unshift(0); }
  if (bytes.length !== 32) throw new Error(`not a 32-byte address: ${text}`);
  return Buffer.from(bytes);
}

// Role -> generation.json programs key for the release profile.
export const PROGRAM_ROLES = {launch: 'launch', core: 'core', adapter: 'oracleAdapter', vault: 'vault', matcher: 'matcher',
  feed: 'feed', splitter: 'feeSplitter'};
export const IDENTITY_ROLES = [...Object.keys(PROGRAM_ROLES), 'dex', 'quoteMint', 'treasuryOwner'];

// Addresses that are placeholders by value, whatever annotation accompanies them: the vanity Devnet keys used for
// the splitter's draft manifest, any base58 text that spells "placeholder", and the zero key.
export const KNOWN_PLACEHOLDER_KEYS = ['DevnetTreasuryP1aceho1der1111111111111111111', 'DevnetVau1tProgramP1aceho1der111111111111111'];
const spellsPlaceholder = v => typeof v === 'string' && /p[l1][a4]ce?h[o0][l1]der/i.test(v);

/** The draft fixture address of every role (sha256 of the label); never valid in a release. */
export function draftIdentities(ids = identities) {
  return Object.fromEntries(IDENTITY_ROLES.map(role => [role, createHash('sha256').update(ids.testLabelPrefix + role).digest()]));
}

// Well-known Solana programs and sysvars, and the Pyth receiver the upstream fixtures use: never a PerpUp identity.
export const WELL_KNOWN_KEYS = ['11111111111111111111111111111111', 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA',
  'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL',
  'ComputeBudget111111111111111111111111111111', 'AddressLookupTab1e1111111111111111111111111',
  'SysvarRent111111111111111111111111111111111', 'SysvarC1ock11111111111111111111111111111111',
  'Sysvar1nstructions1111111111111111111111111', 'BPFLoaderUpgradeab1e11111111111111111111111',
  'BPFLoader2111111111111111111111111111111111', 'Ed25519SigVerify111111111111111111111111111',
  'rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ'];

/** Why a decoded address can never be a release identity, or null. Covers every fixture the tests use: the draft
    set, any address whose 32 bytes are all equal (`[n; 32]` literals), placeholders and well-known keys. */
export function rejectedAddressReason(bytes, ids = identities) {
  if (bytes.every(b => b === bytes[0])) return bytes[0] === 0 ? 'the zero key' : 'a uniform test fixture address';
  const hex = Buffer.from(bytes).toString('hex');
  if (Object.values(draftIdentities(ids)).some(b => b.toString('hex') === hex)) return 'a draft fixture address';
  const text = base58Encode(bytes);
  if (KNOWN_PLACEHOLDER_KEYS.includes(text) || spellsPlaceholder(text)) return 'a placeholder';
  if (WELL_KNOWN_KEYS.includes(text)) return 'a well-known Solana program or sysvar';
  return null;
}

/** Every address of the curve-first generation, by role, from one source per profile. The Launch's own ID is
    resolved and checked too, although no program embeds it. */
export function resolveIdentities(profile, manifest = generation, ids = identities) {
  if (profile === 'draft') return draftIdentities(ids);
  if (profile !== 'release') throw new Error(`unknown identity profile ${profile}`);
  const decode = (value, where) => {
    if (typeof value !== 'string' || value.includes('PLACEHOLDER') || spellsPlaceholder(value) ||
        KNOWN_PLACEHOLDER_KEYS.includes(value)) throw new Error(`${where} is a placeholder`);
    const bytes = base58Decode(value);
    const reason = rejectedAddressReason(bytes, ids);
    if (reason) throw new Error(`${where} is ${reason}`);
    return bytes;
  };
  const out = {};
  for (const [role, key] of Object.entries(PROGRAM_ROLES)) out[role] = decode(manifest?.programs?.[key]?.id, `programs.${key}.id`);
  const split = manifest?.terms?.fees?.tradeFeeSplit ?? {};
  for (const field of ['treasuryOwnerStatus', 'vaultProgramStatus']) {
    if (typeof split[field] === 'string' && split[field].includes('PLACEHOLDER')) {
      throw new Error(`terms.fees.tradeFeeSplit.${field} marks a placeholder`);
    }
  }
  out.treasuryOwner = decode(split.treasuryOwner, 'terms.fees.tradeFeeSplit.treasuryOwner');
  const splitterVault = decode(split.vaultProgram, 'terms.fees.tradeFeeSplit.vaultProgram');
  if (!splitterVault.equals(out.vault)) throw new Error('terms.fees.tradeFeeSplit.vaultProgram differs from programs.vault.id');
  out.dex = decode(ids.release?.dex, 'identities.json release.dex');
  out.quoteMint = decode(ids.release?.quoteMint, 'identities.json release.quoteMint');
  const all = IDENTITY_ROLES.map(r => out[r].toString('hex'));
  if (new Set(all).size !== all.length) throw new Error('two identity roles share one address');
  return out;
}

// Claim redeems only through the Vault's instant WithdrawVault (op 3), which requires a matured request when a
// withdraw delay is set; the Launch never leaves a pending request, so the delay must be 0.
const zeroOnly = (v, path) => {
  if (u64(v) !== 0n) throw new Error(`${path} must be 0: the Launch never leaves a Vault withdrawal pending`);
  return 0n;
};

const bounded = (v, max, path) => {
  const n = u64(v);
  if (n > BigInt(max)) throw new Error(`terms.launch.${path} must be at most ${max}`);
  return n;
};

const u64 = v => {
  const n = BigInt(v);
  if (n < 0n || n >= 1n << 64n) throw new Error(`not a u64: ${v}`);
  return n;
};

function applyOverrides(terms, overrides) {
  const copy = JSON.parse(JSON.stringify(terms));
  for (const [path, value] of overrides) {
    const keys = path.split('.');
    if (keys[0] !== 'terms') throw new Error(`--set must name a terms path: ${path}`);
    let node = copy;
    for (const key of keys.slice(1, -1)) node = node?.[key];
    const last = keys[keys.length - 1];
    if (node === undefined || !(last in node)) throw new Error(`unknown term: ${path}`);
    node[last] = Number(value);
  }
  return copy;
}

export function constants(overrides = [], manifest = generation) {
  const t = applyOverrides(manifest.terms, overrides);
  const l = t.launch;
  const scale = 10n ** u64(l.quoteDecimals);
  return {
    QUOTE_DECIMALS: u64(l.quoteDecimals),
    SHARE_DECIMALS: u64(l.shareDecimals),
    TARGET_NET: u64(t.fundingTargetUsdc) * scale,
    CURVE_FEE_BPS: u64(t.fees.curveFeeBps),
    REOPEN_DELAY_SECONDS: u64(l.reopenDelaySeconds),
    VIRTUAL_QUOTE: u64(l.virtualQuote),
    VIRTUAL_SHARES: u64(l.virtualShares),
    EVIDENCE_MAX_AGE_SLOTS: u64(l.evidence.maxAgeSlots),
    PRICE_AGREEMENT_BPS: u64(l.evidence.priceAgreementBps),
    EVIDENCE_MAX_OBSERVATION_AGE_SECONDS: u64(l.evidence.maxObservationAgeSeconds),
    // The upstream adapter and matcher accept a PythV2 publish_time at most 30 s ahead (OracleAdapter.lean:444).
    EVIDENCE_MAX_CLOCK_SKEW_SECONDS: bounded(l.evidence.maxClockSkewSeconds, 30, 'evidence.maxClockSkewSeconds'),
    MARKET_IM_BPS: u64(l.market.imBps),
    MARKET_MM_BPS: u64(l.market.mmBps),
    MARKET_LIQ_FEE_BPS: u64(l.market.liquidationFeeBps),
    MARKET_TRADE_FEE_BPS: u64(t.fees.perpTradeFeeBps),
    MARKET_MAX_MOVE_BPS: u64(t.maxMoveBps),
    MARKET_EXIT_WINDOW_SLOTS: u64(l.market.exitWindowSlots),
    MARKET_MAX_STALENESS_SLOTS: u64(t.maxStalenessSlots),
    MARKET_MIN_MM: u64(l.market.minMaintenanceMargin),
    MARKET_FUNDING_CFG: u64(l.market.fundingCfg),
    MARKET_MAX_OI_NOTIONAL: u64(l.market.maxOiNotionalQuote),
    ADAPTER_MAX_FEED_AGE_SECONDS: u64(l.adapter.maxFeedAgeSeconds),
    ADAPTER_MAX_CONF_BPS: u64(l.adapter.maxConfBps),
    ADAPTER_FUNDING_BPS_PER_STEP: u64(l.adapter.fundingBpsPerStep),
    MATCHER_BASE_SPREAD_BPS: u64(l.matcher.baseSpreadBps),
    MATCHER_REDUCE_SPREAD_BPS: u64(l.matcher.reduceSpreadBps),
    MATCHER_MAX_SKEW_BPS: u64(l.matcher.maxSkewBps),
    MATCHER_IMPACT_BPS: u64(l.matcher.impactBps),
    MATCHER_CONF_MULT_BPS: u64(l.matcher.confMultBps),
    MATCHER_MAX_UTIL_BPS: u64(l.matcher.maxUtilBps),
    MATCHER_MAX_FEED_AGE_SECONDS: u64(l.matcher.maxFeedAgeSeconds),
    MATCHER_MAX_CONF_BPS: u64(l.matcher.maxConfBps),
    MATCHER_MAX_INVENTORY_NOTIONAL: u64(l.matcher.maxInventoryNotionalQuote),
    MATCHER_MAX_FILL_NOTIONAL: u64(l.matcher.maxFillNotionalQuote),
    MATCHER_PAUSED: bounded(l.matcher.paused, 1, 'matcher.paused'),
    MATCHER_CORR_GROUP: bounded(l.matcher.corrGroup, 255, 'matcher.corrGroup'),
    MATCHER_CROSS_BETA_BPS: bounded(l.matcher.crossBetaBps, 65535, 'matcher.crossBetaBps'),
    MATCHER_TOXIC_FLOW_MAX_BPS: bounded(l.matcher.toxicFlowMaxBps, 65535, 'matcher.toxicFlowMaxBps'),
    MATCHER_BASIS_SURCHARGE_BPS: bounded(l.matcher.basisSurchargeBps, 65535, 'matcher.basisSurchargeBps'),
    MATCHER_QUAD_IMPACT_BPS: bounded(l.matcher.quadImpactBps, 65535, 'matcher.quadImpactBps'),
    MATCHER_VOL_MULT_BPS: bounded(l.matcher.volMultBps, 65535, 'matcher.volMultBps'),
    MATCHER_EWMA_DECAY_SLOTS: bounded(l.matcher.ewmaDecaySlots, 65535, 'matcher.ewmaDecaySlots'),
    VAULT_LOCKUP_SLOTS: u64(l.vault.lockupSlots),
    VAULT_WITHDRAW_DELAY_SLOTS: zeroOnly(l.vault.withdrawDelaySlots, 'terms.launch.vault.withdrawDelaySlots'),
    VAULT_DEPOSIT_CAP: u64(l.vault.depositCap),
    VAULT_MIN_DEPOSIT: u64(l.vault.minDepositQuote),
  };
}

const ROLES = ['core', 'adapter', 'vault', 'matcher', 'feed', 'splitter', 'dex', 'quoteMint', 'treasuryOwner'];
const snake = role => role.replace(/[A-Z]/g, c => `_${c}`).toUpperCase();
const hex = n => `0x${n.toString(16).padStart(16, '0')}`;

function tagU32(text) {
  if (Buffer.byteLength(text) !== 4) throw new Error(`seed tag must be 4 bytes: ${text}`);
  return Buffer.from(text).readUInt32LE(0);
}

export function render(profile, overrides = [], {manifest = generation, ids: identities = IDENTITIES} = {}) {
  if (profile !== 'draft' && overrides.length) throw new Error('--set is only for draft variants');
  const c = constants(overrides, manifest);
  const idset = resolveIdentities(profile, manifest, identities);
  const lean = [
    `-- Generated by sources/launch/gen-terms.mjs (profile ${profile}) from generation.json and identities.json. Do not edit.`,
    'namespace PerpUpCurveFirst.LaunchTerms',
    ...Object.entries(c).map(([k, v]) => `abbrev ${k} : UInt64 := ${v}`),
    `abbrev SPLITTER_SEED_TAG : UInt32 := 0x${tagU32(identities.splitterSeedTag).toString(16)}`,
    `abbrev QUOTE_DECIMALS_U8 : UInt8 := ${c.QUOTE_DECIMALS}`,
    `abbrev SHARE_DECIMALS_U8 : UInt8 := ${c.SHARE_DECIMALS}`,
    `abbrev MATCHER_PAUSED_U8 : UInt8 := ${c.MATCHER_PAUSED}`,
    `abbrev MATCHER_CORR_GROUP_U8 : UInt8 := ${c.MATCHER_CORR_GROUP}`,
    `abbrev MATCHER_CROSS_BETA_BPS_U16 : UInt16 := ${c.MATCHER_CROSS_BETA_BPS}`,
    `abbrev MATCHER_TOXIC_FLOW_MAX_BPS_U16 : UInt16 := ${c.MATCHER_TOXIC_FLOW_MAX_BPS}`,
    `abbrev MATCHER_BASIS_SURCHARGE_BPS_U16 : UInt16 := ${c.MATCHER_BASIS_SURCHARGE_BPS}`,
    `abbrev MATCHER_QUAD_IMPACT_BPS_U16 : UInt16 := ${c.MATCHER_QUAD_IMPACT_BPS}`,
    `abbrev MATCHER_VOL_MULT_BPS_U16 : UInt16 := ${c.MATCHER_VOL_MULT_BPS}`,
    `abbrev MATCHER_EWMA_DECAY_SLOTS_U16 : UInt16 := ${c.MATCHER_EWMA_DECAY_SLOTS}`,
  ];
  const rust = [
    `// Generated by sources/launch/gen-terms.mjs (profile ${profile}). Do not edit.`,
    ...Object.entries(c).map(([k, v]) => `#[allow(dead_code)] const ${k}: u64 = ${v};`),
    `#[allow(dead_code)] const SPLITTER_SEED_TAG: &[u8] = b"${identities.splitterSeedTag}";`,
  ];
  for (const role of ROLES) {
    const bytes = idset[role];
    const name = snake(role);
    for (let i = 0; i < 4; i++) lean.push(`abbrev ${name}_W${i} : UInt64 := ${hex(bytes.readBigUInt64LE(8 * i))}`);
    rust.push(`#[allow(dead_code)] const ${name}_ID: [u8; 32] = [${[...bytes].join(', ')}];`);
    if (role === ROLES[0]) rust.push(`#[allow(dead_code)] const LAUNCH_ID: [u8; 32] = [${[...idset.launch].join(', ')}];`);
  }
  lean.push('end PerpUpCurveFirst.LaunchTerms', '');
  const words = role => {
    const bytes = idset[role];
    return [0, 1, 2, 3].map(i => hex(bytes.readBigUInt64LE(8 * i)));
  };
  const splitterConfig = [
    `-- Generated by sources/launch/gen-terms.mjs (profile ${profile}): the fee splitter's compile-time constants`,
    '-- from the same identities as the Launch (treasury owner, Vault program). build.sh compiles the splitter with it',
    '-- for both the draft and the release build, so the two programs cannot disagree.',
    'namespace PerpUpCurveFirst.FeeSplitter',
    ...words('treasuryOwner').map((w, i) => `def TREASURY_OWNER_W${i} : UInt64 := ${w}`),
    ...words('vault').map((w, i) => `def VAULT_PROGRAM_W${i} : UInt64 := ${w}`),
    'end PerpUpCurveFirst.FeeSplitter', ''];
  rust.push('');
  // FEED: same profile; draft binds the labelled fixture publisher, release the generation.json publisher (refused
  // when it is a placeholder or the fixture key). Its program ID is the `feed` role above.
  const feed = renderFeed(manifest, profile);
  const resolved = {profile, ...Object.fromEntries(Object.entries(idset).map(([r, b]) => [r, base58Encode(b)])),
    feedPublisher: feed.publisher};
  return {lean: lean.join('\n'), rust: rust.join('\n'), splitterConfig: splitterConfig.join('\n'), resolved,
    feedLean: feed.lean, feedRust: feed.rust};
}

/** SHA-256 binding a build to everything compiled into its programs: the generated Lean constants of the Launch,
    the fee splitter and FEED, and every resolved identity. The build receipt records it as configSha256; deployment
    recomputes it from the current generation.json and identities.json and refuses a difference. */
export function configDigest({lean, splitterConfig, feedLean, resolved}) {
  return createHash('sha256').update(JSON.stringify({launchTerms: lean, splitterConfig, feedConfig: feedLean, identities: resolved})).digest('hex');
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const args = process.argv.slice(2);
  const overrides = [];
  for (let i = args.indexOf('--set'); i !== -1; i = args.indexOf('--set')) {
    const [path, value] = args[i + 1].split('=');
    overrides.push([path, value]);
    args.splice(i, 2);
  }
  const at = args.indexOf('--profile');
  const profile = at === -1 ? undefined : args[at + 1];
  const out = args.filter((_, i) => i !== at && i !== at + 1)[0];
  if ((profile !== 'draft' && profile !== 'release') || !out) {
    console.error('Usage: node gen-terms.mjs --profile draft|release [--set terms.path=value ...] <out-dir>');
    process.exit(2);
  }
  const rendered = render(profile, overrides);
  const {lean, rust, splitterConfig, resolved, feedLean, feedRust} = rendered;
  mkdirSync(join(out, 'PerpUpCurveFirst'), {recursive: true});
  writeFileSync(join(out, 'PerpUpCurveFirst/LaunchTerms.lean'), lean);
  writeFileSync(join(out, 'perpup_launch_terms.rs'), rust);
  writeFileSync(join(out, 'PerpUpCurveFirst/FeeSplitterConfig.lean'), splitterConfig);
  writeFileSync(join(out, 'PerpUpCurveFirst/FeedConfig.lean'), feedLean);
  writeFileSync(join(out, 'perpup_feed_terms.rs'), feedRust);
  writeFileSync(join(out, 'identities.resolved.json'), `${JSON.stringify(resolved, null, 2)}\n`);
  writeFileSync(join(out, 'config.sha256'), `${configDigest(rendered)}\n`);
}
