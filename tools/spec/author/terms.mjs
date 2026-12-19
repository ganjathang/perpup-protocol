// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Authoring input for spec/terms.json.
import {readPins} from '../../../protocol/read-pin.mjs';
import {generationOne} from '../g1-pins.mjs';
const pins = readPins();
const g1 = generationOne(pins);
export const UP = {
  percolatorLean: g1.percolatorLean,
  percolatorLeanCommittedAt: g1.percolatorLeanCommittedAt,
  leanSvm: g1.leanSvm,
  previousGenerationPercolatorLean: pins.released.curveFirst1.percolatorLean,
};
export const up = ref => `${ref} @${UP.percolatorLean.slice(0, 8)}`;

const c = (id, value, type, unit, programs, derivation, extra = {}) => ({id, value: String(value), type, unit, programs, derivation, ...extra});
const PROV = {status: 'provisional', statusNote: 'Calibration value. Fixed here so that the specification is complete; to be confirmed by the Matcher test matrix before the build input is frozen (OPEN-QUESTIONS.md).'};

export const constants = [
  // formats
  c('BPS', 10000, 'u64', 'basis points denominator', ['launch', 'feed'], 'Fixed format.'),
  c('POS_SCALE', 1000000, 'u64', 'quantity and price fixed-point scale (E6)', ['launch'], `Upstream ${up('Percolator/Layout.lean:16')}.`),
  c('QUOTE_DECIMALS', 6, 'u8', 'decimals of the quote token', ['launch', 'feed'], 'Devnet collateral and Mainnet USDC both have 6 decimals; 1 USDC = 1,000,000 atoms.'),
  c('SHARE_DECIMALS', 6, 'u8', 'decimals of the LP share token', ['launch'], 'Unchanged from the previous generation.'),
  // curve
  c('CURVE_FEE_BPS', 95, 'u64', 'bps', ['launch'], 'Curve fee of 0.95 %. Buy: ceil(spend x 95 / 10,000) on top of the spend. Sell: 0 when the output is 0, else min(ceil(output x 95 / 10,000), output - 1), out of the output; a one-atom output therefore pays no fee.'),
  c('VIRTUAL_QUOTE_MULT', 19, 'u64', 'multiple of the target', ['launch'], 'virtualQuote = 19 x target. Keeps the price path of the previous generation (9,500 USDC virtual quote at a 500 USDC target) for every tier.'),
  c('VIRTUAL_SHARES_MULT', 4000, 'u64', 'share atoms per target atom', ['launch'], 'virtualShares = 4,000 x target (2,000,000 shares at a 500 USDC target in the previous generation).'),
  c('BUFFER_SEED_BPS', 80, 'u64', 'bps of the target', ['launch'], 'Bad-debt buffer seed = floor(target x 80 / 10,000), taken from the curve fee. 80 < CURVE_FEE_BPS, so a filled curve always holds it (G-006).'),
  c('REOPEN_DELAY_SECONDS', 600, 'u64', 'seconds of Clock.unix_timestamp', ['launch'], 'A frozen curve can be reopened 600 s after the freeze.'),
  // evidence
  c('MIN_PRICE', 10000, 'u64', 'quote E6 per lot', ['feed'], 'Price floor. At 10,000 one unit is 1 bp; the per-slot half step floor(p x 37 / 10,000) is at least 37 units and the agreement band floor(p x 100 / 10,000) at least 100 units (G-008).'),
  c('MAX_PRICE', 1000000000000, 'u64', 'quote E6 per lot', ['feed', 'launch'], `Upstream MAX_PRICE, ${up('Percolator/Layout.lean:27')}.`),
  c('GRADUATE_MIN_PRICE', 10000000, 'u64', 'quote E6 per lot', ['launch'], 'Lower edge of the migration window: 1,000 x MIN_PRICE, so the price can fall three decimal orders before it leaves the domain.'),
  c('GRADUATE_MAX_PRICE', 999999999, 'u64', 'quote E6 per lot', ['launch'], 'Upper edge of the migration window (inclusive): below 10^9, so the price can rise three decimal orders before MAX_PRICE.'),
  c('LOT_EXP_MIN', -9, 'i8', 'decimal exponent', ['feed'], 'Smallest lot: 10^-9 whole tokens.'),
  c('LOT_EXP_MAX', 18, 'i8', 'decimal exponent', ['feed'], 'Largest lot: 10^18 whole tokens.'),
  c('PRICE_AGREEMENT_BPS', 100, 'u64', 'bps of the lower price', ['feed'], 'Two venue prices must agree within 1 % of the lower one.'),
  c('MAX_CONF_BPS', 500, 'u64', 'bps of the price', ['feed', 'launch'], 'Bound on every observation and market feed confidence; equal to the Adapter and Matcher bounds below, so FEED never writes a feed they refuse as wide.'),
  c('EVIDENCE_MAX_AGE_SLOTS', 150, 'u64', 'cluster slots', ['feed', 'launch'], 'Maximum age of the cluster slot the publisher signed.'),
  c('MAX_OBSERVATION_AGE_SECONDS', 60, 'u64', 'seconds', ['feed'], 'Maximum age of the signed Mainnet observation time against Clock.unix_timestamp.'),
  c('MAX_CLOCK_SKEW_SECONDS', 30, 'u64', 'seconds', ['feed', 'launch'], `How far an observation time may lie ahead of the cluster clock; the upstream feed parser tolerates the same 30 s (${up('Percolator/OracleAdapter.lean:442-445')}).`),
  c('MAX_DEPTH', '100000000000000000', 'u64', 'quote atoms', ['feed'], 'Upper bound of a signed pool depth (10^17 atoms, 100 billion USDC), so the sum of two depths fits u64.'),
  c('PUBLISHER_COUNT', 1, 'u8', 'keys', ['feed'], 'Size of the compiled signer set. Generation 1 has one publisher key; the message and record formats reserve room for more.'),
  c('PUBLISHER_THRESHOLD', 1, 'u8', 'signatures', ['feed'], 'Signatures required per observation. 1 in Generation 1.'),
  // capacity
  c('DEPTH_RISK_NUM', 15, 'u64', 'numerator', ['launch'], 'riskBase = min(target, floor(depth x 15 / 100)): the inventory cap (riskBase / 15) is then at most 1 % of the signed depth.'),
  c('DEPTH_RISK_DEN', 100, 'u64', 'denominator', ['launch'], 'See DEPTH_RISK_NUM.'),
  c('INVENTORY_DEN', 15, 'u64', 'denominator', ['launch'], 'inventoryNotional = floor(riskBase / 15) (6.67 %, the ratio of the previous generation).'),
  c('OI_NUM', 4, 'u64', 'numerator', ['launch'], 'oiNotional = floor(riskBase x 4 / 45) (8.89 %).'),
  c('OI_DEN', 45, 'u64', 'denominator', ['launch'], 'See OI_NUM.'),
  c('FILL_DEN', 90, 'u64', 'denominator', ['launch'], 'fillNotional = floor(riskBase / 90) (1.11 %).'),
  c('UPSTREAM_MAX_OI', 10000000000000, 'u64', 'quantity atoms', ['launch'], `Upstream MAX_OI, ${up('Percolator/Layout.lean:28')}. Graduate fails when a quantity cap exceeds it; it never clamps.`),
  c('MAX_GRADUATION_OI_NOTIONAL', 100000000000000, 'u64', 'quote atoms', ['launch'], `10^14 atoms. Open-interest notional at graduation may not exceed it, which leaves a 1,000-fold price rise below upstream MAX_MKT_NOTIONAL = 10^17 (${up('Percolator/Layout.lean:29')}).`),
  // market (Core CreateMarket)
  c('MARKET_IM_BPS', 3334, 'u64', 'bps', ['launch'], 'Initial margin.'),
  c('MARKET_MM_BPS', 1667, 'u64', 'bps', ['launch'], 'Maintenance margin.'),
  c('MARKET_LIQ_FEE_BPS', 50, 'u64', 'bps', ['launch'], 'Liquidation fee.'),
  c('MARKET_TRADE_FEE_BPS', 10, 'u64', 'bps per opening side', ['launch'], 'Core trading fee. It accrues to the market reward and is split at settlement: LP_FEE_SHARE_BPS to the pool, the rest to the treasury (SPEC 9.1).', PROV),
  c('MARKET_MAX_MOVE_BPS', 75, 'u64', 'bps per oracle step', ['launch'], 'Maximum mark move per price update; halved by upstream when the previous update was one slot earlier.'),
  c('MARKET_MAX_STALENESS_SLOTS', 2667, 'u64', 'cluster slots', ['launch'], 'Wind-down may start when the current slot exceeds lastOracleSlot + 2,667. ceil(600,000 ms / 225 ms).'),
  c('MARKET_MIN_MM', 10000, 'u64', 'quote atoms', ['launch'], 'Minimum maintenance margin per open leg: 0.01 USDC, far above one atom so that rounding cannot drain a position.', PROV),
  c('MARKET_FUNDING_CFG', 0, 'u64', 'packed', ['launch'], 'Funding off.'),
  // adapter
  c('ADAPTER_MAX_FEED_AGE_SECONDS', 60, 'u64', 'seconds', ['launch'], 'Oracle Adapter feed age limit (PythV2 publish_time).'),
  c('ADAPTER_MAX_CONF_BPS', 500, 'u64', 'bps', ['launch'], 'Oracle Adapter confidence limit.'),
  c('ADAPTER_FUNDING_BPS_PER_STEP', 0, 'u64', 'bps', ['launch'], 'Funding off.'),
  // matcher
  c('MATCHER_BASE_SPREAD_BPS', 15, 'u64', 'bps', ['launch'], 'Half-spread on fills that add pool inventory. It stays in the pool in full. The Matcher adds the market trading fee on top of it in its quote (SPEC 9.1).', PROV),
  c('MATCHER_REDUCE_SPREAD_BPS', 3, 'u64', 'bps', ['launch'], 'Spread on inventory-reducing fills.'),
  c('MATCHER_MAX_SKEW_BPS', 18, 'u64', 'bps', ['launch'], 'Maximum inventory skew.'),
  c('MATCHER_IMPACT_BPS', 10, 'u64', 'bps at full inventory', ['launch'], 'Linear impact.'),
  c('MATCHER_CONF_MULT_BPS', 20000, 'u64', 'bps', ['launch'], 'Confidence multiplier (2.0 x).'),
  c('MATCHER_MAX_UTIL_BPS', 15000, 'u64', 'bps', ['launch'], 'Notional over equity limit.'),
  c('MATCHER_PAUSED', 0, 'u8', 'flag', ['launch'], 'Not paused.'),
  c('MATCHER_CROSS_BETA_BPS', 0, 'u16', 'bps', ['launch'], 'One market per pool: no cross-market skew.'),
  c('MATCHER_TOXIC_FLOW_MAX_BPS', 50, 'u16', 'bps', ['launch'], 'Cap of the toxic-flow surcharge and of the volatility surcharge (each).', PROV),
  c('MATCHER_BASIS_SURCHARGE_BPS', 0, 'u16', 'bps', ['launch'], 'Off.'),
  c('MATCHER_QUAD_IMPACT_BPS', 0, 'u16', 'bps', ['launch'], 'Off.'),
  c('MATCHER_VOL_MULT_BPS', 10000, 'u16', 'bps', ['launch'], 'Realised-volatility multiplier (1.0 x).', PROV),
  c('MATCHER_EWMA_DECAY_SLOTS', 150, 'u16', 'cluster slots', ['launch'], 'Decay horizon of the volatility and flow averages.', PROV),
  c('MATCHER_CORR_GROUP', 0, 'u8', 'group', ['launch'], 'Independent.'),
  c('MATCHER_MAX_FEED_AGE_SECONDS', 60, 'u64', 'seconds', ['launch'], 'Matcher feed age limit; Launch uses the same value when it prices the pool against an open position.'),
  c('MATCHER_MAX_CONF_BPS', 500, 'u64', 'bps', ['launch'], 'Matcher confidence limit.'),
  c('MATCHER_COOLDOWN_SLOTS', 2667, 'u64', 'cluster slots', ['launch'], 'Delay between a Matcher exit request and the refusal of inventory-increasing quotes. Only the portfolio owner can make that request; the curve never does (SPEC 13).', PROV),
  // pool
  // exit notice
  c('RESERVE_MULTIPLE', 5, 'u64', 'multiple of the pool portfolio\'s initial margin', ['launch'], 'The pool keeps equity of at least 5 x its initial margin against redemptions: reserve = E - Q with Q = min(F, E - 5 x I). The multiple is the one the upstream Vault used for its exit gate (' + up('Percolator/PercolatorVault.lean:1342-1345') + '); Core alone requires 1 x. Kept because it is the solvency margin of the LPs behind an open position and matches the Matcher\'s entry rule that new inventory needs initial margin of at most a tenth of equity.', PROV),
  c('LP_FEE_SHARE_BPS', 8000, 'u64', 'bps of the settled market reward', ['launch'], 'Part of the Core trading fee that goes into the pool at every fee settlement while the market is not Resolved; the rest is the treasury\'s. The remainder of the division is carried in the curve to the next settlement, so the split does not depend on how often fees are settled.', PROV),
  // flags
  c('FLAG_ACCEPT_ZERO', 1, 'u8', 'bit', ['launch'], 'Sell, Redeem: accept a payment of zero.'),
  c('FLAG_FORFEIT_RESIDUAL', 2, 'u8', 'bit', ['launch'], 'Redeem: give up the part of the pool\'s pending profit.'),
];

const USDC = 1000000n;
export const tierDefs = [
  {id: 0, name: 'test', targetUsdc: 500, clusters: ['devnet'], note: 'A test target. This generation has one release profile, Devnet (releaseProfile).'},
  {id: 1, name: '10k', targetUsdc: 10000, clusters: ['devnet']},
  {id: 2, name: '25k', targetUsdc: 25000, clusters: ['devnet']},
  {id: 3, name: '100k', targetUsdc: 100000, clusters: ['devnet']},
  {id: 4, name: '500k', targetUsdc: 500000, clusters: ['devnet']},
  {id: 5, name: '1M', targetUsdc: 1000000, clusters: ['devnet']},
];
const ceilDiv = (a, b) => (a + b - 1n) / b;
export const tiers = tierDefs.map(t => {
  const T = BigInt(t.targetUsdc) * USDC;
  return {...t, target: String(T), derived: {
    virtualQuote: String(19n * T),
    virtualShares: String(4000n * T),
    bufferSeed: String(T * 80n / 10000n),
    fullInventoryNotional: String(T / 15n),
    fullOiNotional: String(T * 4n / 45n),
    fullFillNotional: String(T / 90n),
    depthForFullCapacity: String(ceilDiv(T * 100n, 15n)),
    sharesAtTargetSingleBuy: String(T * (4000n * T) / (19n * T + T)),
  }};
});

const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const known = (id, kind, value, note) => ({id, kind, value, status: 'fixed', note});
const atBuild = (id, kind, note) => ({id, kind, value: null, status: 'set in the generation build input', note});
export const identities = [
  atBuild('LAUNCH_PROGRAM', 'program id', 'New immutable id per deployment. FEED does not use it.'),
  atBuild('FEED_PROGRAM', 'program id', 'Compiled into Launch.'),
  atBuild('CORE_PROGRAM', 'program id', 'Unmodified upstream Core, deployed under a new id for this generation.'),
  atBuild('MATCHER_PROGRAM', 'program id', 'Unmodified upstream OracleAmmMatcher.'),
  atBuild('ADAPTER_PROGRAM', 'program id', 'Unmodified upstream Oracle Adapter.'),
  atBuild('DEX', 'account', 'The Core DEX account of this generation, created and initialized in one release transaction (SPEC 2.1).'),
  atBuild('QUOTE_MINT', 'mint', 'Devnet collateral mint, classic SPL Token, 6 decimals, the DEX quote mint. Must not be a mint of releaseProfile.forbiddenCollateral.'),
  atBuild('TREASURY_OWNER', 'wallet', 'Token owner of every treasury token account.'),
  atBuild('PUBLISHER_0', 'ed25519 public key', 'Signer 0 of the compiled signer set.'),
  known('GENESIS_HASH', 'hash', DEVNET_GENESIS, 'Genesis hash of Solana Devnet, the only cluster of this generation\'s release profile; bound into every signed observation.'),
  known('FEED_QUOTE_MINT', 'mint', 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', 'Mainnet USDC: the quote of every observed pool. An observation whose base mint equals it is refused.'),
  known('TOKEN_PROGRAM', 'program id', 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', 'Classic SPL Token only.'),
  known('INCINERATOR', 'address', '1nc1nerator11111111111111111111111111111111', 'The Token program lets anyone burn from a token account whose token owner is this address or the System program; Sell and Redeem refuse such source accounts.'),
  known('SYSTEM_PROGRAM', 'program id', '11111111111111111111111111111111', ''),
  known('ED25519_PROGRAM', 'program id', 'Ed25519SigVerify111111111111111111111111111', ''),
  known('INSTRUCTIONS_SYSVAR', 'sysvar', 'Sysvar1nstructions1111111111111111111111111', ''),
];
export const venues = [
  {id: 1, name: 'Orca Whirlpools', dexProgram: 'whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc'},
  {id: 2, name: 'Raydium CLMM', dexProgram: 'CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK'},
  {id: 3, name: 'Meteora DLMM', dexProgram: 'LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo'},
];

export const termsJson = {
  schemaVersion: 1,
  generation: 'g0001',
  status: 'Devnet implementation draft with synthetic local builds',
  upstream: {
    percolatorLean: UP.percolatorLean,
    percolatorLeanCommittedAt: UP.percolatorLeanCommittedAt,
    leanSvm: UP.leanSvm,
    note: 'The commit this specification was written against (upstream main on 18 December 2026). Generation 1 pins the newest qualified upstream commit; every cited line has to be re-checked on the pin. Between the previous generation\'s pin and this commit the four program sources differ only in import lines (Layout.lean moved down by one line).',
  },
  units: {
    atom: 'smallest unit of a token. Quote and LP share tokens have 6 decimals.',
    price: 'quote atoms (E6) per lot of 10^lotExp whole base tokens',
    quantity: 'Core quantity atoms: 1,000,000 = one lot',
    slot: 'cluster slot (Clock.slot)',
    seconds: 'cluster time (Clock.unix_timestamp)',
  },
  constants,
  tiers,
  admission: {
    enforcedBy: 'publisher (off-chain); no program enforces admission',
    minimumVenues: 2,
    minimumQuoteUsdTogether: 15000,
    note: 'Unchanged. The programs limit trading capacity by the signed depth instead of refusing thin markets.',
  },
  identities,
  venues,
  releaseProfile: {
    id: 'devnet',
    cluster: 'devnet',
    genesis: DEVNET_GENESIS,
    forbiddenGenesis: [{cluster: 'mainnet-beta', hash: '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'}],
    forbiddenCollateral: [
      {name: 'Mainnet USDC', mint: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v'},
      {name: 'Mainnet USDT', mint: 'Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB'},
    ],
    rules: [
      'This generation is released for Solana Devnet with Devnet collateral only. One publisher key controls price, confidence, signed depth and publication; that trust base is not acceptable for real funds, and a generation for real funds needs its own accepted oracle trust policy.',
      'The build fails unless its input names cluster devnet, GENESIS_HASH equals releaseProfile.genesis and QUOTE_MINT is none of releaseProfile.forbiddenCollateral.',
      'The manifest verifier refuses a release manifest whose cluster, genesis hash or collateral mint differ from the build input, whose genesis hash is in forbiddenGenesis, or whose collateral mint is in forbiddenCollateral.',
      'A program cannot read the genesis hash at run time. The boundary is enforced by the build and the manifest verifier, and by the compiled GENESIS_HASH that every signed observation must carry; it is not a run-time check of the cluster.',
    ],
  },
};
