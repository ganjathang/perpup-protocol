<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1 (`g0001`): normative specification

| | |
| --- | --- |
| Status | Devnet implementation draft. Launch and FEED have local builds with synthetic identities. No released Generation 1 addresses. |
| Predecessor | `curve-first-1` (internal Devnet pre-release) |
| Machine-readable source | [`spec/`](spec/README.md): terms, layouts, instructions, errors, PDAs, CPI contracts, guarantees |
| Findings covered | [TRACE.md](TRACE.md) |
| Open decisions and unconfirmed facts | [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) |
| Upstream read | Percolator Lean `7bc56732ce90baa74456ec210df8f95dc397211b` (18 December 2026), which pins lean-svm `82342d340737e13de9ced95acc818248f1bba08d` |

## 1. Scope and conventions

This document and the files in `spec/` define two programs, **Launch** and **FEED**, exactly enough to build them: every account, every instruction with its accounts, data, checks in order, errors and effects, and every call into another program. Programs are immutable once deployed. A program that differs from this text in an observable way (a committed byte, an error code, the order of two checks that can both fail) does not implement Generation 1.

**Precedence.** For byte layouts, opcodes, account lists, error numbers and constants the JSON files are the source; the sections of this document between `BEGIN GENERATED` and `END GENERATED` markers are rendered from them by `tools/spec/render-spec.mjs` and checked by `tools/spec/check-spec.mjs`. For behaviour that the JSON states only in words, this document decides. A contradiction between the two is a defect of the specification.

**Levels of claims.** A sentence in this document is one of:

- a **rule**: what the programs must do. Rules are not evidence that a built program does it.
- a **guarantee** (section 19, `G-001` and following): a numbered statement in plain mathematics that the rules are meant to establish, with the evidence intended for it and the level of that evidence (model, source definition, source semantics, test, conformance fixture). All guarantees have the status "intended". Upstream Percolator calls the same idea "user promises".
- an **upstream fact**: behaviour of the unmodified Percolator programs, cited by file and line at the commit above (section 14). It was read in source, not executed here.
- a **limit**: something Generation 1 does not do or does not bound. Limits are stated where they apply and collected in [TRACE.md](TRACE.md).

**Words.** "Must", "is", "fails with" state rules. Division rounds down unless "ceil" is written. `x` is multiplication. "Slot" is `Clock.slot` and "now" is `Clock.unix_timestamp` of the cluster the programs run on, read with the clock syscall in the instruction. "The quote" is the collateral token of the cluster (`QUOTE_MINT`); "Mainnet USDC" appears only as the quote of observed pools.

## 2. Programs and trust base

| Program | Origin | Role |
| --- | --- | --- |
| Launch | PerpUp, this specification | Curve per Mainnet token mint and epoch; single-instruction migration into a market; the LP pool of each market (it owns the Core portfolio that takes the other side of trades, prices shares, takes deposits, redeems pro rata); fee settlement; position assertion; recovery of funds without an owner |
| FEED | PerpUp, this specification | Records of publisher-signed pool observations; one market feed per mint and lot scale, aggregated from one signed round |
| Core | Percolator Lean, unmodified | Perpetual-futures engine |
| Matcher | Percolator Lean, unmodified (`OracleAmmMatcher`) | Quotes against the pool portfolio |
| Vault | Percolator Lean | **Not used.** Core knows no vault: any signer can own a portfolio (`Percolator/Core/SimpleOps.lean:260-269`). Launch owns the pool portfolio itself and carries the pricing and freshness rules of the upstream Vault that it needs (sections 10.1 and 10.2, ported under Apache-2.0 with the upstream lines cited) |
| Oracle Adapter | Percolator Lean, unmodified | Moves a market feed into a Core market's mark |

**The pool and its income.** The LP pool of a market is one Core portfolio whose stored owner is the curve's address; only Launch can sign for it. LP income has two parts. The Matcher's spread is moved by Core into the pool portfolio's capital inside each trade and stays there in full. Core's trading fee accrues to the market's reward; the reward recipient is a Launch PDA, and at every fee settlement (the first step of every deposit and redemption, and the instruction `SettleFees`) 80 % of it is deposited into the pool and 20 % is left for the treasury (section 9). There is no fee splitter program, no vault program and no receipt: curve shares are the only LP token; what a redemption cannot pay at once stays in the pool as lock lots of the holder, settled together with all other lots of the lock epoch, in exact proportion, once the pool is flat (section 10).

None of the five programs has an administrator, an upgrade authority or a configuration instruction, and PerpUp holds no key that can pause anything. Every address a program trusts is compiled in (`spec/terms.json`, `identities`). No holder can stop a market either: Generation 1 has no exit notice and FEED reads no Launch state. The upstream programs do have permissionless state transitions that stop new exposure: wind-down of a market (section 13). The Matcher's exit state can be requested only by the owner of the pool portfolio, the curve, and no Launch instruction does that.

Outside the programs: which mints the publisher observes (admission), how it measures price, confidence and depth, the listing in any front end, and every transaction a keeper sends (Adapter cranks, `Aggregate`, `SettleFees`, `Sweep`).

### 2.1 Release profile and DEX bootstrap

**One release profile: Devnet.** Generation 1 is released for Solana Devnet with Devnet collateral only (`spec/terms.json`, `releaseProfile`). One publisher key controls price, confidence, signed depth and whether a market keeps a price at all; that trust base is not acceptable for real funds. `GENESIS_HASH` is fixed to the Devnet genesis hash and every tier is compiled for Devnet only. The build fails unless its input names cluster `devnet`, that genesis hash and a collateral mint that is none of the profile's forbidden mints (Mainnet USDC and USDT); the manifest verifier refuses a manifest that differs from the build input or names a forbidden genesis hash or collateral (`checkReleaseInput` and `checkReleaseManifest` in `tools/spec/check-spec.mjs` are the reference: the permitted cluster, genesis hash and the excluded mints are fixed in that code and not read from the profile they judge; the collateral must be a 32-byte key; build input and manifest must be equal in cluster, genesis hash and collateral; and the release tooling must supply the genesis hash it read from the target RPC and the quote mint it read from the finalized DEX account, both equal to the build input). Which Devnet mint is the collateral is the owner's choice, recorded in the build input. A program cannot read the genesis hash at run time: the boundary is enforced by the build, the manifest verifier and the compiled `GENESIS_HASH` every signed observation must carry, not by a run-time check. A generation for real funds is a new specification with its own oracle trust policy.

**DEX bootstrap.** All markets of the generation share one Core DEX account, whose address is compiled into Launch. Core's `InitDex` accepts any signer as "admin" and binds the collateral mint and the DEX token account at the first successful call on a fresh Core-owned account (`Percolator/Core/SimpleOps.lean:23-64`). The release therefore does both of the following.

1. The DEX account is created (136 bytes, owner Core; with System `CreateAccount`, or with transfer, allocate and assign when the address already holds lamports) and initialized (`InitDex` with `QUOTE_MINT`, 6 decimals) in one transaction signed by the DEX key, so no committed state has an uninitialized Core-owned DEX. A release whose DEX address already holds data bound to another mint is abandoned; a new address is compiled in.
2. Before the programs are released for use, the manifest attests, from a finalized read: owner Core, 136 bytes, magic `PDEX`, `quoteMint = QUOTE_MINT`, `decimals = 6`, `vaultPda` and its bump, and the DEX token account at `vaultPda` (classic SPL Token, mint `QUOTE_MINT`, token owner itself).

Launch does not rely on that attestation for the bindings it reads; that `vaultPda` is the canonical address for the stored bump is established by the attestation alone (Core created the account with those seeds): `Open`, `Relaunch` and `Graduate` each verify the DEX account and its token account (the check row that begins "dex = DEX" in section 16) and fail with 901 otherwise, so no curve takes funds and no market is created on a DEX that is uninitialized or bound to another mint or token account (G-027).

**Toolchain.** Generation 1 is built with Lean and lean-svm at the pin. This specification does not depend on them: it names no compiler construct, and a program built with another toolchain implements Generation 1 if it passes the conformance suite derived from `spec/` unchanged.

## 3. Integers and arithmetic

- All stored integers are unsigned 64-bit little-endian unless a layout says otherwise. Amounts are in atoms.
- `floor(a x b / d)` and `ceil(a x b / d)` denote the mathematical floor and ceiling of the exact value, for 64-bit operands. If `d = 0` or the result does not fit 64 bits, the instruction fails with the built-in error `ArithmeticOverflow` and changes nothing. No result is ever truncated or wrapped. Where a rule says "exact arithmetic" (sections 9.2, 10.4, 10.5), intermediate values are wider than 64 bits and only the stated results must fit their types. How the result is computed is not prescribed (lean-svm's `mulDiv64` and `mulDiv64Ceil`, `LeanSVM/Math.lean:93-115` at the pinned revision, use a 64-bit path for small operands and a 128-bit product otherwise, and have exactly this behaviour).
- Every addition and subtraction whose operands are not bounded by a preceding check is checked; a result outside the type's range fails the instruction with `ArithmeticOverflow`. This holds for formulas in effects as for formulas in checks.
- **Evaluation order.** Conditions in one rule are evaluated in the order written. A conjunction ("and", ";") stops at the first false condition, and the check fails with its error. A disjunction ("or", "either ... or") stops at the first true condition; a false operand of a disjunction does not fail the check. In "when c: x, otherwise y" only the selected branch is evaluated. A checked operation fails with `ArithmeticOverflow` at the moment its expression is evaluated, so a guard written before it keeps it from being evaluated.
- `ArithmeticOverflow` belongs to the check whose rule contains the formula; it takes the place of that check's own error and is not listed per check. Section 6.2 and guarantee G-011 state the operand domains in which it cannot occur.
- **Clock.** `slot` is unsigned. `now` and every stored or signed time are signed 64-bit values; comparisons and differences of times are signed and checked. Where a rule requires a time to be `>= 0` it says so. **Freshness** of a time `t` with age limit `A` and skew limit `K` is one predicate, evaluated in this order: `now >= 0`; `t >= 0`; when `t > now`, `t - now <= K`, otherwise `now - t <= A`. Freshness of a slot `q` with limit `L`: `q <= slot`, then `slot - q <= L`. Every freshness rule of section 16 is written in exactly this order. A duration is always tested as a guarded difference (`now >= t`, then `now - t >= 600`), never as a sum. The clock is read with the clock syscall once, immediately before the first check or effect of an instruction that names `slot` or `now` is evaluated, whichever of its conditions comes first; a non-zero return value of the clock or rent syscall ends the instruction with that value as its error.
- No value is ever clamped silently. Where a result is limited by `min`, the text says so.
- `check-spec.mjs` recomputes the tier terms and evaluates the stated bounds at the extremes of their operand domains with arbitrary-precision integers. That is a test of those points, not a universal result (G-011).

## 4. Accounts

### 4.1 Layouts

<!-- BEGIN GENERATED: accounts -->
#### `curve` (launch, 408 bytes, PDA `curve`)

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 8 | u64 | `magic` | 0x3345565255435550, the ASCII bytes "PUCURVE3". |
| 8 | 1 | u8 | `phase` | 0 Open, 1 Frozen, 2 Graduated. |
| 9 | 1 | u8 | `bump` | Bump of the curve PDA. |
| 10 | 1 | u8 | `reopened` | 1 after Reopen; reset to 0 by ResetEmptyCurve. |
| 11 | 1 | u8 | `tier` | Tier id chosen at Open, Relaunch or ResetEmptyCurve. |
| 12 | 2 | u16 | `epoch` | Curve epoch of this mint, 0 for the first curve. |
| 14 | 1 | i8 | `lotExp` | Lot exponent of the market feed, written at Graduate; 0 before. |
| 15 | 1 | u8 | `rewardBump` | Bump of the reward authority PDA, written at Graduate; 0 before. |
| 16 | 32 | pubkey | `mint` | The Mainnet token mint the curve is about. |
| 48 | 32 | pubkey | `shareMint` | LP share mint (PDA shareMint). |
| 80 | 32 | pubkey | `escrow` | Quote escrow holding the reserve (PDA escrow). |
| 112 | 32 | pubkey | `feeEscrow` | Quote escrow holding curve fees and, after graduation, the treasury's part of settled trading fees (PDA feeEscrow). |
| 144 | 8 | u64 | `target` | Target of the tier in quote atoms. |
| 152 | 8 | u64 | `virtualQuote` | Virtual quote reserve. Before graduation it is 19 x target + reserve. Graduate leaves it unchanged (20 x target); it has no meaning afterwards. |
| 160 | 8 | u64 | `virtualShares` | Virtual share reserve. Graduate leaves it unchanged; it has no meaning afterwards. |
| 168 | 8 | u64 | `reserve` | Quote atoms the curve holds for its share holders; 0 after Graduate moved it. |
| 176 | 8 | i64 | `frozenAt` | Clock.unix_timestamp of the freeze; 0 when not frozen. |
| 184 | 8 | i64 | `graduatedAt` | Clock.unix_timestamp of Graduate; 0 before. |
| 192 | 32 | pubkey | `market` | Core market (PDA market), written at Graduate. |
| 224 | 32 | pubkey | `portfolio` | Core portfolio that holds the pool (PDA portfolio); its stored owner is this curve. Written at Graduate. |
| 256 | 32 | pubkey | `matcherCtx` | Matcher context (PDA matcherCtx), written at Graduate. |
| 288 | 32 | pubkey | `releaseEscrow` | Quote token account holding the quote of settled lock epochs that their lots have not collected (PDA releaseEscrow), written at Graduate. |
| 320 | 32 | pubkey | `marketFeed` | FEED market feed the market was created on, written at Graduate. |
| 352 | 8 | u64 | `marketId` | Core market id, written at Graduate. |
| 360 | 8 | u64 | `migrationPrice` | Market feed price at Graduate (the market's initial mark). |
| 368 | 8 | u64 | `migrationDepth` | Sum of the two signed pool depths at Graduate, quote atoms. |
| 376 | 8 | u64 | `bufferSeed` | Quote atoms deposited into the market's bad-debt buffer at Graduate. |
| 384 | 8 | u64 | `feeCarry` | Remainder of the fee split carried between settlements: below 10,000, in units of 1/10,000 quote atom (SPEC 9.2). |
| 392 | 8 | u64 | `lockedShares` | Pool shares of all lock lots of the current lock epoch together (L). They count in the pool's share total and cover its reserve. |
| 400 | 8 | u64 | `lockEpoch` | Number of the current lock epoch; SettleLocked raises it by one. The largest 64-bit value is never used for a lock. |

#### `lockLot` (launch, 104 bytes, PDA `lockLot`)

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 8 | u64 | `magic` | 0x313030544f4c5550, the ASCII bytes "PULOT001". |
| 8 | 1 | u8 | `bump` | Bump of the lot PDA. |
| 9 | 1 | u8 | `collected` | 0 until CollectLocked paid the lot; 1 afterwards. |
| 10 | 2 | bytes[2] | `reserved` | Zero. |
| 12 | 4 | u32 | `lot` | The number the holder chose. |
| 16 | 8 | u64 | `epoch` | Lock epoch of the lot. |
| 24 | 32 | pubkey | `curve` | The curve. |
| 56 | 32 | pubkey | `holder` | The signer of the Redeem that created the lot; only this key collects. |
| 88 | 8 | u64 | `start` | Locked shares of the epoch before this lot: the lot is the interval [start, start + shares) of the epoch. |
| 96 | 8 | u64 | `shares` | Pool shares locked by the redemption, one for one. |

#### `lockEpochEnd` (launch, 32 bytes, PDA `lockEpochEnd`)

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 8 | u64 | `magic` | 0x3130444e454c5550, the ASCII bytes "PULEND01". |
| 8 | 8 | u64 | `epoch` | The lock epoch that was settled. |
| 16 | 8 | u64 | `shares` | Locked shares of the epoch at settlement (U): the lots of the epoch are disjoint intervals that together are [0, U). |
| 24 | 8 | u64 | `quote` | Quote atoms withdrawn for the epoch at settlement (P). |

#### `mintState` (launch, 64 bytes, PDA `mintState`)

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 8 | u64 | `magic` | 0x3130544e494d5550, the ASCII bytes "PUMINT01". |
| 8 | 1 | u8 | `bump` | Bump of the mint state PDA. |
| 9 | 1 | bytes[1] | `reserved0` | Zero. |
| 10 | 2 | u16 | `currentEpoch` | Epoch of the newest curve of this mint. |
| 12 | 4 | bytes[4] | `reserved1` | Zero. |
| 16 | 32 | pubkey | `mint` | The Mainnet token mint. |
| 48 | 8 | bytes[8] | `reserved3` | Zero. |
| 56 | 8 | bytes[8] | `reserved2` | Zero. |

#### `record` (feed, 192 bytes, PDA `record`)

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 8 | u64 | `magic` | 0x3330444956455550, the ASCII bytes "PUEVID03". |
| 8 | 32 | pubkey | `mint` | Base mint. Fixed at creation. |
| 40 | 32 | pubkey | `pool` | Observed Mainnet pool. Fixed at creation (it is a seed of the address). |
| 72 | 32 | pubkey | `peerPool` | Pool of the other observation of the same round. |
| 104 | 2 | u16 | `venue` | Venue id. Fixed at creation. |
| 106 | 2 | u16 | `peerVenue` | Venue id of the other observation of the same round. |
| 108 | 1 | u8 | `baseDecimals` | Decimals of the base mint. Fixed at creation. |
| 109 | 1 | u8 | `quoteDecimals` | 6. |
| 110 | 1 | i8 | `lotExp` | Lot exponent of the stored observation. |
| 111 | 1 | u8 | `bump` | Bump of the record PDA. |
| 112 | 8 | u64 | `price` | Quote E6 per lot. |
| 120 | 8 | u64 | `conf` | Confidence, quote E6 per lot. |
| 128 | 8 | u64 | `depth` | Signed quote depth of the pool, quote atoms. |
| 136 | 8 | u64 | `obsSlot` | Mainnet slot of the observation. |
| 144 | 8 | i64 | `obsTime` | Mainnet unix time of the observation. |
| 152 | 8 | u64 | `signedSlot` | Cluster slot the publisher read when signing. |
| 160 | 1 | u8 | `signerMask` | Bit i set when signer i signed the stored observation. Always 1 in Generation 1. |
| 161 | 7 | bytes[7] | `reserved0` | Zero. |
| 168 | 24 | bytes[24] | `reserved1` | Zero. Reserved for further signers. |

#### `marketFeed` (feed, 240 bytes, PDA `marketFeed`)

Bytes 0 to 132 are the Pyth PriceUpdateV2 layout the upstream Oracle Adapter and Matcher parse (Percolator/OracleAdapter.lean:105-114 @7bc56732); they accept any account of at least 133 bytes (Percolator/OracleAdapter.lean:430 @7bc56732).

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 8 | u64 | `discriminator` | 0xCDF47E9D6323F122, the Pyth PriceUpdateV2 account discriminator. |
| 8 | 32 | pubkey | `writeAuthority` | The FEED program id. |
| 40 | 1 | u8 | `verificationLevel` | 1 (Full). |
| 41 | 32 | pubkey | `feedId` | The base mint. |
| 73 | 8 | i64 | `price` | Mean of the two venue prices, rounded down; quote E6 per lot. |
| 81 | 8 | u64 | `conf` | Larger venue confidence plus the upper half of the spread. |
| 89 | 4 | i32 | `exponent` | -6. |
| 93 | 8 | i64 | `publishTime` | Mainnet unix time of the aggregated round. |
| 101 | 8 | i64 | `prevPublishTime` | publishTime before this write. |
| 109 | 8 | i64 | `emaPrice` | Equal to price. |
| 117 | 8 | u64 | `emaConf` | Equal to conf. |
| 125 | 8 | u64 | `postedSlot` | Cluster slot of the write. |
| 133 | 3 | bytes[3] | `reserved0` | Zero. End of the PriceUpdateV2 part (133 bytes) and alignment. |
| 136 | 32 | pubkey | `recordA` | First aggregated record. |
| 168 | 32 | pubkey | `recordB` | Second aggregated record. |
| 200 | 8 | u64 | `obsSlot` | Mainnet slot of the aggregated round. |
| 208 | 8 | u64 | `signedSlot` | The smaller of the two signed cluster slots. |
| 216 | 8 | u64 | `depthA` | Signed depth of record A, quote atoms. |
| 224 | 8 | u64 | `depthB` | Signed depth of record B, quote atoms. |
| 232 | 1 | i8 | `lotExp` | Lot exponent; a seed of the address, fixed for the feed's life. |
| 233 | 1 | u8 | `bump` | Bump of the market feed PDA. |
| 234 | 2 | u16 | `venueA` | Venue id of record A. |
| 236 | 2 | u16 | `venueB` | Venue id of record B. |
| 238 | 2 | bytes[2] | `reserved1` | Zero. |

#### Token accounts and mints the programs create

| Account | Kind | Size | PDA | Initialization |
| --- | --- | --- | --- | --- |
| `shareMint` | SPL mint | 82 | `shareMint` | InitializeMint2: decimals 6, mint authority = curve, no freeze authority. |
| `releaseEscrow` | SPL token account | 165 | `releaseEscrow` | InitializeAccount3 at Graduate: mint QUOTE_MINT, token owner = curve. Never closed. |
| `escrow` | SPL token account | 165 | `escrow` | InitializeAccount3: mint QUOTE_MINT, token owner = curve. |
| `feeEscrow` | SPL token account | 165 | `feeEscrow` | InitializeAccount3: mint QUOTE_MINT, token owner = curve. |

#### Upstream accounts created by Graduate

| Account | Program | Size | PDA | Layout source |
| --- | --- | --- | --- | --- |
| `market` | core | 464 | `market` | Percolator/Layout.lean:132-176 @7bc56732 |
| `portfolio` | core | 976 | `portfolio` | Percolator/Layout.lean:179-205, 303-306 @7bc56732 |
| `adapterState` | adapter | 312 | `adapterState` | Percolator/OracleAdapter.lean:70-94 @7bc56732 |
| `matcherCtx` | matcher | 1,856 | `matcherCtx` | Percolator/OracleAmmMatcher.lean:80-117 @7bc56732 |

#### Fields of other programs' accounts that Launch and FEED read

`dex` (136 bytes; Percolator/Layout.lean:50, 112-127 @7bc56732; read by launch)

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 0 | u32 | `magic` | 0x58454450 ("PDEX"). |
| 6 | u8 | `decimals` | Decimals of the collateral mint. |
| 8 | pubkey | `quoteMint` | Collateral mint, written by InitDex. |
| 40 | pubkey | `vaultPda` | The DEX quote token account, written by InitDex. |

`market` (464 bytes; Percolator/Layout.lean:132-176 @7bc56732; read by launch)

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 0 | u32 | `magic` | 0x50544B4D ("MKTP") for a live market. |
| 4 | u8 | `status` | 0 Active, 1 WindDown, 2 Resolved. |
| 8 | u64 | `marketId` |  |
| 16 | pubkey | `dex` |  |
| 80 | u64 | `markPrice` |  |
| 88 | u64 | `lastOracleSlot` |  |
| 128 | u64 | `imBps` |  |
| 136 | u64 | `mmBps` |  |
| 208 | u64 | `oiLong` |  |
| 216 | u64 | `oiShort` |  |
| 224 | u64 | `rawBasisLong` |  |
| 232 | u64 | `rawBasisShort` |  |
| 256 | u64 | `kLong` |  |
| 264 | u64 | `kShort` |  |
| 296 | u64 | `minMm` |  |
| 304 | u64 | `rewardAccrued` |  |
| 312 | pubkey | `rewardRecipient` |  |
| 400 | u64 | `buffer` |  |

`portfolioHeader` (144 bytes; Percolator/Layout.lean:179-189 @7bc56732; read by launch)

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 0 | u32 | `magic` | 0x4F4C4650 ("PFLO"). |
| 16 | u64 | `totalLockedMm` |  |
| 24 | pubkey | `dex` |  |
| 56 | pubkey | `owner` | The signer Core requires for withdrawals and the matcher binding. The curve, for a pool portfolio. |
| 88 | u64 | `capital` | Free capital. |
| 104 | u64 | `totalIm` |  |
| 112 | pubkey | `matcherCtx` |  |

`portfolioLeg` (104 bytes; Percolator/Layout.lean:192-205 @7bc56732; read by launch). Leg slot i (0 to 7) starts at byte 144 + 104 x i of the portfolio account.

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 0 | u8 | `active` |  |
| 1 | u8 | `side` | 0 flat, 1 long, 2 short. |
| 2 | u8 | `bankruptMark` |  |
| 3 | u8 | `postOracle` |  |
| 8 | u64 | `marketId` |  |
| 16 | pubkey | `market` |  |
| 48 | u64 | `rawBasis` |  |
| 56 | u64 | `entryK` |  |
| 64 | u64 | `posPnl` | Pending positive PnL that is not capital. |
| 72 | u64 | `cachedMm` |  |
| 80 | u64 | `cachedIm` |  |
| 88 | u64 | `lastRefreshSlot` |  |
| 96 | u64 | `lockedMm` |  |

`splToken` (165 bytes; SPL Token account layout; read by launch)

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 0 | pubkey | `mint` |  |
| 32 | pubkey | `owner` | Token owner. |
| 64 | u64 | `amount` |  |
| 72 | u32 | `delegateTag` | COption tag; 0 = no delegate. |
| 108 | u8 | `state` | 1 = initialized, 2 = frozen. |
| 129 | u32 | `closeAuthorityTag` | COption tag; 0 = no close authority. |

`splMint` (82 bytes; SPL Token mint layout; read by launch)

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 36 | u64 | `supply` |  |
| 44 | u8 | `decimals` |  |
| 45 | u8 | `isInitialized` |  |

`marketFeedInLaunch` (240 bytes; accounts.marketFeed; read by launch)

| Offset | Type | Field | Meaning |
| --- | --- | --- | --- |
| 0 | u64 | `discriminator` |  |
| 40 | u8 | `verificationLevel` |  |
| 41 | pubkey | `feedId` |  |
| 73 | i64 | `price` |  |
| 81 | u64 | `conf` |  |
| 89 | i32 | `exponent` |  |
| 93 | i64 | `publishTime` |  |
| 125 | u64 | `postedSlot` |  |
| 208 | u64 | `signedSlot` |  |
| 216 | u64 | `depthA` |  |
| 224 | u64 | `depthB` |  |
| 232 | i8 | `lotExp` |  |
<!-- END GENERATED: accounts -->

### 4.2 Program-derived addresses

Every PDA is the canonical one: `find_program_address(seeds, program)`. A signer seed list is the seeds followed by the one-byte bump.

**How an account is validated.** The check tables of section 16 are exhaustive: an account is validated by exactly the check rows that name it, at the position of those rows, with the error of the row. This section adds no check of its own. A row uses one of three methods and says which: "is PDA x of y" means the address is derived in the instruction and compared; "= curve.field" means the key is compared with a key the curve stored when the account was created at its PDA; "checked by Core" or "by the Token program" in the account table means there is no local check and the callee refuses a wrong account against its own stored state. Conditions joined in one row share that row's error and are evaluated by the order rule of section 3; a guard written before checked arithmetic (`signedSlot <= slot` before `slot - signedSlot`) makes the row return its own error and not `ArithmeticOverflow`.

<!-- BEGIN GENERATED: pdas -->
| PDA | Program | Seeds | Holds | Created by | Signs |
| --- | --- | --- | --- | --- | --- |
| `mintState` | `LAUNCH_PROGRAM` | "mnts", mint | accounts.mintState | launch.open | - |
| `curve` | `LAUNCH_PROGRAM` | "curv", mint, epoch (u16le) | accounts.curve | launch.open, launch.relaunch | Token transfers from escrow, feeEscrow and releaseEscrow; MintTo of shares; Core InitPortfolio, DepositCollateral, WithdrawCollateral and SetPortfolioMatcher as owner of the pool portfolio; Core DepositBuffer as depositor. |
| `shareMint` | `LAUNCH_PROGRAM` | "shar", curve | tokenAccounts.shareMint | launch.open, launch.relaunch | - |
| `escrow` | `LAUNCH_PROGRAM` | "escr", curve | tokenAccounts.escrow | launch.open, launch.relaunch | - |
| `feeEscrow` | `LAUNCH_PROGRAM` | "fesc", curve | tokenAccounts.feeEscrow | launch.open, launch.relaunch | - |
| `releaseEscrow` | `LAUNCH_PROGRAM` | "resc", curve | tokenAccounts.releaseEscrow | launch.graduate | - |
| `lockLot` | `LAUNCH_PROGRAM` | "lot_", curve, holder, lock epoch (u64le), lot (u32le) | accounts.lockLot | launch.redeem | - |
| `lockEpochEnd` | `LAUNCH_PROGRAM` | "lend", curve, lock epoch (u64le) | accounts.lockEpochEnd | launch.settleLocked | - |
| `rewardAuthority` | `LAUNCH_PROGRAM` | "rwrd", curve | no account data; the market's rewardRecipient | never created | Core ClaimReward only. |
| `market` | `LAUNCH_PROGRAM` | "mrkt", curve | upstreamAccounts.market | launch.graduate | - |
| `adapterState` | `LAUNCH_PROGRAM` | "adpt", curve | upstreamAccounts.adapterState | launch.graduate | Adapter InitAdapter. |
| `portfolio` | `LAUNCH_PROGRAM` | "pfl_", curve | upstreamAccounts.portfolio | launch.graduate | - |
| `matcherCtx` | `LAUNCH_PROGRAM` | "mctx", curve | upstreamAccounts.matcherCtx | launch.graduate | Matcher InitOracleAmm. |
| `record` | `FEED_PROGRAM` | 0x65 0x76 ("ev") followed by the venue id as u16 little-endian (bytes), mint, pool | accounts.record | feed.observe | - |
| `marketFeed` | `FEED_PROGRAM` | "mfed", mint, lotExp (i8) | accounts.marketFeed | feed.aggregate | - |
| `oracleAuthority` | `ADAPTER_PROGRAM` | "orac", adapterState | no account data; the market's oracleAuth | never created | - |
| `dexVault` | `CORE_PROGRAM` | "dvlt", DEX | the DEX quote token account | Core InitDex, in the release transaction that creates the DEX (SPEC 2.1) | - |
<!-- END GENERATED: pdas -->

### 4.3 Account creation procedure

Wherever an instruction creates an account at a PDA ("create" in the check tables), it does the following, in this order, with the payer of the instruction:

1. The target has no data and is owned by the System program; otherwise the instruction fails (Launch: 900; FEED: 1008).
2. The target is writable; otherwise it fails (Launch: 901; FEED: 1001).
3. The rent-exempt minimum for the new size is `lamportsPerByteYear x (size + 128) x k`, read with the rent syscall (`sol_get_rent_sysvar`), where `k` is 1 or 2 according to the exemption threshold; a threshold other than exactly 1.0 or 2.0 fails (Launch: 901; FEED: 1001).
4. If the target holds fewer lamports than the minimum: System `Transfer` of the difference from the payer.
5. System `Allocate` of the size, then System `Assign` to the owner program, both signed with the PDA's seeds.

Lamports sent to the address in advance therefore never block a creation, and an address that already holds data is never overwritten. The CPI sequence (conditional `system.transfer`, then `system.allocate`, then `system.assign`) is recorded under `procedures.create` in `spec/cpi.json`.

**Rent is read by syscall, not from a Rent sysvar account.** The previous generation passed the Rent sysvar as an instruction account because the lean-svm revision it was built with could not certify the syscall. That was fixed upstream in lean-svm commit `f25df95` (17 December 2026), which is an ancestor of the revision pinned here (checked in the lean-svm history). Generation 1 therefore takes no Rent account in `Open`, `Relaunch`, `Graduate`, `Observe` and `Aggregate`: one account fewer in each, and about 35 bytes fewer in the publisher's round transaction, which was 70 bytes below the transaction limit. The cost is a dependency: the upstream pin of the generation must contain that fix ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) B-2).

### 4.4 Token account shapes

- A **plain token account of mint M** is an account owned by the SPL Token program, 165 bytes long, whose mint field is M, whose state is 1 (initialized, not frozen), whose delegate tag is 0 and whose close-authority tag is 0.
- A **plain quote token account** is a plain token account of `QUOTE_MINT`.
- A **treasury account** is a plain quote token account whose token owner is `TREASURY_OWNER`. Anyone can create one, so the treasury owner cannot block an instruction by closing its account. The same rule applies wherever a treasury account is taken (`Sweep`, `ResetEmptyCurve`, `RecoverOrphan`).

Only classic SPL Token is supported; the Token program account must be that program and executable.

### 4.5 Live and closed markets

The market account of a curve is its PDA `market`. It is **live** when it is owned by Core, holds lamports, is 464 bytes long and its first four bytes are `"MKTP"`. Otherwise it is **closed**: Core lets anyone close a drained resolved market (Core op 19 writes a tombstone and removes the lamports, `Percolator/Core/SimpleOps.lean:314-350`). Only Launch can sign for the address, and only in `Graduate`, whose phase check runs once per curve, so a closed market address is never a market again.

## 5. Terms

Every number in this specification is a compiled constant from `spec/terms.json`. Constants marked provisional are fixed here so that the specification is complete, and are listed in [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) for confirmation before the build input is frozen.

### 5.1 Tiers

The opener chooses the tier; it fixes the curve's target. Tier ids are compiled per cluster: a build refuses an id it does not contain with 920.

<!-- BEGIN GENERATED: tiers -->
| Tier id | Target (USDC) | Target (atoms) | Virtual quote (atoms) | Virtual shares (atoms) | Buffer seed (USDC) | Largest inventory cap (USDC) | Largest open-interest cap (USDC) | Largest fill cap (USDC) | Depth at which riskBase = target (USDC) | Clusters |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 500 | 500,000,000 | 9,500,000,000 | 2,000,000,000,000 | 4 | 33.333333 | 44.444444 | 5.555555 | 3,333.333334 | devnet |
| 1 | 10,000 | 10,000,000,000 | 190,000,000,000 | 40,000,000,000,000 | 80 | 666.666666 | 888.888888 | 111.111111 | 66,666.666667 | devnet |
| 2 | 25,000 | 25,000,000,000 | 475,000,000,000 | 100,000,000,000,000 | 200 | 1,666.666666 | 2,222.222222 | 277.777777 | 166,666.666667 | devnet |
| 3 | 100,000 | 100,000,000,000 | 1,900,000,000,000 | 400,000,000,000,000 | 800 | 6,666.666666 | 8,888.888888 | 1,111.111111 | 666,666.666667 | devnet |
| 4 | 500,000 | 500,000,000,000 | 9,500,000,000,000 | 2,000,000,000,000,000 | 4,000 | 33,333.333333 | 44,444.444444 | 5,555.555555 | 3,333,333.333334 | devnet |
| 5 | 1,000,000 | 1,000,000,000,000 | 19,000,000,000,000 | 4,000,000,000,000,000 | 8,000 | 66,666.666666 | 88,888.888888 | 11,111.111111 | 6,666,666.666667 | devnet |
<!-- END GENERATED: tiers -->

The three cap columns are the largest notional caps of the tier (`riskBase = target`). The depth column is the smallest signed depth at which `riskBase` equals the target. Below it the caps are non-decreasing step functions of the depth (section 8.2); because of the floors, a cap can already have its largest value a few atoms of depth earlier.

### 5.2 Constants

<!-- BEGIN GENERATED: constants -->
| Constant | Value | Type | Unit | Programs | Derivation |
| --- | --- | --- | --- | --- | --- |
| `BPS` | 10,000 | u64 | basis points denominator | launch, feed | Fixed format. |
| `POS_SCALE` | 1,000,000 | u64 | quantity and price fixed-point scale (E6) | launch | Upstream Percolator/Layout.lean:16 @7bc56732. |
| `QUOTE_DECIMALS` | 6 | u8 | decimals of the quote token | launch, feed | Devnet collateral and Mainnet USDC both have 6 decimals; 1 USDC = 1,000,000 atoms. |
| `SHARE_DECIMALS` | 6 | u8 | decimals of the LP share token | launch | Unchanged from the previous generation. |
| `CURVE_FEE_BPS` | 95 | u64 | bps | launch | Curve fee of 0.95 %. Buy: ceil(spend x 95 / 10,000) on top of the spend. Sell: 0 when the output is 0, else min(ceil(output x 95 / 10,000), output - 1), out of the output; a one-atom output therefore pays no fee. |
| `VIRTUAL_QUOTE_MULT` | 19 | u64 | multiple of the target | launch | virtualQuote = 19 x target. Keeps the price path of the previous generation (9,500 USDC virtual quote at a 500 USDC target) for every tier. |
| `VIRTUAL_SHARES_MULT` | 4,000 | u64 | share atoms per target atom | launch | virtualShares = 4,000 x target (2,000,000 shares at a 500 USDC target in the previous generation). |
| `BUFFER_SEED_BPS` | 80 | u64 | bps of the target | launch | Bad-debt buffer seed = floor(target x 80 / 10,000), taken from the curve fee. 80 < CURVE_FEE_BPS, so a filled curve always holds it (G-006). |
| `REOPEN_DELAY_SECONDS` | 600 | u64 | seconds of Clock.unix_timestamp | launch | A frozen curve can be reopened 600 s after the freeze. |
| `MIN_PRICE` | 10,000 | u64 | quote E6 per lot | feed | Price floor. At 10,000 one unit is 1 bp; the per-slot half step floor(p x 37 / 10,000) is at least 37 units and the agreement band floor(p x 100 / 10,000) at least 100 units (G-008). |
| `MAX_PRICE` | 1,000,000,000,000 | u64 | quote E6 per lot | feed, launch | Upstream MAX_PRICE, Percolator/Layout.lean:27 @7bc56732. |
| `GRADUATE_MIN_PRICE` | 10,000,000 | u64 | quote E6 per lot | launch | Lower edge of the migration window: 1,000 x MIN_PRICE, so the price can fall three decimal orders before it leaves the domain. |
| `GRADUATE_MAX_PRICE` | 999,999,999 | u64 | quote E6 per lot | launch | Upper edge of the migration window (inclusive): below 10^9, so the price can rise three decimal orders before MAX_PRICE. |
| `LOT_EXP_MIN` | -9 | i8 | decimal exponent | feed | Smallest lot: 10^-9 whole tokens. |
| `LOT_EXP_MAX` | 18 | i8 | decimal exponent | feed | Largest lot: 10^18 whole tokens. |
| `PRICE_AGREEMENT_BPS` | 100 | u64 | bps of the lower price | feed | Two venue prices must agree within 1 % of the lower one. |
| `MAX_CONF_BPS` | 500 | u64 | bps of the price | feed, launch | Bound on every observation and market feed confidence; equal to the Adapter and Matcher bounds below, so FEED never writes a feed they refuse as wide. |
| `EVIDENCE_MAX_AGE_SLOTS` | 150 | u64 | cluster slots | feed, launch | Maximum age of the cluster slot the publisher signed. |
| `MAX_OBSERVATION_AGE_SECONDS` | 60 | u64 | seconds | feed | Maximum age of the signed Mainnet observation time against Clock.unix_timestamp. |
| `MAX_CLOCK_SKEW_SECONDS` | 30 | u64 | seconds | feed, launch | How far an observation time may lie ahead of the cluster clock; the upstream feed parser tolerates the same 30 s (Percolator/OracleAdapter.lean:442-445 @7bc56732). |
| `MAX_DEPTH` | 100,000,000,000,000,000 | u64 | quote atoms | feed | Upper bound of a signed pool depth (10^17 atoms, 100 billion USDC), so the sum of two depths fits u64. |
| `PUBLISHER_COUNT` | 1 | u8 | keys | feed | Size of the compiled signer set. Generation 1 has one publisher key; the message and record formats reserve room for more. |
| `PUBLISHER_THRESHOLD` | 1 | u8 | signatures | feed | Signatures required per observation. 1 in Generation 1. |
| `DEPTH_RISK_NUM` | 15 | u64 | numerator | launch | riskBase = min(target, floor(depth x 15 / 100)): the inventory cap (riskBase / 15) is then at most 1 % of the signed depth. |
| `DEPTH_RISK_DEN` | 100 | u64 | denominator | launch | See DEPTH_RISK_NUM. |
| `INVENTORY_DEN` | 15 | u64 | denominator | launch | inventoryNotional = floor(riskBase / 15) (6.67 %, the ratio of the previous generation). |
| `OI_NUM` | 4 | u64 | numerator | launch | oiNotional = floor(riskBase x 4 / 45) (8.89 %). |
| `OI_DEN` | 45 | u64 | denominator | launch | See OI_NUM. |
| `FILL_DEN` | 90 | u64 | denominator | launch | fillNotional = floor(riskBase / 90) (1.11 %). |
| `UPSTREAM_MAX_OI` | 10,000,000,000,000 | u64 | quantity atoms | launch | Upstream MAX_OI, Percolator/Layout.lean:28 @7bc56732. Graduate fails when a quantity cap exceeds it; it never clamps. |
| `MAX_GRADUATION_OI_NOTIONAL` | 100,000,000,000,000 | u64 | quote atoms | launch | 10^14 atoms. Open-interest notional at graduation may not exceed it, which leaves a 1,000-fold price rise below upstream MAX_MKT_NOTIONAL = 10^17 (Percolator/Layout.lean:29 @7bc56732). |
| `MARKET_IM_BPS` | 3,334 | u64 | bps | launch | Initial margin. |
| `MARKET_MM_BPS` | 1,667 | u64 | bps | launch | Maintenance margin. |
| `MARKET_LIQ_FEE_BPS` | 50 | u64 | bps | launch | Liquidation fee. |
| `MARKET_TRADE_FEE_BPS` | 10 | u64 | bps per opening side | launch | Core trading fee. It accrues to the market reward and is split at settlement: LP_FEE_SHARE_BPS to the pool, the rest to the treasury (SPEC 9.1). **Provisional.** |
| `MARKET_MAX_MOVE_BPS` | 75 | u64 | bps per oracle step | launch | Maximum mark move per price update; halved by upstream when the previous update was one slot earlier. |
| `MARKET_MAX_STALENESS_SLOTS` | 2,667 | u64 | cluster slots | launch | Wind-down may start when the current slot exceeds lastOracleSlot + 2,667. ceil(600,000 ms / 225 ms). |
| `MARKET_MIN_MM` | 10,000 | u64 | quote atoms | launch | Minimum maintenance margin per open leg: 0.01 USDC, far above one atom so that rounding cannot drain a position. **Provisional.** |
| `MARKET_FUNDING_CFG` | 0 | u64 | packed | launch | Funding off. |
| `ADAPTER_MAX_FEED_AGE_SECONDS` | 60 | u64 | seconds | launch | Oracle Adapter feed age limit (PythV2 publish_time). |
| `ADAPTER_MAX_CONF_BPS` | 500 | u64 | bps | launch | Oracle Adapter confidence limit. |
| `ADAPTER_FUNDING_BPS_PER_STEP` | 0 | u64 | bps | launch | Funding off. |
| `MATCHER_BASE_SPREAD_BPS` | 15 | u64 | bps | launch | Half-spread on fills that add pool inventory. It stays in the pool in full. The Matcher adds the market trading fee on top of it in its quote (SPEC 9.1). **Provisional.** |
| `MATCHER_REDUCE_SPREAD_BPS` | 3 | u64 | bps | launch | Spread on inventory-reducing fills. |
| `MATCHER_MAX_SKEW_BPS` | 18 | u64 | bps | launch | Maximum inventory skew. |
| `MATCHER_IMPACT_BPS` | 10 | u64 | bps at full inventory | launch | Linear impact. |
| `MATCHER_CONF_MULT_BPS` | 20,000 | u64 | bps | launch | Confidence multiplier (2.0 x). |
| `MATCHER_MAX_UTIL_BPS` | 15,000 | u64 | bps | launch | Notional over equity limit. |
| `MATCHER_PAUSED` | 0 | u8 | flag | launch | Not paused. |
| `MATCHER_CROSS_BETA_BPS` | 0 | u16 | bps | launch | One market per pool: no cross-market skew. |
| `MATCHER_TOXIC_FLOW_MAX_BPS` | 50 | u16 | bps | launch | Cap of the toxic-flow surcharge and of the volatility surcharge (each). **Provisional.** |
| `MATCHER_BASIS_SURCHARGE_BPS` | 0 | u16 | bps | launch | Off. |
| `MATCHER_QUAD_IMPACT_BPS` | 0 | u16 | bps | launch | Off. |
| `MATCHER_VOL_MULT_BPS` | 10,000 | u16 | bps | launch | Realised-volatility multiplier (1.0 x). **Provisional.** |
| `MATCHER_EWMA_DECAY_SLOTS` | 150 | u16 | cluster slots | launch | Decay horizon of the volatility and flow averages. **Provisional.** |
| `MATCHER_CORR_GROUP` | 0 | u8 | group | launch | Independent. |
| `MATCHER_MAX_FEED_AGE_SECONDS` | 60 | u64 | seconds | launch | Matcher feed age limit; Launch uses the same value when it prices the pool against an open position. |
| `MATCHER_MAX_CONF_BPS` | 500 | u64 | bps | launch | Matcher confidence limit. |
| `MATCHER_COOLDOWN_SLOTS` | 2,667 | u64 | cluster slots | launch | Delay between a Matcher exit request and the refusal of inventory-increasing quotes. Only the portfolio owner can make that request; the curve never does (SPEC 13). **Provisional.** |
| `RESERVE_MULTIPLE` | 5 | u64 | multiple of the pool portfolio's initial margin | launch | The pool keeps equity of at least 5 x its initial margin against redemptions: reserve = E - Q with Q = min(F, E - 5 x I). The multiple is the one the upstream Vault used for its exit gate (Percolator/PercolatorVault.lean:1342-1345 @7bc56732); Core alone requires 1 x. Kept because it is the solvency margin of the LPs behind an open position and matches the Matcher's entry rule that new inventory needs initial margin of at most a tenth of equity. **Provisional.** |
| `LP_FEE_SHARE_BPS` | 8,000 | u64 | bps of the settled market reward | launch | Part of the Core trading fee that goes into the pool at every fee settlement while the market is not Resolved; the rest is the treasury's. The remainder of the division is carried in the curve to the next settlement, so the split does not depend on how often fees are settled. **Provisional.** |
| `FLAG_ACCEPT_ZERO` | 1 | u8 | bit | launch | Sell, Redeem: accept a payment of zero. |
| `FLAG_FORFEIT_RESIDUAL` | 2 | u8 | bit | launch | Redeem: give up the part of the pool's pending profit. |
<!-- END GENERATED: constants -->

## 6. Curve

### 6.1 Identity, epochs and phases

A curve is identified by a Mainnet token mint and an epoch. Epoch 0 is created by `Open`; epoch `e + 1` by `Relaunch` once the curve of epoch `e` has graduated and its market is resolved or closed (section 12). The mint state account of the mint holds the newest epoch.

```
          Open ──Buy reaching the target──▶ Frozen ──Graduate──▶ Graduated
           ▲  │                              │
           │  └────────Graduate (at target)──┼──────────────────▶
           └──────Reopen (600 s after freeze)┘
   ResetEmptyCurve: Open or Frozen with a share supply of 0 ──▶ Open (initial state)
```

| Phase | Buy | Sell | Reopen | Graduate | ResetEmptyCurve | Deposit, Redeem and the other instructions of a pool |
| --- | --- | --- | --- | --- | --- | --- |
| 0 Open | while reserve < target | yes | no | at the target, with holders | at supply 0 | no |
| 1 Frozen | no | no | after 600 s | with holders | at supply 0 | no |
| 2 Graduated | no | no | no | no | no | yes |

### 6.2 Buy

With `T = curve.target`, `r = curve.reserve`, `vq = curve.virtualQuote`, `vs = curve.virtualShares` and the caller's `amount`:

```
budget = floor(amount x 10,000 / 10,095)
spend  = min(budget, T - r)                      must be > 0
shares = floor(spend x vs / (vq + spend))        must be > 0, < vs, >= minimumShares
fee    = ceil(spend x 95 / 10,000)               spend + fee <= amount
```

`spend` goes to the escrow, `fee` to the fee escrow, `shares` are minted to the buyer. Then `vq += spend`, `vs -= shares`, `r += spend`. All rounding is against the buyer. The purchase that reaches the target is capped at the remaining amount, so `r` never exceeds `T`.

Bounds for every tier (`T <= 10^12`): `vq <= 20 x T <= 2 x 10^13`, `vs <= 4,000 x T = 4 x 10^15`, `spend x vs <= 4 x 10^27 < 2^128`, `amount x 10,000 < 2^128` for every 64-bit amount. A purchase of the whole target mints `200 x T` share atoms.

Two quantities must be kept apart: `reserve`, the quote the curve accounts for, and the escrow's token balance, which can be larger by a `surplus = balance - reserve` that someone sent to the escrow outside Buy. A surplus is allocated to nobody before graduation (section 11). A Buy that reaches its supply check (an Open curve below its target) is refused with 913 when the share supply is 0 while `reserve` is not: such a reserve has no owner and is recovered by `ResetEmptyCurve` (section 11), never by the next buyer.

### 6.3 Sell

With `S` the share supply and the caller's `shares`:

```
output = r                                          when shares = S   (last holder takes the whole reserve)
       = floor(shares x vq / (vs + shares))         otherwise
fee    = 0                                          when output = 0
       = min(ceil(output x 95 / 10,000), output - 1) otherwise
net    = output - fee                               must be >= minimumQuote; > 0 unless flag bit 0
```

The shares are burned, `net` goes to the seller and `fee` to the fee escrow, both out of the escrow. Then `r -= output`, `vq -= output`, `vs += shares`. Selling is possible in phase Open at any reserve, including at the target after a reopen.

Invariants the rules maintain before graduation (G-001): `vq = 19 x T + r`, and the escrow balance is at least `r`. (`Graduate` sets `r = 0` and leaves `vq` and `vs` as they were; they have no meaning afterwards.) `vs + S = 4,000 x T` holds as long as nobody burns shares through the Token program directly; such burns only raise what the remaining shares redeem.

### 6.4 Freeze and reopen

The Buy that makes `r = T` sets phase Frozen and `frozenAt = now`, unless the curve was reopened before. A frozen curve refuses Buy and Sell. `Graduate` is callable by anyone as soon as evidence exists. If it does not arrive, `Reopen` is callable by anyone once `now >= frozenAt` and `now - frozenAt >= 600`; it sets phase Open and `reopened = 1`. A reopened curve that is filled again stays Open at the target (buys are refused because the reserve is full, sales work) until `Graduate`, which accepts an Open curve at the target. There is no second freeze and no Buy that carries evidence.

### 6.5 Fee escrow and buffer seed

Curve fees are not paid to a treasury account. They go to the curve's fee escrow, a quote token account owned by the curve. `Sweep` moves, at any time and for anyone, everything above the buffer seed `floor(T x 80 / 10,000)` to a treasury account; after graduation it moves everything, which is then the treasury's part of settled trading fees (section 9.2). `Graduate` takes the seed from the fee escrow and deposits it into the new market's bad-debt buffer.

The fee escrow of a curve at its target always holds the seed (G-006): after every instruction, `balance >= min(seed, floor(r x 95 / 10,000))`. Buy adds `ceil(spend x 95 / 10,000)` while `r` grows by `spend`; Sell adds a fee while `r` falls; Sweep never goes below the seed; `ResetEmptyCurve` sets `r = 0` and empties the fee escrow, which is consistent because the right side is then 0. At `r = T` the right side is the seed because 80 < 95.

Consequences: Buy and Sell take no treasury account, so the state of a treasury account cannot stop them; and the buffer seed is treasury money from the moment it is collected.

### 6.6 Reset of an empty curve

`ResetEmptyCurve` applies to a curve that has not graduated and whose share supply is 0, for example a curve nobody bought into, or one whose holders all sold or burned. It moves whatever the escrow holds to a treasury account, restores the initial virtual reserves and sets the tier given in the instruction. It is permissionless. Because the tier of a curve without holders can be changed by anyone, opening a curve with an unsuitable tier does not block a mint: a buyer puts `ResetEmptyCurve` with the tier it wants and its Buy into one transaction.

Limit: while a curve has a holder (supply above 0) its tier cannot be changed, and after graduation never. Whoever makes a purchase, however small, after choosing the tier therefore fixes the tier for as long as shares stay outstanding; if all shares are sold or burned before graduation the curve can be reset again.

## 7. FEED

Nothing on the cluster can observe a Mainnet pool. Every price, confidence and depth in FEED is a statement signed by the compiled publisher key. FEED enforces that a record holds exactly what that key signed for this cluster, this program, this mint, this pool and this round, that it is fresh and newer than what the record held, and that a market feed is derived from the two records of one signed round. It cannot check that the publisher read the pools honestly. A compromised publisher key can write any price inside these bounds; Generation 1 does not solve this (section 13).

### 7.1 Signed observation message

<!-- BEGIN GENERATED: message -->
256 bytes, signed by PUBLISHER_0 (Ed25519).

| Offset | Size | Type | Field | Meaning |
| --- | --- | --- | --- | --- |
| 0 | 16 | bytes[16] | `domain` | ASCII "PERPUP_FEED_OBS2". |
| 16 | 32 | bytes[32] | `genesis` | Genesis hash of the cluster FEED runs on (GENESIS_HASH). |
| 48 | 32 | pubkey | `program` | The FEED program id. |
| 80 | 32 | pubkey | `mint` | Base: the Mainnet token mint. |
| 112 | 32 | pubkey | `pool` | Mainnet pool observed. |
| 144 | 32 | pubkey | `peerPool` | Pool of the other observation the publisher formed this round with. |
| 176 | 2 | u16 | `venue` | Registered venue id of pool. Signing it states that the pool is owned by that venue's DEX program (terms.json venues). |
| 178 | 2 | u16 | `peerVenue` | Registered venue id of peerPool; differs from venue. |
| 180 | 1 | u8 | `baseDecimals` | Decimals of the base mint. |
| 181 | 1 | u8 | `quoteDecimals` | Must be 6. |
| 182 | 1 | i8 | `lotExp` | Lot exponent: price is per 10^lotExp whole base tokens. LOT_EXP_MIN to LOT_EXP_MAX. |
| 183 | 1 | u8 | `signer` | Index of the signing key in the compiled signer set. Must be 0 in Generation 1. |
| 184 | 8 | u64 | `price` | Quote (Mainnet USDC) E6 per lot. |
| 192 | 8 | u64 | `conf` | Confidence, quote E6 per lot. |
| 200 | 8 | u64 | `depth` | Quote depth of the pool at obsSlot, quote atoms. |
| 208 | 8 | u64 | `obsSlot` | Mainnet slot of the observation. |
| 216 | 8 | i64 | `obsTime` | Mainnet unix time of the observation. |
| 224 | 8 | u64 | `signedSlot` | Slot of the cluster FEED runs on, read by the publisher when signing. |
| 232 | 24 | bytes[24] | `reserved` | Must be zero. Reserved for a signer-set version, a quorum bitmap and a time-weighted reference price. |
<!-- END GENERATED: message -->

Compared with the previous generation the message no longer carries the DEX program and the quote mint, which are compiled constants bound by the program id in the message, and gains the peer pool and venue, the lot exponent, the depth and a signer index. The domain tag changed, so no signature of the previous generation is valid here.

**Reserved signer set.** `signer` names which key of the compiled signer set signed; the set has one key and the threshold is 1. Records keep a `signerMask` and 24 reserved bytes, the message 24 reserved bytes. A later generation can add signers and a quorum inside these formats.

**Depth.** `depth` is the publisher's statement of the pool's quote-side depth in quote atoms at `obsSlot`. FEED only bounds it by `MAX_DEPTH` and stores it. This document fixes the representation, not the measurement. **A versioned publisher specification is a normative dependency of the generation**: before the first Generation 1 observation is signed it must define, for every registered venue, which side and which price range of a pool's liquidity counts, the snapshot slot, token normalisation, rounding, the treatment of a measurement that is not available, and the rule by which the lot exponent of a mint is chosen. Two publishers following only this document could sign different depths for the same pool; that gap is closed there, not here ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-10). The generation manifest names the version of that specification.

### 7.2 The Ed25519 check

`Observe` requires that the instruction immediately before it in the same transaction is an instruction of the Ed25519 program with no accounts and 368 data bytes: a 16-byte header, the 32-byte public key at offset 16, the 64-byte signature at 48 and the 256-byte message at 112. The header is exactly the bytes `01 00 30 00 ff ff 10 00 ff ff 70 00 00 01 ff ff`: one signature; signature offset 48, public key offset 16, message offset 112 and message size 256, each with instruction index `0xFFFF` (this instruction). FEED reads that instruction through the Instructions sysvar: the current index is the last two bytes of the sysvar data, the previous instruction's offset comes from the offset table. The runtime has verified the signature before any instruction runs. Any other shape fails with 1003. Anyone may relay a signed observation.

### 7.3 Records

One record exists per (venue, mint, pool). Its address has the pool as a seed, so a pool that appears later, or a pool the publisher switches to, gets its own record and an old record simply stops being updated (G-018). A record's mint, pool, venue and base decimals never change; everything else is overwritten by each accepted observation.

- **Order.** An observation is accepted over a stored one only if its Mainnet time is strictly greater, its Mainnet slot is not smaller and its signed cluster slot is not smaller. Order is by the signed Mainnet time, which the freshness rule bounds by the cluster clock plus 30 s. The Mainnet slot has no such bound: a signed observation with a far too large Mainnet slot stays in its record, and in a market feed it reached, until a later observation carries a slot at least as large; later honest rounds are refused with 1011 until then. Only the publisher can sign such a value. The publisher specification requires slot and time from one finalized snapshot and a journal of signed rounds.
- **Exact repeat.** A message equal to the record's content in every signed field that varies (peer pool and venue, lot exponent, price, confidence, depth, Mainnet slot and time, signed cluster slot) succeeds and writes nothing, after every earlier check including freshness. A relay that overlaps another, or resends after an ambiguous delivery, therefore does not fail the transaction that also carries the other observation and the `Aggregate`; a repeat extends no freshness, because nothing is written.
- **What the order does not give** (limits). Time has a resolution of one second: a second observation of the same pool in the same second, even from a later Mainnet slot, is refused. Each message names its peer's pool and venue but not its peer's price, confidence or depth. That the two numeric contents of an aggregated pair were issued together rests on a rule of the publisher specification ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-10, A-17): the publisher signs at most one message per (pool, Mainnet slot, time), takes both observations of a round from one finalized Mainnet snapshot, and issues at most one round per mint and second.

### 7.4 Aggregation

`Aggregate` writes the market feed of a mint from two records only if they are the pair the publisher formed: same mint, different venues and pools, the same Mainnet slot and time, the same lot exponent, and each naming the other as its peer (G-019). An outsider can therefore not choose among records or combine observations of different moments. Both records must be fresh and their prices must agree within 100 bps of the lower one. With `lo <= hi` the two prices:

```
price = lo + floor((hi - lo) / 2)
conf  = max(confA, confB) + ((hi - lo) - floor((hi - lo) / 2))        must be <= floor(price x 500 / 10,000)
```

so `[price - conf, price + conf]` contains both venue prices. `publishTime` is the round's Mainnet time and must be strictly greater than the stored one, and the round's Mainnet slot must not be smaller than the stored one, except that aggregating the pair the feed already holds, when that pair still passes every earlier check (records fresh, in agreement), succeeds and writes nothing. A transaction that puts `Aggregate` in front of `Graduate` therefore does not fail merely because someone aggregated the same round first. `Graduate` itself reads only the stored feed: it can succeed on a feed whose records have since been overwritten, as long as the feed is fresh by its own times. The feed also stores the round's Mainnet slot, the smaller signed cluster slot and both depths.

The first 133 bytes are the Pyth `PriceUpdateV2` layout the upstream Adapter and Matcher parse, with verification level Full, the mint as feed id and exponent -6.

### 7.5 Price domain and lot scaling

A price is quote atoms (E6) per lot of `10^lotExp` whole base tokens. `lotExp` is signed (`LOT_EXP_MIN` to `LOT_EXP_MAX`), so a token price inside the representable range (below) can be expressed by a number in the middle of the domain.

- **Floor and ceiling.** FEED accepts a price only in `[MIN_PRICE, MAX_PRICE] = [10,000, 10^12]`. At the floor one unit is one basis point, the Adapter's per-slot half step `floor(p x 37 / 10,000)` is at least 37 units and the agreement band at least 100 units, so the mark of a market with open interest can always move towards an accepted feed price (G-008). A real price is never raised to the floor: an observation below it is refused.
- **Outside the domain.** If the real price leaves the domain, the publisher can sign no acceptable observation, the market feed ages, Adapter cranks fail once it is older than 60 s, and when the current slot exceeds the market's last oracle slot by more than 2,667 anyone may start the wind-down. The market then settles at its last mark. A frozen mark with a live oracle cannot occur.
- **One unit per feed.** The market feed address has `lotExp` as a seed. A market's Adapter and Matcher are bound to one feed account for life, so the unit of a market's price never changes (G-020). A later curve epoch of the same mint can graduate on a feed with another lot exponent. Limit: `Graduate` accepts any fresh market feed of the mint. While the publisher changes a mint's lot exponent, the feed of the old exponent stays fresh for up to 60 s (up to 90 s when its time lay ahead of the cluster clock), and whoever calls `Graduate` in that time chooses which of the two feeds the new market is bound to; a market bound to the retired one loses its price and winds down. The publisher specification must therefore forbid a change of lot exponent while a curve of the mint is at its target or its market is live, and no program enforces that ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-7).
- **Migration window.** `Graduate` requires the feed price in `[10^7, 10^9)`: three decimal orders above the floor and three below the ceiling. For a mint in the representable range, the lot exponent the publisher specification prescribes (section 7.1) puts the price inside it.
- **Representable token prices.** With `lotExp` from -9 to 18, a price inside the migration window exists for token prices from 10^-17 USDC to just under 10^12 USDC per whole token (10^7 / 10^6 / 10^18 up to 10^9 / 10^6 x 10^9). A mint outside that range cannot graduate in this generation. How a real price becomes the integer of an observation (rounding, choice of exponent) is fixed by the publisher specification.

There is no price band around the migration price and no cap on a trader's gain: a market is never ended because its price moved inside the domain.

## 8. Graduation

`Graduate` is one instruction, sent by anyone, normally after `Aggregate` in one version-0 transaction. It has no deadline and no fee. It requires the curve at its target, at least one share outstanding, and price evidence; then it creates the market and its companion accounts, funds the bad-debt buffer, creates the pool portfolio with the curve as owner, deposits the reserve into it as its capital, creates the Matcher context, binds it to the portfolio and sets phase Graduated. If any step fails, the whole transaction is rolled back and the curve is as before.

### 8.1 Evidence

Evidence is one account: a FEED market feed of the curve's mint. Launch does not read records: every rule about venues, pools, rounds, agreement and signatures is enforced in FEED alone, and Launch checks what FEED cannot know at aggregation time, namely freshness at the moment of graduation and the migration window:

- owned by FEED, 240 bytes, the layout constants, feed id equal to the curve's mint;
- price in `(0, MAX_PRICE]` and in the migration window; confidence within 500 bps of the price;
- `publishTime` at most 60 s before and at most 30 s after now; `postedSlot` not after the current slot;
- the feed's signed cluster slot at most 150 slots old.

The market is created at exactly the feed's price, so its mark equals the feed from the first slot.

### 8.2 Terms derived at graduation

Trading capacity follows the tier and the signed liquidity. With `T` the target, `D = depthA + depthB` of the feed and `P` its price:

```
riskBase          = min(T, floor(D x 15 / 100))
inventoryNotional = floor(riskBase / 15)            at most 1 % of D
oiNotional        = floor(riskBase x 4 / 45)        at most 1.34 % of D
fillNotional      = floor(riskBase / 90)            at most 0.17 % of D
quantity(n)       = floor(n x 1,000,000 / P)
```

`Graduate` fails with 915 unless `fillQuantity > 0`, `oiQuantity <= 10^13` (upstream's limit; nothing is clamped) and `ceil(oiQuantity x P / 10^6) <= 10^14`. With the compiled tiers and the window the last two always hold (`check-spec.mjs`); they are enforced regardless.

The programs put no depth threshold on migration: a curve at its target migrates whenever the publisher has signed a fresh round for its mint with a price in the window (section 7.5) and a depth large enough that the fill cap is at least one quantity atom. At the publisher's admission depth of 15,000 USDC the inventory cap is 150 USDC for every tier of 2,250 USDC or more, far above that. Whether the publisher signs for a mint at all is its off-chain admission rule; the programs do not know it. A market on thin liquidity gets a pool that quotes small size.

There is no deposit cap; capital beyond what the caps can use is idle. Later deposits follow section 10.3.

**What the caps are and are not** (limit). They are quantities fixed at the migration price, each enforced by upstream at one point (`Percolator/OracleAmmMatcher.lean:1039-1048, 1094-1106`; `Percolator/Core/Kernels.lean:975-982`):

- the fill cap limits every single fill the Matcher quotes, in either direction;
- the inventory cap, the utilisation limit and the limit of initial margin against 10 % of current pool equity apply only to a fill that adds pool inventory;
- the market's `maxOi` limits each side's open interest when a trade opens fresh quantity.

Nothing re-evaluates a cap as the price moves, and the depth can leave after graduation. The caps bound entry, not an LP's loss: an LP can lose the whole deposit in one market.

### 8.3 Phases

`Graduate` runs the twelve phases of its entry in section 16 in order; each CPI follows the contract of the same name in section 17. The order is observable only through which error a failing transaction returns.

### 8.4 The market it creates

| Object | Terms |
| --- | --- |
| Core market | initial mark `P`; margins 3,334 / 1,667 bps; liquidation fee 50 bps; trade fee 10 bps per opening side; mark move at most 75 bps per update while the market has open interest or basis (an empty market's mark snaps to the feed); `maxOi = oiQuantity`; staleness limit 2,667 slots; minimum maintenance margin 10,000 atoms; funding off; reward recipient = PDA `rewardAuthority`; no insurance authority, no buffer authority, no insurance fronting |
| Bad-debt buffer | `floor(T x 80 / 10,000)` quote atoms from the fee escrow |
| Oracle Adapter | bound to the market and the market feed; feed age at most 60 s; confidence at most 500 bps; funding off |
| Pool portfolio | a Core portfolio at PDA `portfolio` of the curve, 976 bytes, owner = the curve; capital = the whole escrow balance (`>= T`); bound once to the Matcher context |
| Release escrow | PDA `releaseEscrow` of the curve: a quote token account owned by the curve, empty at graduation (section 10.5) |
| Matcher | base spread 15 bps, reduce spread 3 bps, skew up to 18 bps, impact 10 bps, confidence multiple 2.0, utilisation limit 150 %, surcharges as in section 5.2, `maxInvQty = inventoryQuantity`, `maxFillQty = fillQuantity`, feed age at most 60 s, confidence at most 500 bps, exit cooldown 2,667 slots |

Core's parameter rules for these values (`Percolator/Core/SimpleOps.lean:89-109`) and the Matcher's (`Percolator/OracleAmmMatcher.lean:700-701, 833-844`) are recomputed by `check-spec.mjs`. The word at byte 57 of the CreateMarket data, an exit window in earlier upstream versions, is not read by Core at this commit and is sent as 0.

Quote sent to the curve escrow outside Buy before graduation is part of the deposit and so belongs to the share holders of that moment. No shares are minted at graduation: the shares sold on the curve are the pool's shares, about 200 share atoms per quote atom of a pool at its target. There are no dead shares; a pool whose shares are all redeemed or burned is handled by section 11.

## 9. Fees

### 9.1 Fee model

| Flow | Rule | Goes to |
| --- | --- | --- |
| Curve fee | 95 bps: on a Buy `ceil(spend x 95 / 10,000)` on top of the spend; on a Sell 0 when the output is 0 and `min(ceil(output x 95 / 10,000), output - 1)` otherwise, out of the output | the curve's fee escrow; the buffer seed stays until graduation, the rest to a treasury account by `Sweep` |
| Trading fee | 10 bps, charged by Core per sub-operation of a trade (table below), in the paying portfolio's free capital: `ceil(ceil(qty x mark / 10^6) x 10 / 10,000)` | the market's reward; at settlement 80 % into the pool, 20 % to the treasury (section 9.2) |
| Execution spread | per sub-operation with an execution price other than 0 and other than the mark: `ceil(qty x abs(exec - mark) / 10^6)`, moved by Core inside the trade from the capital of the portfolio that trades worse than the mark to the capital of the other (`Percolator/Core/Kernels.lean:825-853`). An execution price of 0 means "at the mark": no spread | the counterparty's capital in the same instruction; on fills against the pool this is pool income in full, and it can be negative |

Core executes a trade as one or more sub-operations, each with its own rounding (upstream, `Percolator/Core/Kernels.lean:940-1124, 1143-1193`):

| Core mode | What it does | Trading fee |
| --- | --- | --- |
| 0, open | Both portfolios open or increase | Both pay |
| 1, close | Both portfolios reduce | None |
| 2 and 3, hand-off | One portfolio reduces and the other takes the position over; open interest is unchanged | The portfolio that takes the position over pays |
| 4, netted | Core splits the quantity into a close, then a hand-off, then an open, as far as each applies, at the same execution price | As each sub-operation |

A fill against the pool passes four stages (upstream, `Percolator/OracleAmmMatcher.lean:1039-1203`; `Percolator/Core/TradeAndLiqOps.lean:482-492, 619-633`):

1. **Matcher, quantity.** `rawFill = min(maxQty, maxFillQty)`; a fill that reduces the Matcher's inventory is `min(rawFill, inventory)` and needs mode 1 or 4; any other fill is `rawFill`. A fill that adds inventory beyond the inventory cap is refused, not clipped.
2. **Matcher, price.** A fill that adds pool inventory is quoted from the worse of mark and feed for the taker, moved against the taker by the confidence pad, plus an edge: base spread (15 bps), skew, impact, the surcharges, and the market's trading fee added on top (`:1174-1179`), so the taker's price contains the fee rate Core charges the pool for opening; it is refused outside the band `mark +- floor(mark x 1,667 / 10,000)`. A fill that reduces pool inventory is quoted with the reduce spread (3 bps) and a skew term of the opposite sign, which can be a rebate; while a side is reduced by ADL the Matcher drops the skew term and allows only the pure close.
3. **Core, acceptance.** `0 < fillQty <= maxQty` (no equality), an execution price above 0 and at most `MAX_PRICE`, the caller's directional limit price when it is not 0, and for a Matcher close with a limit price of 0 the spread band. Core's band check refuses; it never changes the price.
4. **Core, settlement** of spread and fee as in the tables above, each rounded on its own.

**What a trader pays and what the pool earns: an idealized example** (provisional terms; calibration is an open decision, [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-2). For a trade of notional `N` at the base terms, with the mark equal to the feed, without skew, impact, surcharges and confidence pad, large enough that rounding to atoms does not matter, and with fees settled before the market is resolved:

| | Trader pays | Pool receives | Treasury receives |
| --- | --- | --- | --- |
| Open against the pool (mode 0) | 15 bps spread + 10 bps fee in the price + 10 bps own trading fee = 35 bps | 25 bps in the price, less its own 10 bps fee, plus 80 % of both fees (16 bps) = 31 bps | 20 % of both fees = 4 bps |
| Close against the pool (mode 1) | 3 bps reduce spread, no fee | 3 bps | 0 |
| Round trip | 38 bps | 34 bps | 4 bps |
| Two users trade directly, both opening | 10 bps each | 80 % = 16 bps in total | 4 bps in total |

For comparison: the previous generation charged 30 bps per opening side with no spread rule; the first draft of this generation 63 bps spread and 6 bps fee with nothing of the fee for LPs (75 bps to open). Skew (up to 18 bps), impact (up to 10 bps at full inventory), the surcharges of section 5.2 and the confidence pad come on top and all go to the pool. The table is not a settlement rule. The Matcher prices also a reducing fill from the confidence-adjusted worse reference, with direction-dependent rounding; every amount is rounded to atoms on its own (a fill of one quantity atom at a mark of 10^7 pays one atom of spread and one atom of fee per opening side, of which the split gives the pool one and the treasury one); and trading fees not settled before resolution go to the treasury (section 9.2). No single fill guarantees income: a reducing fill can give spread back, and the pool carries the inventory risk.

At resolution Core moves the remainder of the market's realized pool (once no positive PnL is pending) and the unused bad-debt buffer into the market's reward (`Percolator/Core/Kernels.lean:120-159`). In a Resolved market the whole reward stays with the treasury (section 9.2): the buffer was treasury money, and upstream puts no bound on the swept remainder, so it is not described here as a few atoms.

### 9.2 Fee settlement

`SettleFees`, and the first step of `Deposit`, `Redeem`, `SettleLocked` and `RecoverOrphan` (the shared rows `settle` in `spec/instructions.json`), does this, in this order:

1. If the market is live and `accrued = market.rewardAccrued > 0`: Core `ClaimReward` of exactly `accrued` into the curve's fee escrow, signed by the reward authority PDA.
2. When something was claimed and the market is not Resolved: `total = accrued x 8,000 + curve.feeCarry` (exact), `lpPart = floor(total / 10,000)`, and the new `feeCarry = total - lpPart x 10,000` (below 10,000). Otherwise `lpPart = 0` and `feeCarry` is unchanged. If `lpPart > 0`: Core `DepositCollateral` of `lpPart` from the fee escrow into the pool portfolio, signed by the curve. Because the remainder is carried, the totals the pool and the treasury receive do not depend on how often, or by whom, fees are settled.
3. Postconditions (904): the fee escrow rose by `accrued - lpPart`, the pool's capital by `lpPart`, and the reward is 0 after a claim.

What stays in the fee escrow after graduation is the treasury's; `Sweep` sends the whole balance to a treasury account. Because no share is minted or burned and no pool value is paid before this step, trading fees already accrued in Core are in the pool's value whenever Launch mints or burns a share (G-012); a transfer of share tokens settles nothing and needs nothing settled. Fees that accrue while nobody deposits or redeems simply wait in the market's reward; they are part of nobody's price until settled, which is why settlement comes first and is permissionless on its own. Limit: trading fees still unsettled when a market is resolved go to the treasury in full, together with what the last `ClaimResolved` sweeps into the reward. Anyone can call `SettleFees` before `ResolveMarket`, and anyone can call `ResolveMarket` first; no rule decides the order.

### 9.3 AssertPosition

Trading itself is upstream's: a wallet deposits collateral into its own Core portfolio and trades against the pool through Core `TradeWithMatcher`. Upstream bounds a signed trade from above (`maxQty`), bounds its price (a limit price other than 0) and fixes the collateral moved (deposit and withdrawal amounts), but it has no smallest fill: the Matcher clips a fill to its fill cap and, for a fill that reduces its inventory, to that inventory, and Core accepts any `0 < fillQty <= maxQty` (`Percolator/OracleAmmMatcher.lean:1039-1040`; `Percolator/Core/TradeAndLiqOps.lean:482-492`). A clipped fill would commit with the whole deposit.

`AssertPosition` closes that gap without a program in front of Core. It is permissionless, takes no signer, reads a Core portfolio and a Core market, makes no CPI and writes nothing. It succeeds only if the portfolio's position in the market is exactly the expected side and raw basis; a transaction in which no later instruction changes that position leaves it at exactly the expected side and quantity or fails as a whole (G-031). That is a statement about the end state; an exact fill of a stated order additionally needs the starting position asserted before the trades, or a portfolio created in the transaction.

- **The leg** is found by the market key stored in the leg slot, across all eight slots; two matching active slots are refused (Core keeps at most one, `Percolator/Core/Kernels.lean:425`).
- **Flat expectation:** no leg, or a flat leg with raw basis 0. A flat leg may carry pending profit; the assertion ignores it.
- **Non-flat expectation:** both sides of the market must have open interest equal to their raw total, otherwise 925. On a side reduced by ADL an opening trade credits at least as much raw basis as its quantity, and generally more (`Percolator/Core/Kernels.lean:528-534`), so a clipped fill could show the expected raw number; the condition is mandatory and has no flag. Then side and raw basis must be equal exactly, otherwise 926.
- **Accounts are not bound to a signer.** The trade in the same transaction binds the portfolio to its owner; the assertion names the accounts the signed message names. A client that asserts another portfolio or market than it trades gets no protection, which is why the builder fixtures of G-031 compare them.

Limits: it bounds neither price nor collateral (Core's limit price and the fixed deposit and withdrawal amounts do); it covers one market; a non-flat expectation fails with 925 in a market reduced by ADL, where only a flat end state can be asserted and no quantity is stated; a later instruction in the same transaction could change the position again, so the assertion is the last instruction that touches it; inclusion and the network fee are outside it. The client sequences are in [appendix A](APPENDIX-A-WALLET-FIRST.md), which is not normative.

## 10. The pool: value, deposits and pro-rata redemption

After graduation the reserve of a curve is the capital of a Core portfolio the curve owns, and it is the other side of every trade the Matcher fills. This section is PerpUp's own accounting. It replaces the upstream Vault; where it ports a rule of the Vault the upstream lines are cited.

### 10.1 Pool values

Read in the instruction, after fee settlement and after the checks of section 10.2:

```
A        = supply of the curve's share mint                  ordinary shares
L        = curve.lockedShares                                pool shares of all lock lots of the current epoch (section 10.5)
T        = A + L                                             pool shares (checked addition)
F        = portfolio.capital                                 free capital
E        = F + portfolio.totalLockedMm                       equity: what Core holds for the pool
I        = portfolio.totalIm                                 initial margin of the pool's position
residual = sum of posPnl over the leg slots with active != 0 pending profit; not part of E
Q        = 0                        when I > floor(E / 5)    what the pool can pay now
         = min(F, E - 5 x I)        otherwise                (the guard bounds the product and the difference)
reserve  = E - Q                                             what must stay
```

- **Equity** is the upstream Vault's definition, free capital plus locked maintenance margin (`Percolator/PercolatorVault.lean:749-763`). A refreshed leg has its losses in capital already; its profit is capital when realized and `posPnl` while pending (section 14). Pending profit is not equity: it may never be funded.
- **The reserve multiple is 5**, the multiple of the upstream Vault's exit gate (`Percolator/PercolatorVault.lean:1342-1345`); Core alone would allow withdrawals down to 1 x initial margin (`Percolator/Core/VaultOps.lean:92-93`). It is kept: it is the LPs' solvency margin behind an open position, a withdrawal down to 1 x would leave a pool that any adverse step liquidates, and it fits the Matcher's entry rule that new inventory needs initial margin of at most a tenth of equity (`Percolator/OracleAmmMatcher.lean:1094-1106`). It is a provisional term ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-2).
- **Value per share** is `E / T`, the same for both classes. Every rounding is against the party that acts: a deposit mints the floor, a redemption pays the floor and locks the ceiling.
- **Donations.** Core lets anyone deposit collateral into any portfolio (`Percolator/Core/VaultOps.lean:36-57`). An amount sent to the pool portfolio this way raises `F` and `E` for all shares and gives its sender no share and no claim. So does a burn of shares outside Launch: the burner's part passes to the rest. A donation or a burn can make one share atom worth many quote atoms; the rounding rules of sections 10.3 to 10.5 hold in that case too, with the limit stated in section 10.4. Share tokens are ordinary SPL tokens and transfer freely; a transfer moves the right, nothing else. Lock lots are accounts of their holder and do not transfer.
- **Who may redeem.** Whoever the Token program accepts as authority over the source token account: its owner, or a delegate within its allowance. One exception is closed by Launch: the classic Token program lets anyone burn from an account whose token owner field is the System program or the incinerator address; `Sell` and `Redeem` refuse such source accounts (901), so a burn there never earns a payment.

### 10.2 When the pool may be priced

`Deposit`, `Redeem`, `SettleLocked` and `RecoverOrphan` make the shared rows `nav` before they read the pool values. They port the conditions under which the upstream Vault priced a withdrawal (`Percolator/PercolatorVault.lean:656-763, 795-830, 1391-1446`) and those under which Core accepts one (`Percolator/Core/Kernels.lean:297-328, 387-403`). The order below is Launch's own and normative; it is not upstream's. Intended differences: Launch applies Core's withdrawal conditions (cached initial margin, locked margin) to deposits too; it replaces the Vault's repeated reading of the Matcher context by the bindings fixed at Graduate (one market, one feed, one context per pool); and it has no rule against a deposit and a redemption in one slot, which G-013 bounds instead.

1. **Resolved profit first.** If the market is live and Resolved and the portfolio still has a leg slot of this market, Launch calls Core `ClaimResolved` for it: the funded part of the pending profit becomes capital and the slot's `posPnl` becomes 0.
2. **Market** (901). If a leg slot has a position, the market account must be live (section 4.5), bound to the DEX and in status 0, 1 or 2; a leg against a closed or malformed market is refused.
3. **Legs** (922). Every leg slot with a position (`active != 0`, `side != 0`) belongs to the curve's market, was refreshed in the current slot (`lastRefreshSlot = Clock.slot`; the caller puts a Core `RefreshLeg` in front, which is permissionless), has no bankruptcy mark, has the market's entry index, was refreshed after any oracle step of this slot, has `lockedMm >= cachedMm`, and has cached maintenance and initial margin equal to

```
eff         = 0                                   when raw = 0
            = rawBasis                            when oi >= raw
            = ceil(rawBasis x oi / raw)           otherwise          oi, raw: the leg's side of the market
dust        = 0                                   when raw = 0 or oi >= raw or eff = 0
            = floor((eff - 1) / 2,000,000) + 1    otherwise
m           = 0 when eff = 0, else ceil(ceil(eff x markPrice / 10^6) x bps / 10^4) + dust (checked)
margin(bps) = max(minMm, m) when rawBasis > 0, else m
```

   with `markPrice`, the side's `oi` and raw total, `mmBps`, `imBps` and `minMm` read from the market account (`Percolator/Core/Kernels.lean:238-241, 269-286, 318-327`). A refresh cures staleness and re-locks margin as far as the portfolio has free capital (`Percolator/Core/Kernels.lean:585-605`); where capital is missing the leg stays under-locked and pricing waits until it is liquidated or capital returns.
4. **Spot alignment** (905, 906, 927), only when the market is Active and the pool holds a position: the market feed is the one the market was created on, in FEED's layout, with a price in `(0, MAX_PRICE]`, a confidence of at most 500 bps of it, a publish time at most 60 s old and at most 30 s ahead, a posted slot not after the current slot (`Percolator/OracleAdapter.lean:438-448`), and **the mark equals the feed price**. In wind-down and resolved status there is no feed check, as upstream (`Percolator/PercolatorVault.lean:803-806`). A flat pool needs no feed.
5. **Deposit only** (927): with a position, the oracle was updated in the current slot (`market.lastOracleSlot = Clock.slot`), upstream's strict mode for deposits (`Percolator/PercolatorVault.lean:808-809`).

Limit (a moving feed). One Adapter crank moves the mark by at most `floor(mark x 75 / 10,000)`, or `floor(mark x 37 / 10,000)` when the previous oracle step was in the slot before, and Core accepts one oracle update per slot (a second fails with Core 126; `Percolator/OracleAdapter.lean:654-668, 843-859`; `Percolator/Core/SimpleOps.lean:189-192`). While the pool holds a position, pricing succeeds in a slot only if the mark already equals the feed (then the transaction carries no crank), or the transaction's own crank is the slot's first update and the feed is within one step. A positioned Deposit additionally needs the oracle updated in the current slot, so it always carries the slot's first crank or follows it in the same slot; an aligned mark from an earlier slot is not enough (927), and a crank after another party's update of the same slot fails (Core 126). Until then deposits and redemptions wait: until the mark has caught up, the pool is flat, or the market leaves Active status. Waiting costs nothing by itself, but the pool's position keeps gaining or losing value meanwhile, and a price newer than the stored feed is not protected against.

### 10.3 Deposit

`Deposit(amount, minimumShares)`: anyone, while the market is Active.

```
minted = floor(amount x T / E)
cost   = ceil(minted x E / T)          at most amount; this is what the depositor pays
```

It is refused when pending profit exists (`residual != 0`, 912; upstream `Percolator/PercolatorVault.lean:1306`), when the pool has no equity or no share (`E = 0` or `T = 0`, 928), when `amount = 0` (902), when `minted = 0` or below `minimumShares` (903), and with `ArithmeticOverflow` when `T + minted` would exceed 2^64 - 1 (the shares of both classes together must stay within 64 bits, or no later instruction could add them up). The depositor pays `cost`, not `amount`: when one share atom is worth many quote atoms, the part of `amount` that buys no whole share atom is not taken. The quote goes straight into the pool portfolio through Core `DepositCollateral`, signed by the depositor; the shares are minted by the curve. At the share price of a fresh pool the 64-bit limit is a pool of about 9 x 10^16 atoms.

A pool with `T = 0` (everything redeemed or burned) or `E = 0` takes no deposit; a pool with `T = 0` never does again in this epoch (section 11).

A depositor buys into the pool as it is, position included. A deposit raises `E` and so lowers the lock fraction of section 10.4 for everybody.

### 10.4 Redeem: pro rata

`Redeem(shares, minimumQuote, flags)` burns ordinary shares. With the pool values:

```
num  = max(0, reserve x T - L x E)                 what the locked shares do not yet cover, times T
den  = A x E
lock = 0                                           when num = 0        the reserve is covered, or there is none
     = shares                                      when num >= den     nothing can be paid now
     = ceil(shares x num / den)                    otherwise
pay  = floor((shares - lock) x E / T)
```

All of it is exact arithmetic for every 64-bit equity (direct deposits into the pool are not bounded): `reserve x T`, `L x E` and `A x E` are below 2^128 and `shares x num` below 2^192, so an implementation needs a 256-bit intermediate for the one division; no value is rounded before the final `ceil` and `floor`. (An earlier draft floored the value of each class in quote atoms first; one quote atom can be hundreds of share atoms, and a split redemption then locked hundreds of share atoms more than a single one.)

The holder's `shares` are burned, `lock` pool shares are recorded as a lock lot of the holder (section 10.5), and `pay` quote atoms are withdrawn from the pool portfolio to the holder's quote account. It fails unless `pay >= minimumQuote` and (`pay > 0` or flag bit 0), and with 912 if the shares that leave the pool would give up a whole atom of pending profit (`floor((shares - lock) x residual / T) > 0`) unless flag bit 1 is set; the shares that become locked keep their part of it.

- **Same fraction for everyone** (G-021). The fraction `f = num / den` (0 when `E = 0`) depends only on the pool. In exact arithmetic, while ordinary shares remain, a redemption leaves it unchanged: numerator and denominator both scale by `(A - shares) / A x (E - pay) / E`, and `reserve` is unchanged because `E` and `Q` fall by the same `pay`. In integers, with `p = E / T` the value of one share atom at the first state and nothing else changing the pool:
  1. One call: the lock exceeds `shares x f` by less than one share atom, and the payment falls short of the value of the shares paid by less than one quote atom. Both stay in the pool.
  2. One order split into `k` calls, against the same order in one call: at most `k` share atoms more are locked; at most `k x (1 + p)` quote atoms less are paid; less than `1 + p` more is paid; and never more than the `Q` of the first state. A split can lock fewer shares and pay more than the whole order, because what earlier calls leave behind lowers `f`.
  3. Two holders of equal amounts who redeem everything one after the other: their payments differ by less than `2 x (1 + p)` quote atoms, and their locks by less than `2 + 1 / p` share atoms (two quote atoms of value are many share atoms when a share atom is cheap).
- **Indivisible share atoms** (limit; an open owner decision, [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-21). The three bounds are in share atoms. A pool that started on the curve has 200 share atoms per quote atom (`p` = 0.005), and two equal holders are then paid within about two quote atoms of each other. Only where one share atom has become valuable are the bounds large: in a pool with six share atoms and 149,999 quote atoms of equity (about 25,000 per share atom) and a reserve of 50,000, the first of two holders of three is paid 24,999 and locks 2, the second is paid 75,000 and locks nothing; the first then holds the whole reserve as a lock lot.
- **What changes the fraction.** Only changes of the pool: a position opened, closed or repriced, a loss, a deposit, a donation. A holder who redeems later meets the fraction of that later moment, which can be lower or higher. `minimumQuote` protects against a fraction raised just before a redemption.
- **Locked shares** are pool shares: same value per share, same part of every later gain, loss, fee and donation (G-024). They are what stays behind as the reserve of an open position: at full pool inventory and an unchanged price about 11 % of the pool (5 x 3,334 bps x 1/15), more when the price has risen against a short pool, up to everything.
- **A redemption that pays nothing** needs flag bit 0. If the whole pool is reserve it converts the shares into a lock lot. If the shares are worth less than one quote atom and nothing has to be locked, it burns them for nothing: flag bit 0 is consent to exactly that.

### 10.5 Lock epochs: one settlement, exact payment

The locked part of a redemption is not a token (a fungible locked token can only be paid in order of arrival). It is recorded as a **lock lot** of the holder, and all lots of a **lock epoch** are settled together, once, when the pool is flat.

**State.** Per curve: `lockedShares` (`L`: the pool shares of all lots of the current epoch; part of `T`, cover of the reserve), `lockEpoch`, and the release escrow, a quote token account of the curve. Per lock: a lot account at PDA `lockLot` of (curve, holder, epoch, lot number), 104 bytes, created by the `Redeem` that locks, at the holder's cost. Per settled epoch: a record at PDA `lockEpochEnd` of (curve, epoch), 32 bytes.

**Locking** (in `Redeem`, when `lock > 0`). One for one, no conversion:

```
lot.start = lockedShares;   lot.shares = lock;   lot.epoch = lockEpoch;   lockedShares += lock
```

The lot is the interval `[start, start + lock)` of the epoch; the lots of an epoch are disjoint and together are `[0, L)`. The holder chooses a lot number it has not used in this epoch (930 otherwise; the number is checked only when `lock > 0`), so a holder can lock repeatedly, also while the epoch is unsettled; each lock is its own lot. The number is 32 bits wide: a holder has 4,294,967,296 lots per curve and epoch. The largest 64-bit epoch number takes no lock (900), which is why the increment at a settlement can never overflow.

**Settlement** (`SettleLocked`, permissionless, no parameter). After fee settlement and the pricing checks of section 10.2, with the pool values:

```
required:  L > 0,  I = 0  and  F = E        the pool is flat: no initial margin, no locked margin, reserve 0   (929)
           residual = 0                     no profit of the pool is pending                                    (912)
P = floor(L x E / T)                        withdrawn once from the pool portfolio into the release escrow
record (epoch, U = L, P);   lockedShares = 0;   lockEpoch += 1
```

**Payment** (`CollectLocked`, signed by the holder, at any time after the settlement, in any state of the curve and the market). A lot `[a, b)` of a settled epoch is paid

```
due = floor(P x b / U) - floor(P x a / U)
```

once, from the release escrow to an account the holder names; the lot is then marked collected. The payments of all lots of an epoch sum to exactly `P` (the sum telescopes), in every order; a lot's payment is within one quote atom of `P x lock / U`; and lots that subdivide one contiguous interval are paid together exactly what one lot over that interval would be paid (G-024). Which lot gets a rounding atom depends on where its interval lies: with `U = 3` and `P = 50,002`, a holder of two shares is paid 33,334 for the lot `[0, 2)` and 33,335 for the lots `[0, 1)` and `[2, 3)`. The bound of one atom is per lot, or per run of adjacent lots of one holder.

**What "flat" means, exactly.** `I = 0` and `F = E` are read from the pool portfolio after the checks of section 10.2, so on a coherent, current state: no leg has initial margin and no margin is locked. `residual = 0` is the sum of pending profit over the leg slots. A flat leg slot may remain; a position of any size, however small, is not flat: its margin is at least the market's minimum of 10,000 atoms.

**How long a locked holder can wait, and what it can do** (stated plainly).

- There is **no partial release**. Locked value is paid only after a moment at which the pool held no position and no pending profit and someone called `SettleLocked`. Until then it stays invested and at risk. If positions against the pool are never all closed while the market is Active, that moment does not come before the market ends.
- **A small position keeps the pool from being flat.** A trader can hold the smallest position against the pool with a margin of the market's minimum, 10,000 quote atoms, at prices in the migration window (more at higher marks: one quantity atom at a mark of 10^12 needs 333,400), and no carrying cost, since funding is off. That costs the trader little and keeps every lot of the epoch waiting.
- **What a holder can do about it, in eligible states only:** take the pool's inventory over, and settle in the same transaction. The holder takes the pool's side: if the pool is long `q`, the holder buys `q` and ends long; if the pool is short `q`, the holder sells `q` and ends short (the pool's position changes with the opposite sign). In Core this is a hand-off (Matcher mode 4, Core modes 2 and 3; mode 0 cannot do it), which leaves open interest unchanged, so the open-interest cap does not stand in the way. It needs: the pool's leg refreshed before the trade; a fresh feed and a price inside the Matcher's band; no ADL on the market (the Matcher refuses the reducing mode 4 then); margin in the holder's own portfolio for the whole position, about a third of its notional; fills that cover the whole inventory (each is clipped to the fill cap, and a full inventory is about six fill caps, so several trade instructions); no pending profit of the pool afterwards; and the whole transaction inside the size and compute limits, which is not measured. The holder then carries the position and its risk. A holder that already has an opposing position can close it against the pool instead (mode 1), where that closes the pool's whole inventory. This is a remedy for some states, not a general exit.
- **The guaranteed end** is the end of the market: after wind-down and resolution every leg is cleared, `ClaimResolved` (called by `SettleLocked` itself when needed) turns the funded part of pending profit into capital, and the pool is flat with no pending profit. From then on `SettleLocked` succeeds, subject to the completion of upstream's wind-down ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) B-16).
- **Pending profit** blocks settlement outright, also for a flat pool in an Active market; whether it can always be realized there is not established (B-15). In a Resolved market it is claimed first.
- **Locked shares take part in everything until settlement**: gains, losses, fees, donations. All lots of an epoch are settled at one moment and one price; whoever calls `SettleLocked` chooses that moment among the moments at which the pool is flat.

**What it costs.** Rent of 104 bytes per lock, paid by the holder and not returned (accounts are never closed); 32 bytes per settled epoch, paid by the caller of `SettleLocked`; one token account per curve, created in `Graduate`. Lots cannot be transferred; only the holder's signature collects, so a holder that is a program address needs a way to sign `CollectLocked`. The arithmetic is two divisions of a 128-bit product by a 64-bit number; there is no index, no remainder and no unit conversion.

**Why not partial releases.** An earlier revision released the surplus of the locked class step by step through a cumulative index with per-holder checkpoints. Two reviews found that its rounding could strand quote, that splitting a lock moved ownership to earlier holders, and that its unit cap could stop partial releases altogether; both recommended this form. The price is the waiting time above.

**What Core checks in a withdrawal.** For correctly supplied accounts Launch has established the conditions on the portfolio before, so a refusal by Core on those grounds is not expected (G-022); the DEX token account and the token accounts are validated by Core and the Token program, and a wrong one fails there (Core 113 for the DEX token account): owner signature and DEX binding; amount above 0; every open leg refreshed in the slot, unmarked and locked, coherent with the market account passed as trailing account (Core 122, 107); `pay <= capital` (Core 108); `capital - pay + totalLockedMm >= totalIm` (Core 107) (`Percolator/Core/VaultOps.lean:59-101`). Launch passes seven accounts when the portfolio has no leg with a position and the market as eighth account when it has one.

### 10.6 Wind-down, resolution, lost shares

- **Wind-down.** Deposits are refused (the market is not Active). Redemptions work without feed checks; the leg still has to be refreshed while it is open, and it is cleared by the permissionless Core `ClearDeadLeg`. A redemption during wind-down whose leaving shares would give up a whole atom of pending pool profit is refused with 912 unless the holder forfeits; the profit is settled at resolution.
- **After resolution.** The first pricing instruction calls `ClaimResolved` for the pool; from then on the pool is flat, the reserve is 0, `Redeem` pays the full value, and one `SettleLocked` settles the lock epoch, after which every lot collects its part. Nothing is guaranteed about the amount: the pool can have lost everything.
- **A closed market** (drained and closed by anyone, section 4.5) changes nothing for the pool: its capital is in the portfolio, and the settlement and nav rows make no CPI for a market that is not live.
- **A pool without shares** (`T = 0`: no share outstanding and no locked share left) takes no deposit and has no holder; what it holds goes to the treasury through `RecoverOrphan` as it becomes payable, and while its market is live and Active its capital still backs the Matcher's quotes. The mint can be relaunched only after that market is resolved or closed (section 12). A pool with shares but no equity takes no deposit until equity returns (a donation, a gain).
- **No exit right that stops a market.** A locked part can stay locked for as long as a position is open, grows when the price moves against the pool, and remains at risk like every other share. It is paid only after the pool has been flat with no pending profit and the lock epoch was settled (section 10.5): after the last position against the pool was closed or liquidated, after a holder flattened the pool itself, or when the market ends for one of the reasons of section 13.

## 11. Funds without an owner

Share tokens are bearer tokens: anyone can burn their own through the Token program, and quote can be sent to any token account or, through Core, into any portfolio. The rules (G-017):

| Situation | Rule |
| --- | --- |
| Curve not graduated, supply 0, `reserve > 0` | `ResetEmptyCurve` sends the whole escrow balance (reserve and surplus) and the whole fee escrow to a treasury account and resets the curve. Until then a `Graduate` that reaches its supply check is refused with 913 (below the target it fails earlier, with 900), and so is every Buy that reaches its supply check; the reserve can neither migrate nor be taken by the next buyer. |
| Curve not graduated, supply 0, `reserve = 0`, surplus in the escrow | Two transitions compete, and the rules do not decide between them: `ResetEmptyCurve` sends the surplus to a treasury account; a Buy is allowed, which leaves the surplus allocated to nobody and moves the curve into the next row. |
| Curve not graduated, supply above 0, surplus in the escrow | The surplus is allocated to nobody until one of two transitions: `Graduate` deposits the whole escrow balance into the pool, and it then belongs to whoever holds shares at that moment; if instead all shares are sold or burned first, the rows above apply. A holder has no claim on a surplus before graduation. |
| Quote sent into the pool portfolio directly (a donation) | Part of the pool: it raises the value of every share and of every lock lot. |
| Shares burned outside Launch | Their part of the pool passes to the remaining shares and lock lots. |
| Curve graduated, no share outstanding and no locked share left in the pool (`T = 0`) | The pool has no owner. `RecoverOrphan` pays what the pool can pay now (`Q`) to a treasury account, under the pricing conditions of section 10.2 and only when `Q > 0`, and again whenever more is released; a part held as reserve behind an open position waits until the position ends. This is the only meaning "orphaned" has left: there is no receipt, and as long as one share atom of either class exists the pool belongs to its holders and the treasury can take nothing. |
| Quote in the fee escrow | Treasury money: `Sweep` (above the buffer seed before graduation, everything after). |

Not covered: lamports; shares in a token account nobody can sign for (their part of the pool stays in the pool and is never paid, and `RecoverOrphan` stays closed because `T > 0`; tokens in an account whose token owner is the System program or the incinerator can be burned by anyone through the Token program, which passes their part to the rest); quote sent to a curve's escrow after graduation or to its release escrow from outside (no instruction moves it); a lock lot whose holder never collects (its part stays in the release escrow).

RecoverOrphan was kept, against one of the two consultations that preceded this design, for one reason: without it a pool whose shares were all burned would hold quote that no instruction could ever move. In its new form it divides nothing among holders (it runs the same settlement and pricing checks as a redemption and pays `Q`), so the earlier objection (a caller choosing how to partition a receipt) no longer applies.

## 12. Relaunch

A wind-down is irreversible in upstream, and a mint has one market per curve. `Relaunch` opens the next curve epoch of a mint once the previous epoch's curve has graduated and its market is resolved or closed (G-025). Holders of the previous epoch keep their rights: `Redeem`, `SettleLocked`, `CollectLocked`, `SettleFees`, `Sweep` and `RecoverOrphan` of the old curve keep working under their ordinary checks, with the old curve's own accounts. Epochs are numbered 0 to 65,535; `Relaunch` is refused at 65,535. Records are shared between epochs; the market feed is shared when the lot exponent is the same.

## 13. Trust, freeze points and limits

Stated here so that documentation built from this specification carries them; the wording for public documents is in [TRACE.md](TRACE.md).

- **One publisher key.** Its compromise allows any price, confidence and depth inside FEED's bounds for every mint. No real funds belong under a single key. The formats reserve a signer set; Generation 1 does not use it.
- **Pools can be controlled.** For a token whose issuer owns the pools and the supply, arbitrage does not discipline the price and no depth rule holds; admission is the only defence and it is off-chain.
- **Depth is a snapshot.** Caps are fixed from the depth signed at graduation. Depth can leave afterwards.
- **Wind-down is permissionless and final** once a market's last price update is more than 2,667 slots old (the first eligible age is 2,668), whatever the reason: a stopped publisher, two venues disagreeing by more than 100 bps for that long, a price outside the domain, or bad debt that uses up the buffer (a charge that leaves the buffer at 0 winds the market down in that instruction, also when the shortfall equals the buffer exactly; `Percolator/Core/Kernels.lean:698-708, 809-815`), and independently upstream's ADL floor rule (`Percolator/Core/TradeAndLiqOps.lean:355-365`).
- **Wind-down work grows with the number of portfolios** that hold a leg; the programs do not bound it.
- **Token issuer.** The quote token's issuer can freeze the DEX quote account (every market), a curve escrow, a fee escrow, a release escrow (which stops SettleLocked and CollectLocked of that curve), or a user's account. Nothing in the programs can prevent or repair that.
- **Shared DEX.** All markets of the generation write one DEX account and one DEX token account.
- **Locked lots.** A redemption pays only what the pool can pay beyond its reserve of 5 x initial margin; the rest becomes lock lots of the holder. They stay invested and at risk, cannot be transferred, and are paid only after the pool has been flat with no pending profit and the lock epoch was settled; there is no partial release, and a dust position against the pool is enough to keep it from being flat until someone takes that position over or the market ends (section 10.5). No holder can force a position closed or a market down.
- **Own accounting.** Pool value, freshness, fee settlement and redemption are PerpUp code, not the certified upstream Vault. An error there is a direct loss for LPs; the guarantees G-012 to G-015 and G-021 to G-024 state what has to be proven and tested before any release.
- **Pricing needs the mark at the feed** while the pool holds a position (section 10.2); in fast markets deposits and redemptions wait.
- **Matcher exit state.** Only the owner of the pool portfolio can request it (`Percolator/OracleAmmMatcher.lean:1281-1315`); the curve never does, so nobody can put a pool into reduce-only mode.
- **Lot exponent.** A change of a mint's lot exponent by the publisher ends every live market of that mint bound to the old feed, and during the change the caller of `Graduate` chooses the feed (section 7.5).
- **Publisher rounds.** FEED authenticates each observation; that the two observations of a pair were measured together is the publisher's rule (section 7.3).
- **Lock lots.** A holder has 2^32 lot numbers per curve and lock epoch, and the last 64-bit epoch number takes no lock; a redemption that locks nothing needs neither.
- **Rent.** `Graduate` funds five accounts; that rent is not returned to the payer.
- **Share supply.** Share counts are 64-bit. A deposit that would take the shares of both classes together above 2^64 - 1 fails; redemptions are not affected.

## 14. Upstream behaviour this specification relies on

Read in Percolator Lean at `7bc56732`; paths are relative to `Percolator/`. Between the previous generation's pin (`f8be70ef`) and this commit the program sources changed only in their import lines; `Layout.lean` moved down by one line.

| Behaviour | Source |
| --- | --- |
| Scales and hard bounds: `POS_SCALE` 10^6, `MAX_PRICE` 10^12, `MAX_OI` 10^13, `MAX_MKT_NOTIONAL` 10^17, `MAX_STALENESS` 9,000 | `Layout.lean:16-33` |
| Market, portfolio and leg layouts; opcodes (24 `depositBuffer`, 25 `withdrawBuffer`) | `Layout.lean:132-205, 420-444` |
| CreateMarket: accounts, data offsets (optional tail: reward recipient at 81, funding at 113, max front at 121, insurance authority at 123, buffer authority at 155), parameter rules, initial state; byte 57 not read | `Core/SimpleOps.lean:67-143` |
| At creation `ceil(maxOi x price / 10^6)`, with the configured maximum open interest, must not exceed 10^17. On every oracle update `ceil(oi x newPrice / 10^6)`, with the larger of the two sides' current open interest, must not exceed 10^17, else the update fails | `Core/SimpleOps.lean:108-109, 231-234` |
| Oracle update: one step per slot; empty market snaps; otherwise the move is at most `floor(mark x bps / 10,000)` with the bps halved when the previous update was one slot earlier | `Core/SimpleOps.lean:189-215`; `OracleAdapter.lean:651-668` |
| StartWindDown: permissionless when the oracle age exceeds the staleness limit; ResolveMarket needs zero open interest, basis and active legs | `Core/SimpleOps.lean:272-306` |
| CloseAccount of a drained resolved market by anyone, only at zero reward, buffer and pools | `Core/SimpleOps.lean:314-350` |
| DepositBuffer: permissionless, depositor signs, status Active or WindDown, amount above 0 | `Core/VaultOps.lean:171-200` |
| WithdrawBuffer needs a non-zero buffer authority | `Core/VaultOps.lean:208-237` |
| A shortfall charges `min(shortfall, buffer)`; the market enters wind-down in that instruction if the buffer is then empty; only bankruptcy paths may leave a shortfall | `Core/Kernels.lean:690-708, 794-823` |
| An independent ADL floor can also wind a market down | `Core/TradeAndLiqOps.lean:350-366` |
| Margin of a leg with a position (side not flat, `rawBasis > 0`): `max(minMm, ceil(ceil(eff x mark / 10^6) x bps / 10^4) + dust)`. `eff` is the leg's effective quantity: 0 when the side's raw total is 0, `rawBasis` when the side's open interest is at least its raw total, else `ceil(rawBasis x oi / raw)` (a side reduced by ADL). `dust` is 0 on an unreduced side and `ceil(eff / 2,000,000)` on a reduced one. The helper returns 0 for `eff = 0`; the minimum is then applied by the leg synchronisation. The minimum is a floor on the margin requirement, not on the position size | `Core/Kernels.lean:238-241, 269-286, 560-576` |
| Winner PnL: realized into capital only in Active status and only while the pool covers all pending PnL (no insurance fronting at `maxFrontBps = 0`); deferred to ClaimResolved otherwise | `Core/Kernels.lean:655-688` |
| ClaimResolved: needs the leg slot (flat, zero basis); pays 0 when `resolvedDen = 0` or `posPnl = 0`, else `floor(posPnl x resolvedNum / resolvedDen)`, into capital; sets `posPnl` to 0; frees the slot when it is also without locked margin; sweeps dust | `Core/TradeAndLiqOps.lean:431-462`; `Core/Kernels.lean:450-459` |
| Resolution sweep: dust, orphan insurance and an authority-less buffer go to the reward when a reward recipient exists and no insurance authority | `Core/Kernels.lean:120-159` |
| Execution spread `ceil(qty x abs(exec - mark) / 10^6)` moves between the two portfolios' capital inside the trade, from the side trading worse than the mark; where the clamp applies, `abs(exec - mark)` is limited to `floor(mark x (imBps - mmBps) / 10^4)` (some closing modes are not clamped) | `Core/Kernels.lean:825-853` |
| Trade fee `ceil(ceil(qty x mark / 10^6) x feeBps / 10^4)` to the market reward: both sides of an opening trade, the portfolio that takes the position over in a hand-off (in mode 3 that is the one taking over the short), nothing on a pure close | `Core/Kernels.lean:855-861, 996-1003, 1102-1110` |
| Core passes `imBps - mmBps` to the matcher as its band | `Core/TradeAndLiqOps.lean:585-587` |
| ClaimReward: only the reward recipient signs; a requested amount of 0 means everything accrued; the call fails when the resulting amount is 0 or exceeds the reward | `Core/VaultOps.lean:243-272` |
| One oracle update per slot: a second fails with Core 126; the Adapter crank does not skip it | `Core/SimpleOps.lean:189-192`; `OracleAdapter.lean:843-859` |
| RefreshLeg is permissionless and needs no fresh oracle | `Core/TradeAndLiqOps.lean:75-119` |
| InitAdapter: accounts, data, the adapter state signs; feed parser and freshness (60 s age, 30 s ahead) | `OracleAdapter.lean:407-464, 545-644` |
| The upstream Vault's pricing conditions that section 10.2 ports: leg scan and equity; market and feed alignment with strict mode for deposits; none of the feed checks in wind-down or resolved status; no deposit while profit is pending; the exit gate of 5 x initial margin | `PercolatorVault.lean:656-763, 794-830, 1297-1327, 1342-1345` |
| InitPortfolio: any signer becomes the stored owner; SetPortfolioMatcher: the owner signs, the context key is stored; DepositCollateral: any signer, no owner check, amount above 0; WithdrawCollateral: owner signs, legs fresh and locked against trailing market accounts, payment at most free capital, remaining equity at least initial margin | `Core/SimpleOps.lean:260-269, 352-364`; `Core/VaultOps.lean:36-101` |
| The Matcher reads the LP portfolio, the feed and its context, calls no other program, and takes exit requests only from the portfolio owner | `OracleAmmMatcher.lean:1239-1315` |
| InitOracleAmm: accounts, data (optional cooldown after the market descriptors), parameter rules, values read from the market | `OracleAmmMatcher.lean:683-754, 791-871` |
| Matcher entry checks on inventory-increasing fills: inventory cap, utilisation, initial margin within 10 % of equity; quote formulas, fee on top, band | `OracleAmmMatcher.lean:909-913, 962-969, 1089-1106, 1174-1203` |
| `mulDiv64`, `mulDiv64Ceil` | lean-svm `LeanSVM/Math.lean:93-115` at `82342d34` |

Not confirmed from source, and therefore listed in [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md): the executable hashes at the pin, the runtime limits, and the quoting behaviour of the Matcher at the new terms beyond the formulas read.

## 15. Resource envelopes

Budgets every build must stay inside; none is a measurement (G-030). Runtime limits assumed: 1,232 bytes per transaction, invoke height at most 5.

<!-- BEGIN GENERATED: envelopes -->
| Instruction | Accounts | Data bytes | Highest invoke height | Compute budget (units) | Note |
| --- | --- | --- | --- | --- | --- |
| `launch.open` | 11 | 34 | 2 | 200,000 |  |
| `launch.relaunch` | 13 | 34 | 2 | 200,000 |  |
| `launch.buy` | 9 | 17 | 2 | 200,000 | Fits a legacy transaction without a lookup table. |
| `launch.sell` | 9 | 18 | 2 | 200,000 | Fits a legacy transaction without a lookup table. |
| `launch.reopen` | 1 | 1 | 1 | 50,000 |  |
| `launch.graduate` | 20 | 1 | 3 | 400,000 | Launch, Core, Token. Sent with feed.aggregate in one version-0 transaction with an address lookup table. The previous generation measured about 95,000 units for a Graduate with Vault CPIs; this one has none of those and adds four Core CPIs. |
| `launch.settleFees` | 10 | 1 | 3 | 150,000 | Launch, Core, Token. |
| `launch.sweep` | 5 | 1 | 2 | 100,000 |  |
| `launch.resetEmptyCurve` | 7 | 2 | 2 | 100,000 |  |
| `launch.deposit` | 15 | 17 | 3 | 300,000 | Launch, Core, Token. Sent after an Adapter crank and a Core RefreshLeg of the pool portfolio when the pool holds a position; must fit a version-0 transaction with a lookup table. |
| `launch.redeem` | 17 | 22 | 3 | 300,000 | Launch, Core, Token. With a compute budget instruction and the creation of the holder's quote account it must fit a version-0 transaction with a lookup table; with a crank and a refresh in front as well. Each redemption that locks something costs the holder the rent of a lot of 104 bytes. |
| `launch.settleLocked` | 16 | 1 | 3 | 300,000 | As launch.redeem. Costs the caller the rent of 32 bytes. |
| `launch.collectLocked` | 8 | 1 | 2 | 60,000 | One Token transfer and two 128-bit divisions. Fits a legacy transaction. |
| `launch.recoverOrphan` | 13 | 1 | 3 | 300,000 |  |
| `launch.assertPosition` | 2 | 10 | 1 | 20,000 | No CPI. Once or twice per wallet-first transaction (appendix A). Estimated in the hundreds of units; to be measured. |
| `feed.observe` | 4 | 1 | 2 | 100,000 |  |
| `feed.aggregate` | 5 | 1 | 2 | 100,000 | Two Ed25519 checks, two Observe and one Aggregate must fit one legacy transaction of 1,232 bytes with one signer that is fee payer and rent payer of all three FEED instructions. Computed for a legacy message with the five Aggregate accounts: 1,127 bytes, 1,167 with a compute-unit limit, 1,179 with limit and price. With a separate fee payer 1,223, 1,263 and 1,275: that fits only without compute-budget instructions; such a relay uses a version-0 transaction or separate transactions (an exact repeat of an Observe or Aggregate succeeds without writing). An exact-size assertion per supported payer configuration is required in the publisher tests. |
<!-- END GENERATED: envelopes -->

## 16. Instruction reference

Accounts are listed in instruction order (W writable, S signer). A check that fails ends the instruction with the error in its row; "callee" rows are CPIs whose own error is returned unchanged, "create" rows follow section 4.3; the last column names the CPI contracts of section 17 a row invokes, in order. Effects are written only after every check has passed.

**Flags.** The account tables give the account metas a client passes: the canonical form, and the one every conformance fixture uses. Launch and FEED test a flag themselves only where a check row says so (a signer, the payer's writable flag, the curve's or mint state's writable flag, the writable flag of an account to be created). Every other writable or signer privilege is consumed, if at all, by the runtime or by a callee when the account is written or passed on. So a transaction that passes more privileges than listed behaves the same; one that passes fewer fails, with the runtime's or the callee's error and without committing anything, exactly when its execution path uses a missing privilege, and succeeds otherwise (for example `SettleFees` when nothing has accrued, which makes no CPI).

<!-- BEGIN GENERATED: instructions -->
Account kinds:

| Kind | How the slot is validated |
| --- | --- |
| signer | A signer acting for itself. Validated by its signature where a check row says so. |
| userToken | A token account chosen by the signer. No local check. As a source the Token program checks its mint and that the signer is its owner or delegate; as a destination it need not belong to the signer and is subject to the Token program's ordinary acceptance rules (an initialized, unfrozen account of the mint). The check happens in the Token CPI of the row that uses the slot. |
| burnSource | A share token account the signer redeems or sells from. One local check (901): it is owned by SPL Token, 165 bytes long, and its token owner field (offset 32) is neither the System program nor the incinerator address, because the Token program lets anyone burn from such accounts. Mint and authority (owner or delegate within its allowance) are checked by the Token program in the Burn CPI. |
| payoutToken | The quote token account a payment goes to: checked by the plain-token-account rule of SPEC 4.4; its token owner is the signer's choice. |
| identity | A compiled key: a program id (with the executable flag where a row says so), the DEX (with its layout and bindings where a row says so), the quote mint, a sysvar. |
| pda | Derive the canonical address with find_program_address and compare it. For rewardAuthority after graduation also compare the derived bump to the stored bump. |
| stored | A key compared with a key stored in an account the instruction has already validated: the curve (for previousMarket the previous curve), or the DEX (dexVault in Open, Relaunch and Graduate).  |
| typed | An account recognized by owner program, size and magic, and by a back-reference a row names (the curve by its layout; a record or market feed by its mint; in AssertPosition a Core portfolio, and a Core market by the portfolio's DEX). |
| treasury | A treasury account: SPEC 4.4. |
| callee | No local check. The upstream program that consumes the account refuses a wrong one against its own stored state, on the execution paths that make that CPI (and, for an account only its nested call uses, that nested call); on a path that ends before it, the slot has no effect. |

### Launch

The first data byte is the opcode. The opcode and the number of accounts select the form; a combination that is not listed, an empty instruction or a data length other than the form's fails with InvalidInstructionData.

#### Open (`launch.open`, opcode 0)

Opens the first curve (epoch 0) of a mint. Permissionless. Forms: 11 accounts, 34 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `payer` | W, S | signer | Pays the rent of the created accounts. Gains no right. |
| 1 | `mintState` | W | pda | PDA mintState of the mint. |
| 2 | `curve` | W | pda | PDA curve of (mint, epoch). |
| 3 | `shareMint` | W | pda | PDA shareMint of the curve. |
| 4 | `escrow` | W | pda | PDA escrow of the curve. |
| 5 | `feeEscrow` | W | pda | PDA feeEscrow of the curve. |
| 6 | `quoteMint` | - | identity | QUOTE_MINT. |
| 7 | `tokenProgram` | - | identity | SPL Token. |
| 8 | `systemProgram` | - | identity | System program. |
| 9 | `dex` | - | identity | DEX. Must be initialized for QUOTE_MINT. |
| 10 | `dexVault` | - | stored | The DEX quote token account stored in the DEX. |

Data: `opcode` u8 at 0; `mint` pubkey at 1 (The Mainnet token mint.); `tier` u8 at 33 (Tier id.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 0 with 11 accounts and 34 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | payer is a signer and writable. |  |
| 4 | 901 | tokenProgram is SPL Token and executable; systemProgram is the System program. |  |
| 5 | 901 | quoteMint = QUOTE_MINT, owned by SPL Token, 82 bytes, initialized, 6 decimals. |  |
| 6 | 901 | dex = DEX, owned by the Core program, 136 bytes, magic PDEX; dex.quoteMint = QUOTE_MINT; dex.decimals = 6; dexVault = dex.vaultPda; dexVault is a plain quote token account (SPEC 4.4) whose token owner is dexVault itself. |  |
| 7 | 901 | mint is not all zero and is not FEED_QUOTE_MINT (FEED never accepts an observation of either, so such a curve could never graduate). |  |
| 8 | 920 | tier is a tier id compiled into this build. |  |
| 9 | 901 | mintState is PDA mintState of mint; curve is PDA curve of (mint, 0); shareMint, escrow and feeEscrow are the PDAs of that curve. |  |
| 10 | create | Create mintState (64 bytes, owner Launch) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 11 | create | Create curve (408 bytes, owner Launch) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 12 | create | Create shareMint (82 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 13 | callee | Token InitializeMint2 of shareMint: 6 decimals, mint authority curve, no freeze authority. | `token.initializeMint2` |
| 14 | create | Create escrow (165 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 15 | callee | Token InitializeAccount3 of escrow: mint QUOTE_MINT, token owner curve. | `token.initializeAccount3` |
| 16 | create | Create feeEscrow (165 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 17 | callee | Token InitializeAccount3 of feeEscrow: mint QUOTE_MINT, token owner curve. | `token.initializeAccount3` |

Effects, after every check has passed:

- Mint state: every byte zero, then magic, bump, currentEpoch 0, mint.
- Curve: every byte zero (so feeCarry = 0), then magic, phase 0, bump, tier, epoch 0, mint, shareMint, escrow, feeEscrow, target = TARGET[tier], virtualQuote = 19 x target, virtualShares = 4,000 x target.

#### Relaunch (`launch.relaunch`, opcode 8)

Opens the next curve epoch of a mint after the previous curve has graduated and its market is resolved or closed. Permissionless. Forms: 13 accounts, 34 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `payer` | W, S | signer | Pays the rent of the created accounts. Gains no right. |
| 1 | `mintState` | W | pda | PDA mintState of the mint. |
| 2 | `curve` | W | pda | PDA curve of (mint, epoch). |
| 3 | `shareMint` | W | pda | PDA shareMint of the curve. |
| 4 | `escrow` | W | pda | PDA escrow of the curve. |
| 5 | `feeEscrow` | W | pda | PDA feeEscrow of the curve. |
| 6 | `quoteMint` | - | identity | QUOTE_MINT. |
| 7 | `tokenProgram` | - | identity | SPL Token. |
| 8 | `systemProgram` | - | identity | System program. |
| 9 | `dex` | - | identity | DEX. Must be initialized for QUOTE_MINT. |
| 10 | `dexVault` | - | stored | The DEX quote token account stored in the DEX. |
| 11 | `previousCurve` | - | pda | PDA curve of (mint, mintState.currentEpoch). |
| 12 | `previousMarket` | - | stored | previousCurve.market. |

Data: `opcode` u8 at 0; `mint` pubkey at 1 (The Mainnet token mint.); `tier` u8 at 33 (Tier id.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 8 with 13 accounts and 34 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | payer is a signer and writable. |  |
| 4 | 901 | tokenProgram is SPL Token and executable; systemProgram is the System program. |  |
| 5 | 901 | quoteMint = QUOTE_MINT, owned by SPL Token, 82 bytes, initialized, 6 decimals. |  |
| 6 | 901 | dex = DEX, owned by the Core program, 136 bytes, magic PDEX; dex.quoteMint = QUOTE_MINT; dex.decimals = 6; dexVault = dex.vaultPda; dexVault is a plain quote token account (SPEC 4.4) whose token owner is dexVault itself. |  |
| 7 | 920 | tier is a tier id compiled into this build. |  |
| 8 | 901 | mintState is PDA mintState of mint, writable, owned by Launch, 64 bytes, magic PUMINT01, and mintState.mint = mint. |  |
| 9 | 900 | e < 65,535, where e = mintState.currentEpoch. |  |
| 10 | 901 | previousCurve is PDA curve of (mint, e), owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 11 | 921 | previousCurve.phase = 2 (Graduated). |  |
| 12 | 901 | previousMarket = previousCurve.market. |  |
| 13 | 921 | previousMarket is closed (SPEC 4.5), or it is live and its status byte is 2 (Resolved). |  |
| 14 | 901 | curve is PDA curve of (mint, e + 1); shareMint, escrow and feeEscrow are the PDAs of that curve. |  |
| 15 | create | Create curve (408 bytes, owner Launch) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 16 | create | Create shareMint (82 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 17 | callee | Token InitializeMint2 of shareMint: 6 decimals, mint authority curve, no freeze authority. | `token.initializeMint2` |
| 18 | create | Create escrow (165 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 19 | callee | Token InitializeAccount3 of escrow: mint QUOTE_MINT, token owner curve. | `token.initializeAccount3` |
| 20 | create | Create feeEscrow (165 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 21 | callee | Token InitializeAccount3 of feeEscrow: mint QUOTE_MINT, token owner curve. | `token.initializeAccount3` |

Effects, after every check has passed:

- Mint state: currentEpoch = e + 1.
- Curve: every byte zero (so feeCarry = 0), then magic, phase 0, bump, tier, epoch e + 1, mint, shareMint, escrow, feeEscrow, target = TARGET[tier], virtualQuote = 19 x target, virtualShares = 4,000 x target.

#### Buy (`launch.buy`, opcode 1)

Buys LP shares on an open curve. Forms: 9 accounts, 17 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `buyer` | S | signer | The buyer. |
| 1 | `curve` | W | typed |  |
| 2 | `shareMint` | W | stored | curve.shareMint. |
| 3 | `buyerShares` | W | userToken | Share token account that receives the minted shares. Checked by the Token program only. |
| 4 | `quoteMint` | - | identity | QUOTE_MINT. |
| 5 | `escrow` | W | stored | curve.escrow. |
| 6 | `buyerQuote` | W | userToken | Quote token account of the buyer. Checked by the Token program only. |
| 7 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 8 | `tokenProgram` | - | identity | SPL Token. |

Data: `opcode` u8 at 0; `amount` u64 at 1 (Most quote atoms the buyer pays, fee included.); `minimumShares` u64 at 9 (Least share atoms accepted.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 1 with 9 accounts and 17 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | buyer is a signer. |  |
| 4 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 901 | tokenProgram is SPL Token and executable; shareMint = curve.shareMint; escrow = curve.escrow; feeEscrow = curve.feeEscrow; quoteMint = QUOTE_MINT. |  |
| 6 | 900 | curve.phase = 0 (Open). |  |
| 7 | 900 | curve.reserve < curve.target. |  |
| 8 | 913 | supply > 0 or curve.reserve = 0, where supply is the share mint supply. A reserve without holders is recovered by ResetEmptyCurve, never bought into. |  |
| 9 | 902 | spend > 0, where budget = floor(amount x 10,000 / 10,095) and spend = min(budget, target - reserve). |  |
| 10 | 903 | shares > 0 and shares < virtualShares and shares >= minimumShares, where shares = floor(spend x virtualShares / (virtualQuote + spend)). |  |
| 11 | 902 | spend + fee <= amount, where fee = ceil(spend x 95 / 10,000). |  |
| 12 | 904 | The escrow token balance is at least curve.reserve. |  |
| 13 | callee | Token TransferChecked of spend from buyerQuote to escrow, then of fee from buyerQuote to feeEscrow (authority buyer, 6 decimals); Token MintTo of shares to buyerShares (authority curve). | `token.transferChecked` [amount = spend]; `token.transferChecked` [amount = fee]; `token.mintTo` [amount = shares] |
| 14 | 904 | After the transfers: escrow balance = balance before + spend, feeEscrow balance = balance before + fee, share supply = supply before + shares. |  |
| 15 | 900 | When the purchase made reserve = target and curve.reopened = 0: now >= 0, where now is Clock.unix_timestamp. |  |

Effects, after every check has passed:

- virtualQuote += spend; virtualShares -= shares; reserve += spend.
- When reserve = target and curve.reopened = 0: phase = 1 (Frozen), frozenAt = Clock.unix_timestamp. When curve.reopened = 1 the curve stays Open at the target (buys are refused because the reserve is full, sales work) until Graduate.

#### Sell (`launch.sell`, opcode 3)

Sells LP shares back to an open curve. Forms: 9 accounts, 18 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `seller` | S | signer | The seller. |
| 1 | `curve` | W | typed |  |
| 2 | `shareMint` | W | stored | curve.shareMint. |
| 3 | `sellerShares` | W | burnSource | Share token account the shares are burned from. Checked by the Token program only. |
| 4 | `quoteMint` | - | identity | QUOTE_MINT. |
| 5 | `escrow` | W | stored | curve.escrow. |
| 6 | `sellerQuote` | W | userToken | Quote token account of the seller. Checked by the Token program only. |
| 7 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 8 | `tokenProgram` | - | identity | SPL Token. |

Data: `opcode` u8 at 0; `shares` u64 at 1 (Share atoms to burn.); `minimumQuote` u64 at 9 (Least net quote atoms accepted.); `flags` u8 at 17 (Bit 0: accept a net payout of zero.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 3 with 9 accounts and 18 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | seller is a signer. |  |
| 4 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 901 | tokenProgram is SPL Token and executable; shareMint = curve.shareMint; escrow = curve.escrow; feeEscrow = curve.feeEscrow; quoteMint = QUOTE_MINT. |  |
| 6 | 901 | sellerShares is owned by SPL Token and 165 bytes long, and its token owner field is neither the System program nor the incinerator address (the Token program lets anyone burn from such accounts; a burn there entitles nobody to a payment). |  |
| 7 | 900 | curve.phase = 0 (Open). |  |
| 8 | 902 | shares > 0 and shares <= supply. |  |
| 9 | 904 | output <= reserve and output <= virtualQuote, where output = reserve when shares = supply, else floor(shares x virtualQuote / (virtualShares + shares)). |  |
| 10 | 902 | flags <= 1. |  |
| 11 | 911 | net > 0 or flags bit 0 is set, where fee = 0 when output = 0, else min(ceil(output x 95 / 10,000), output - 1), and net = output - fee. |  |
| 12 | 903 | net >= minimumQuote. |  |
| 13 | 904 | The escrow token balance is at least curve.reserve. |  |
| 14 | callee | Token Burn of shares from sellerShares (authority seller); when net > 0, TransferChecked of net from escrow to sellerQuote; when fee > 0, TransferChecked of fee from escrow to feeEscrow (authority curve, 6 decimals). | `token.burn` [amount = shares]; `token.transferChecked` [amount = net] (when net > 0); `token.transferChecked` [amount = fee] (when fee > 0) |
| 15 | 904 | After the transfers: escrow balance = balance before - output and share supply = supply before - shares. |  |

Effects, after every check has passed:

- reserve -= output; virtualQuote -= output; virtualShares += shares.

#### Reopen (`launch.reopen`, opcode 5)

Reopens a frozen curve 600 s after the freeze. Permissionless; moves no funds. Forms: 1 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `curve` | W | typed |  |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 5 with 1 account and 1 data byte. |  |
| 2 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 3 | 900 | curve.phase = 1 (Frozen). |  |
| 4 | 909 | now >= curve.frozenAt and now - curve.frozenAt >= 600, where now is Clock.unix_timestamp. |  |

Effects, after every check has passed:

- phase = 0 (Open); reopened = 1; frozenAt = 0.

#### Graduate (`launch.graduate`, opcode 6)

Migrates a curve at its target into a new market of the unmodified upstream Core, Matcher and Oracle Adapter, with the reserve as the capital of a Core portfolio the curve owns. One instruction. Permissionless. Forms: 20 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `payer` | W, S | signer | Pays the rent of the five created accounts. Gains no right. |
| 1 | `curve` | W | typed |  |
| 2 | `systemProgram` | - | identity | System program. |
| 3 | `tokenProgram` | - | identity | SPL Token. |
| 4 | `coreProgram` | - | identity | CORE_PROGRAM. |
| 5 | `adapterProgram` | - | identity | ADAPTER_PROGRAM. |
| 6 | `matcherProgram` | - | identity | MATCHER_PROGRAM. |
| 7 | `quoteMint` | - | identity | QUOTE_MINT. |
| 8 | `escrow` | W | stored | curve.escrow. |
| 9 | `shareMint` | - | stored | curve.shareMint. |
| 10 | `dex` | W | identity | DEX. |
| 11 | `dexVault` | W | stored | The DEX quote token account stored in the DEX. |
| 12 | `market` | W | pda | PDA market of the curve. |
| 13 | `oracleAuthority` | - | pda | PDA oracleAuthority of adapterState under the Adapter program. |
| 14 | `adapterState` | W | pda | PDA adapterState of the curve. |
| 15 | `portfolio` | W | pda | PDA portfolio of the curve. |
| 16 | `matcherCtx` | W | pda | PDA matcherCtx of the curve. |
| 17 | `releaseEscrow` | W | pda | PDA releaseEscrow of the curve. |
| 18 | `marketFeed` | - | typed | A FEED market feed of curve.mint. |
| 19 | `feeEscrow` | W | stored | curve.feeEscrow. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 6 with 20 accounts and 1 data byte. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | payer is a signer and writable. |  |
| 4 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 900 | curve.phase is 0 or 1 and curve.reserve = curve.target. |  |
| 6 | 901 | systemProgram is the System program; tokenProgram is SPL Token and executable; coreProgram, adapterProgram and matcherProgram are the compiled ids and executable; quoteMint = QUOTE_MINT; escrow = curve.escrow; shareMint = curve.shareMint; feeEscrow = curve.feeEscrow. |  |
| 7 | 901 | dex = DEX, owned by the Core program, 136 bytes, magic PDEX; dex.quoteMint = QUOTE_MINT; dex.decimals = 6; dexVault = dex.vaultPda; dexVault is a plain quote token account (SPEC 4.4) whose token owner is dexVault itself. |  |
| 8 | 913 | The share mint supply is greater than 0. |  |
| 9 | 905 | marketFeed is owned by FEED and is 240 bytes long. |  |
| 10 | 905 | marketFeed.discriminator = 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6. |  |
| 11 | 905 | marketFeed.feedId = curve.mint. |  |
| 12 | 905 | 0 < price <= MAX_PRICE, where price = marketFeed.price. |  |
| 13 | 914 | GRADUATE_MIN_PRICE <= price <= GRADUATE_MAX_PRICE. |  |
| 14 | 905 | marketFeed.conf <= floor(price x 500 / 10,000) (the Adapter and Matcher confidence bounds, both 500 bps). |  |
| 15 | 906 | Fresh time: now >= 0; publishTime >= 0; when publishTime > now, publishTime - now <= 30, otherwise now - publishTime <= 60; and postedSlot <= slot. now is Clock.unix_timestamp, slot is Clock.slot, publishTime and postedSlot are the market feed's. |  |
| 16 | 906 | Fresh signature: signedSlot <= slot and slot - signedSlot <= 150, for the market feed's signedSlot. |  |
| 17 | 915 | fillQuantity > 0, where depth = marketFeed.depthA + marketFeed.depthB, riskBase = min(target, floor(depth x 15 / 100)), inventoryNotional = floor(riskBase / 15), oiNotional = floor(riskBase x 4 / 45), fillNotional = floor(riskBase / 90), and each quantity = floor(notional x 1,000,000 / price). |  |
| 18 | 915 | oiQuantity <= 10,000,000,000,000 (UPSTREAM_MAX_OI). No cap is ever clamped. |  |
| 19 | 915 | ceil(oiQuantity x price / 1,000,000) <= 100,000,000,000,000 (MAX_GRADUATION_OI_NOTIONAL). |  |
| 20 | 901 | oracleAuthority is PDA oracleAuthority of adapterState under adapterProgram; market, adapterState, portfolio, matcherCtx and releaseEscrow are the PDAs of the curve. |  |
| 21 | create | Create market (464 bytes, owner Core) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 22 | create | Create adapterState (312 bytes, owner Adapter) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 23 | create | Create portfolio (976 bytes, owner Core) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 24 | create | Create matcherCtx (1,856 bytes, owner Matcher) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 25 | create | Create releaseEscrow (165 bytes, owner SPL Token) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 26 | callee | Token InitializeAccount3 of releaseEscrow: mint QUOTE_MINT, token owner curve. | `token.initializeAccount3` |
| 27 | callee | Core CreateMarket (cpi core.createMarket) with initial price = price and maxOi = oiQuantity. | `core.createMarket` |
| 28 | 904 | The feeEscrow token balance is at least bufferSeed = floor(target x 80 / 10,000). |  |
| 29 | callee | Core DepositBuffer of bufferSeed from feeEscrow (cpi core.depositBuffer). | `core.depositBuffer` [amount = bufferSeed] |
| 30 | callee | Adapter InitAdapter (cpi adapter.initAdapter). | `adapter.initAdapter` |
| 31 | callee | Core InitPortfolio with the curve as owner (cpi core.initPortfolio). | `core.initPortfolio` |
| 32 | 904 | funds >= target, where funds is the escrow token balance. |  |
| 33 | callee | Core DepositCollateral of funds from escrow into the portfolio (authority curve; cpi core.depositCollateral). | `core.depositCollateral` [amount = funds] |
| 34 | callee | Matcher InitOracleAmm with maxInvQty = inventoryQuantity and maxFillQty = fillQuantity (cpi matcher.initOracleAmm). | `matcher.initOracleAmm` |
| 35 | callee | Core SetPortfolioMatcher binding matcherCtx to the portfolio (owner curve; cpi core.setPortfolioMatcher). | `core.setPortfolioMatcher` |
| 36 | 904 | The escrow token balance is 0; portfolio.capital = funds; portfolio.owner = the curve key; portfolio.matcherCtx = the key of matcherCtx; market.buffer >= bufferSeed; market.rewardRecipient = the reward authority address. |  |

Phases:

| Phase | Name | Steps | CPI contracts | On failure |
| --- | --- | --- | --- | --- |
| 1 | Curve and bindings | Checks 1 to 8. | - | Nothing was written. |
| 2 | Evidence and terms | Checks 9 to 19. A pure function of (curve.target, marketFeed, Clock): price, depth, lotExp and the three quantity caps. | - | Nothing was written. |
| 3 | Addresses | Check 20. Also derives the bumps of the PDAs that sign later and the key and bump of PDA rewardAuthority. | - | Nothing was written. |
| 4 | Create accounts | Checks 21 to 26. | `system.transfer`, `system.allocate`, `system.assign`, `token.initializeAccount3` | The transaction is rolled back. |
| 5 | Create the market | Check 27. | `core.createMarket` | The callee's error is returned; rolled back. |
| 6 | Fund the bad-debt buffer | Checks 28 to 29. | `core.depositBuffer` | 904 or the callee's error; rolled back. |
| 7 | Bind the oracle adapter | Check 30. | `adapter.initAdapter` | The callee's error is returned; rolled back. |
| 8 | Create the pool portfolio | Check 31. | `core.initPortfolio` | The callee's error is returned; rolled back. |
| 9 | Deposit the reserve | Checks 32 to 33. The whole escrow balance is deposited, including quote sent to the escrow outside Buy. | `core.depositCollateral` | 904 or the callee's error; rolled back. |
| 10 | Create the matcher | Check 34. | `matcher.initOracleAmm` | The callee's error is returned; rolled back. |
| 11 | Bind the matcher | Check 35. | `core.setPortfolioMatcher` | The callee's error is returned; rolled back. |
| 12 | Postconditions and commit | Check 36. Then the effects. | - | 904; rolled back. |

Effects, after every check has passed:

- phase = 2 (Graduated); frozenAt = 0; graduatedAt = Clock.unix_timestamp; reserve = 0; lotExp = marketFeed.lotExp; rewardBump; market, portfolio, matcherCtx, releaseEscrow, marketFeed (keys); lockedShares = 0, lockEpoch = 0; marketId; migrationPrice = price; migrationDepth = depth; bufferSeed. virtualQuote and virtualShares keep their last values.

#### SettleFees (`launch.settleFees`, opcode 9)

Claims the market's accrued reward, deposits the pool's part into the pool portfolio and leaves the treasury's part in the fee escrow. Permissionless. Deposit, Redeem, SettleLocked and RecoverOrphan do the same as their first step. Forms: 10 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `curve` | W | typed |  |
| 1 | `market` | W | stored | curve.market. |
| 2 | `portfolio` | W | stored | curve.portfolio. |
| 3 | `rewardAuthority` | - | pda | PDA rewardAuthority of the curve. |
| 4 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 5 | `dex` | W | identity | DEX. |
| 6 | `dexVault` | W | callee | The DEX quote token account. Checked by Core. |
| 7 | `quoteMint` | - | identity | QUOTE_MINT. |
| 8 | `tokenProgram` | - | identity | SPL Token. |
| 9 | `coreProgram` | - | identity | CORE_PROGRAM. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 9 with 10 accounts and 1 data byte. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 4 | 900 | curve.phase = 2 (Graduated). |  |
| 5 | 901 | market = curve.market; portfolio = curve.portfolio; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable. |  |
| 6 | 901 | portfolio is owned by the Core program, 976 bytes, magic PFLO, and portfolio.owner = the curve key. |  |
| 7 | callee | When the market is live (SPEC 4.5) and accrued > 0, where accrued = market.rewardAccrued: Core ClaimReward of accrued to feeEscrow (cpi core.claimReward). Otherwise accrued counts as 0 below. | `core.claimReward` [amount = accrued] (when the market is live and accrued > 0) |
| 8 | callee | When lpPart > 0, where lpPart = 0 and carry = curve.feeCarry when accrued = 0 or the market status byte is 2 (Resolved); else, in exact arithmetic, total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000: Core DepositCollateral of lpPart from feeEscrow into the portfolio (authority curve; cpi core.depositCollateral). | `core.depositCollateral` [amount = lpPart] (when lpPart > 0) |
| 9 | 904 | After these CPIs: feeEscrow balance = balance before + accrued - lpPart; portfolio.capital = capital before + lpPart; and, when a claim was made, market.rewardAccrued = 0. |  |

Effects, after every check has passed:

- curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).

#### Sweep (`launch.sweep`, opcode 10)

Moves the treasury's money in the fee escrow to a treasury account: before graduation the curve fees above the buffer seed, afterwards the whole balance (the treasury's part of settled trading fees). Permissionless. Forms: 5 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `curve` | - | typed |  |
| 1 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 2 | `quoteMint` | - | identity | QUOTE_MINT. |
| 3 | `treasury` | W | treasury | A treasury account. |
| 4 | `tokenProgram` | - | identity | SPL Token. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 10 with 5 accounts and 1 data byte. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | 901 | curve is owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 4 | 901 | tokenProgram is SPL Token and executable; quoteMint = QUOTE_MINT; feeEscrow = curve.feeEscrow. |  |
| 5 | 901 | treasury is a treasury account (SPEC 4.4). |  |
| 6 | callee | When amount > 0: Token TransferChecked of amount from feeEscrow to treasury (authority curve, 6 decimals). After graduation amount = balance; before, amount = balance - min(balance, floor(target x 80 / 10,000)). When amount = 0 the instruction ends here with success. | `token.transferChecked` [amount = amount] (when amount > 0) |
| 7 | 904 | After the transfer: feeEscrow balance = balance before - amount. |  |

Effects, after every check has passed:

- No field of the curve changes.

#### ResetEmptyCurve (`launch.resetEmptyCurve`, opcode 11)

On a curve that has not graduated and has no share outstanding: sends what is left in the escrow and in the fee escrow to a treasury account, returns the curve to its initial state and sets its tier. Permissionless. Forms: 7 accounts, 2 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `curve` | W | typed |  |
| 1 | `shareMint` | - | stored | curve.shareMint. |
| 2 | `escrow` | W | stored | curve.escrow. |
| 3 | `quoteMint` | - | identity | QUOTE_MINT. |
| 4 | `treasury` | W | treasury | A treasury account. |
| 5 | `tokenProgram` | - | identity | SPL Token. |
| 6 | `feeEscrow` | W | stored | curve.feeEscrow. |

Data: `opcode` u8 at 0; `tier` u8 at 1 (Tier id of the reset curve.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 11 with 7 accounts and 2 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 4 | 901 | tokenProgram is SPL Token and executable; quoteMint = QUOTE_MINT; shareMint = curve.shareMint; escrow = curve.escrow; feeEscrow = curve.feeEscrow. |  |
| 5 | 900 | curve.phase is 0 or 1. |  |
| 6 | 919 | The share mint supply is 0. |  |
| 7 | 920 | tier is a tier id compiled into this build. |  |
| 8 | 901 | treasury is a treasury account (SPEC 4.4). |  |
| 9 | callee | When the escrow balance is greater than 0: Token TransferChecked of the whole balance from escrow to treasury (authority curve, 6 decimals). | `token.transferChecked` [amount = the escrow balance] (when the escrow balance is greater than 0) |
| 10 | callee | When the feeEscrow balance is greater than 0: Token TransferChecked of the whole balance from feeEscrow to treasury (authority curve, 6 decimals). With no share outstanding the curve fees collected so far are the treasury's, the buffer seed included: later purchases collect the seed again. | `token.transferChecked` [amount = the feeEscrow balance] (when the feeEscrow balance is greater than 0) |
| 11 | 904 | After the transfers the escrow balance and the feeEscrow balance are 0. |  |

Effects, after every check has passed:

- tier = tier; target = TARGET[tier]; virtualQuote = 19 x target; virtualShares = 4,000 x target; reserve = 0; phase = 0 (Open); reopened = 0; frozenAt = 0.

#### Deposit (`launch.deposit`, opcode 12)

Adds quote to the pool of a graduated curve and mints LP shares at the current value per share. Anyone may deposit. Only while the market is Active, after fees are settled and with no profit pending. Forms: 15 accounts, 17 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `depositor` | S | signer | Pays the quote. |
| 1 | `curve` | W | typed |  |
| 2 | `shareMint` | W | stored | curve.shareMint. |
| 3 | `market` | W | stored | curve.market. |
| 4 | `portfolio` | W | stored | curve.portfolio: the Core portfolio that holds the pool, owned by the curve. |
| 5 | `marketFeed` | - | stored | curve.marketFeed. |
| 6 | `rewardAuthority` | - | pda | PDA rewardAuthority of the curve: the market's rewardRecipient. |
| 7 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 8 | `dex` | W | identity | DEX. |
| 9 | `dexVault` | W | callee | The DEX quote token account. Checked by Core. |
| 10 | `quoteMint` | - | identity | QUOTE_MINT. |
| 11 | `tokenProgram` | - | identity | SPL Token. |
| 12 | `coreProgram` | - | identity | CORE_PROGRAM. |
| 13 | `depositorQuote` | W | userToken | Quote token account the deposit is taken from. Checked by the Token program in Core's transfer. |
| 14 | `depositorShares` | W | userToken | Share token account that receives the minted shares. Checked by the Token program only. |

Data: `opcode` u8 at 0; `amount` u64 at 1 (Most quote atoms the depositor pays.); `minimumShares` u64 at 9 (Least share atoms accepted.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 12 with 15 accounts and 17 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | depositor is a signer. |  |
| 4 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 900 | curve.phase = 2 (Graduated). |  |
| 6 | 901 | shareMint = curve.shareMint; market = curve.market; portfolio = curve.portfolio; marketFeed = curve.marketFeed; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable. |  |
| 7 | 901 | portfolio is owned by the Core program, 976 bytes, magic PFLO, and portfolio.owner = the curve key. |  |
| 8 | 900 | The market is live (SPEC 4.5) and its status byte is 0 (Active). |  |
| 9 | callee | When the market is live (SPEC 4.5) and accrued > 0, where accrued = market.rewardAccrued: Core ClaimReward of accrued to feeEscrow (cpi core.claimReward). Otherwise accrued counts as 0 below. | `core.claimReward` [amount = accrued] (when the market is live and accrued > 0) |
| 10 | callee | When lpPart > 0, where lpPart = 0 and carry = curve.feeCarry when accrued = 0 or the market status byte is 2 (Resolved); else, in exact arithmetic, total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000: Core DepositCollateral of lpPart from feeEscrow into the portfolio (authority curve; cpi core.depositCollateral). | `core.depositCollateral` [amount = lpPart] (when lpPart > 0) |
| 11 | 904 | After these CPIs: feeEscrow balance = balance before + accrued - lpPart; portfolio.capital = capital before + lpPart; and, when a claim was made, market.rewardAccrued = 0. |  |
| 12 | callee | When the market is live (SPEC 4.5), its status byte is 2 (Resolved) and the portfolio has a leg slot with active != 0 and marketId = curve.marketId: Core ClaimResolved for the portfolio (cpi core.claimResolved). Otherwise no CPI. | `core.claimResolved` (when the market is live and Resolved and the portfolio has the leg slot) |
| 13 | 901 | When the portfolio has a leg slot with active != 0 and side != 0: the market is live (SPEC 4.5), market.dex = DEX and its status byte is 0, 1 or 2. |  |
| 14 | 922 | Every leg slot of the portfolio with active != 0 and side != 0 has market = curve.market, lastRefreshSlot = Clock.slot, bankruptMark = 0, entryK = market.kLong (side 1) or market.kShort (side 2), when market.lastOracleSlot = Clock.slot also postOracle = 1, lockedMm >= cachedMm, cachedMm = margin(market.mmBps) and cachedIm = margin(market.imBps), where margin is the upstream margin formula of SPEC 10.2 on the market's current mark, open interest and raw totals. |  |
| 15 | 905 | When the market is live with status byte 0 (Active) and the portfolio has a leg slot with active != 0 and side != 0: marketFeed is owned by FEED, 240 bytes, discriminator 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6, feedId = curve.mint; 0 < price <= MAX_PRICE, where price = marketFeed.price; and marketFeed.conf <= floor(price x 500 / 10,000). |  |
| 16 | 906 | Under the same condition: now >= 0; publishTime >= 0; when publishTime > now, publishTime - now <= 30, otherwise now - publishTime <= 60; and postedSlot <= Clock.slot; for the market feed's publishTime and postedSlot. |  |
| 17 | 927 | Under the same condition: market.markPrice = price. |  |
| 18 | 927 | When the portfolio has a leg slot with active != 0 and side != 0: market.lastOracleSlot = Clock.slot (the oracle was updated in this slot). |  |
| 19 | 912 | residual = 0, with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q. |  |
| 20 | 928 | E > 0 and T > 0. |  |
| 21 | 902 | amount > 0. |  |
| 22 | 903 | minted > 0 and minted >= minimumShares, where minted = floor(amount x T / E). |  |
| 23 | ArithmeticOverflow | T + minted <= 18,446,744,073,709,551,615: the pool shares of both classes together stay within 64 bits. |  |
| 24 | callee | Core DepositCollateral of cost from depositorQuote into the portfolio (authority depositor; cpi core.depositCollateral), where cost = ceil(minted x E / T), which is at most amount: the depositor pays for the shares minted and not for the rounding; Token MintTo of minted share atoms to depositorShares (authority curve). | `core.depositCollateral` [amount = cost]; `token.mintTo` [amount = minted] |
| 25 | 904 | After the CPIs: portfolio.capital = F + cost and share mint supply = A + minted. |  |

Effects, after every check has passed:

- curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).

#### Redeem (`launch.redeem`, opcode 7)

Redeems LP shares pro rata: the holder is paid its part of what the pool can pay now, and the rest of the shares become a lock lot of the holder, which keeps its part of gains and losses and is paid, together with all other lots of the lock epoch and in exact proportion, when the pool is flat and the epoch is settled. Forms: 17 accounts, 22 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `holder` | W, S | signer | The share holder (the owner of holderShares or a delegate within its allowance). Owns the locked position and pays its rent when it is created. |
| 1 | `curve` | W | typed |  |
| 2 | `shareMint` | W | stored | curve.shareMint. |
| 3 | `market` | W | stored | curve.market. |
| 4 | `portfolio` | W | stored | curve.portfolio: the Core portfolio that holds the pool, owned by the curve. |
| 5 | `marketFeed` | - | stored | curve.marketFeed. |
| 6 | `rewardAuthority` | - | pda | PDA rewardAuthority of the curve: the market's rewardRecipient. |
| 7 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 8 | `dex` | W | identity | DEX. |
| 9 | `dexVault` | W | callee | The DEX quote token account. Checked by Core. |
| 10 | `quoteMint` | - | identity | QUOTE_MINT. |
| 11 | `tokenProgram` | - | identity | SPL Token. |
| 12 | `coreProgram` | - | identity | CORE_PROGRAM. |
| 13 | `holderShares` | W | burnSource | Share token account the shares are burned from. |
| 14 | `lockLot` | W | pda | PDA lockLot of (curve, holder, curve.lockEpoch, lot). Created when the redemption locks something; not read otherwise. |
| 15 | `holderQuote` | W | payoutToken | Quote token account that receives the payment: a plain quote token account (SPEC 4.4) of any token owner. |
| 16 | `systemProgram` | - | identity | System program. |

Data: `opcode` u8 at 0; `shares` u64 at 1 (Share atoms to redeem.); `minimumQuote` u64 at 9 (Least quote atoms accepted now.); `flags` u8 at 17 (Bit 0: accept a payment of zero. Bit 1: forfeit the part of the pool's pending profit.); `lot` u32 at 18 (Number the holder chooses for the lock lot of this redemption; any number not used by this holder in the current lock epoch.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 7 with 17 accounts and 22 data bytes. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | holder is a signer and writable. |  |
| 4 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 900 | curve.phase = 2 (Graduated). |  |
| 6 | 901 | shareMint = curve.shareMint; market = curve.market; portfolio = curve.portfolio; marketFeed = curve.marketFeed; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable. |  |
| 7 | 901 | portfolio is owned by the Core program, 976 bytes, magic PFLO, and portfolio.owner = the curve key. |  |
| 8 | 901 | holderQuote is a plain quote token account (SPEC 4.4); systemProgram is the System program. |  |
| 9 | 901 | holderShares is owned by SPL Token and 165 bytes long, and its token owner field is neither the System program nor the incinerator address (the Token program lets anyone burn from such accounts; a burn there entitles nobody to a payment). |  |
| 10 | 902 | flags <= 3. |  |
| 11 | callee | When the market is live (SPEC 4.5) and accrued > 0, where accrued = market.rewardAccrued: Core ClaimReward of accrued to feeEscrow (cpi core.claimReward). Otherwise accrued counts as 0 below. | `core.claimReward` [amount = accrued] (when the market is live and accrued > 0) |
| 12 | callee | When lpPart > 0, where lpPart = 0 and carry = curve.feeCarry when accrued = 0 or the market status byte is 2 (Resolved); else, in exact arithmetic, total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000: Core DepositCollateral of lpPart from feeEscrow into the portfolio (authority curve; cpi core.depositCollateral). | `core.depositCollateral` [amount = lpPart] (when lpPart > 0) |
| 13 | 904 | After these CPIs: feeEscrow balance = balance before + accrued - lpPart; portfolio.capital = capital before + lpPart; and, when a claim was made, market.rewardAccrued = 0. |  |
| 14 | callee | When the market is live (SPEC 4.5), its status byte is 2 (Resolved) and the portfolio has a leg slot with active != 0 and marketId = curve.marketId: Core ClaimResolved for the portfolio (cpi core.claimResolved). Otherwise no CPI. | `core.claimResolved` (when the market is live and Resolved and the portfolio has the leg slot) |
| 15 | 901 | When the portfolio has a leg slot with active != 0 and side != 0: the market is live (SPEC 4.5), market.dex = DEX and its status byte is 0, 1 or 2. |  |
| 16 | 922 | Every leg slot of the portfolio with active != 0 and side != 0 has market = curve.market, lastRefreshSlot = Clock.slot, bankruptMark = 0, entryK = market.kLong (side 1) or market.kShort (side 2), when market.lastOracleSlot = Clock.slot also postOracle = 1, lockedMm >= cachedMm, cachedMm = margin(market.mmBps) and cachedIm = margin(market.imBps), where margin is the upstream margin formula of SPEC 10.2 on the market's current mark, open interest and raw totals. |  |
| 17 | 905 | When the market is live with status byte 0 (Active) and the portfolio has a leg slot with active != 0 and side != 0: marketFeed is owned by FEED, 240 bytes, discriminator 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6, feedId = curve.mint; 0 < price <= MAX_PRICE, where price = marketFeed.price; and marketFeed.conf <= floor(price x 500 / 10,000). |  |
| 18 | 906 | Under the same condition: now >= 0; publishTime >= 0; when publishTime > now, publishTime - now <= 30, otherwise now - publishTime <= 60; and postedSlot <= Clock.slot; for the market feed's publishTime and postedSlot. |  |
| 19 | 927 | Under the same condition: market.markPrice = price. |  |
| 20 | 902 | shares > 0 and shares <= A, with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q. |  |
| 21 | 911 | pay > 0 or flags bit 0 is set, where, in exact arithmetic (the products exceed 64 bits; SPEC 10.4): num = 0 when reserve x T <= L x E, else reserve x T - L x E; den = A x E; lock = 0 when num = 0, lock = shares when num >= den, else ceil(shares x num / den); pay = floor((shares - lock) x E / T). |  |
| 22 | 912 | forfeit = 0 or flags bit 1 is set, where forfeit = floor((shares - lock) x residual / T): the pool shares that leave give up less than one atom of pending profit; the shares that become locked keep their part. |  |
| 23 | 903 | pay >= minimumQuote. |  |
| 24 | 900 | When lock > 0: curve.lockEpoch < 18,446,744,073,709,551,615 (the last epoch number is never used for a lock, so a settlement can always count on). |  |
| 25 | 901 | When lock > 0: lockLot is PDA lockLot of (curve, holder, curve.lockEpoch, lot). |  |
| 26 | 930 | When lock > 0: lockLot has no data (the holder has not used this lot number in this lock epoch). |  |
| 27 | ArithmeticOverflow | When lock > 0: curve.lockedShares + lock <= 18,446,744,073,709,551,615. |  |
| 28 | create | When lock > 0: create lockLot (104 bytes, owner Launch) by the procedure of SPEC 4.3. | Only when lock > 0: `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |
| 29 | callee | Token Burn of shares from holderShares (authority holder); when pay > 0, Core WithdrawCollateral of pay to holderQuote (owner curve; cpi core.withdrawCollateral), with seven accounts when the portfolio has no leg with a position and with the market as eighth account when it has one. | `token.burn` [amount = shares]; `core.withdrawCollateral`, 7 accounts [amount = pay] (when pay > 0 and the portfolio has no leg slot with active != 0 and side != 0); `core.withdrawCollateral`, 8 accounts [amount = pay] (when pay > 0 and the portfolio has a leg slot with active != 0 and side != 0) |
| 30 | 904 | After the CPIs: share mint supply = A - shares; portfolio.capital = F - pay; holderQuote balance = balance before + pay. |  |

Effects, after every check has passed:

- curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).
- When lock > 0. Lot: every byte zero, then magic, bump, lot, epoch = curve.lockEpoch, curve, holder, start = curve.lockedShares (before this redemption), shares = lock, collected = 0. Curve: lockedShares += lock.

#### SettleLocked (`launch.settleLocked`, opcode 13)

Settles the current lock epoch once the pool is flat: withdraws the value of all locked shares from the pool into the curve's release escrow in one payment, records the epoch's share total and quote total, and starts the next epoch. Permissionless. Every lot of the epoch is then paid its exact part by CollectLocked. Forms: 16 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `payer` | W, S | signer | Pays the rent of the epoch record. Gains no right. |
| 1 | `curve` | W | typed |  |
| 2 | `shareMint` | W | stored | curve.shareMint. |
| 3 | `market` | W | stored | curve.market. |
| 4 | `portfolio` | W | stored | curve.portfolio: the Core portfolio that holds the pool, owned by the curve. |
| 5 | `marketFeed` | - | stored | curve.marketFeed. |
| 6 | `rewardAuthority` | - | pda | PDA rewardAuthority of the curve: the market's rewardRecipient. |
| 7 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 8 | `dex` | W | identity | DEX. |
| 9 | `dexVault` | W | callee | The DEX quote token account. Checked by Core. |
| 10 | `quoteMint` | - | identity | QUOTE_MINT. |
| 11 | `tokenProgram` | - | identity | SPL Token. |
| 12 | `coreProgram` | - | identity | CORE_PROGRAM. |
| 13 | `releaseEscrow` | W | stored | curve.releaseEscrow. |
| 14 | `lockEpochEnd` | W | pda | PDA lockEpochEnd of (curve, curve.lockEpoch). |
| 15 | `systemProgram` | - | identity | System program. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 13 with 16 accounts and 1 data byte. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | payer is a signer and writable. |  |
| 4 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 900 | curve.phase = 2 (Graduated). |  |
| 6 | 901 | shareMint = curve.shareMint; market = curve.market; portfolio = curve.portfolio; marketFeed = curve.marketFeed; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable. |  |
| 7 | 901 | portfolio is owned by the Core program, 976 bytes, magic PFLO, and portfolio.owner = the curve key. |  |
| 8 | 901 | releaseEscrow = curve.releaseEscrow; systemProgram is the System program; lockEpochEnd is PDA lockEpochEnd of (curve, curve.lockEpoch) and has no data. |  |
| 9 | callee | When the market is live (SPEC 4.5) and accrued > 0, where accrued = market.rewardAccrued: Core ClaimReward of accrued to feeEscrow (cpi core.claimReward). Otherwise accrued counts as 0 below. | `core.claimReward` [amount = accrued] (when the market is live and accrued > 0) |
| 10 | callee | When lpPart > 0, where lpPart = 0 and carry = curve.feeCarry when accrued = 0 or the market status byte is 2 (Resolved); else, in exact arithmetic, total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000: Core DepositCollateral of lpPart from feeEscrow into the portfolio (authority curve; cpi core.depositCollateral). | `core.depositCollateral` [amount = lpPart] (when lpPart > 0) |
| 11 | 904 | After these CPIs: feeEscrow balance = balance before + accrued - lpPart; portfolio.capital = capital before + lpPart; and, when a claim was made, market.rewardAccrued = 0. |  |
| 12 | callee | When the market is live (SPEC 4.5), its status byte is 2 (Resolved) and the portfolio has a leg slot with active != 0 and marketId = curve.marketId: Core ClaimResolved for the portfolio (cpi core.claimResolved). Otherwise no CPI. | `core.claimResolved` (when the market is live and Resolved and the portfolio has the leg slot) |
| 13 | 901 | When the portfolio has a leg slot with active != 0 and side != 0: the market is live (SPEC 4.5), market.dex = DEX and its status byte is 0, 1 or 2. |  |
| 14 | 922 | Every leg slot of the portfolio with active != 0 and side != 0 has market = curve.market, lastRefreshSlot = Clock.slot, bankruptMark = 0, entryK = market.kLong (side 1) or market.kShort (side 2), when market.lastOracleSlot = Clock.slot also postOracle = 1, lockedMm >= cachedMm, cachedMm = margin(market.mmBps) and cachedIm = margin(market.imBps), where margin is the upstream margin formula of SPEC 10.2 on the market's current mark, open interest and raw totals. |  |
| 15 | 905 | When the market is live with status byte 0 (Active) and the portfolio has a leg slot with active != 0 and side != 0: marketFeed is owned by FEED, 240 bytes, discriminator 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6, feedId = curve.mint; 0 < price <= MAX_PRICE, where price = marketFeed.price; and marketFeed.conf <= floor(price x 500 / 10,000). |  |
| 16 | 906 | Under the same condition: now >= 0; publishTime >= 0; when publishTime > now, publishTime - now <= 30, otherwise now - publishTime <= 60; and postedSlot <= Clock.slot; for the market feed's publishTime and postedSlot. |  |
| 17 | 927 | Under the same condition: market.markPrice = price. |  |
| 18 | 929 | L > 0, I = 0 and F = E, with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q: the pool holds locked shares and is flat (no initial margin and no locked margin, so the reserve is 0). |  |
| 19 | 912 | residual = 0: no profit of the pool is pending (in a Resolved market it was claimed by the check above). |  |
| 20 | callee | When pay > 0, where pay = floor(L x E / T): Core WithdrawCollateral of pay to releaseEscrow (owner curve; cpi core.withdrawCollateral), with seven accounts when the portfolio has no leg with a position and with the market as eighth account when it has one. | `core.withdrawCollateral`, 7 accounts [amount = pay] (when pay > 0 and the portfolio has no leg slot with active != 0 and side != 0); `core.withdrawCollateral`, 8 accounts [amount = pay] (when pay > 0 and the portfolio has a leg slot with active != 0 and side != 0) |
| 21 | 904 | After the CPI: portfolio.capital = F - pay and releaseEscrow balance = balance before + pay. |  |
| 22 | create | Create lockEpochEnd (32 bytes, owner Launch) by the procedure of SPEC 4.3. | `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |

Effects, after every check has passed:

- curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).
- lockEpochEnd: every byte zero, then magic, epoch = curve.lockEpoch, shares = L, quote = pay. Curve: lockedShares = 0; lockEpoch += 1.

#### CollectLocked (`launch.collectLocked`, opcode 14)

Pays one lock lot of a settled epoch its exact part of the epoch's quote, from the curve's release escrow to an account the holder names. Possible in every state of the curve and the market after the settlement. Forms: 8 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `holder` | S | signer | lot.holder. |
| 1 | `curve` | - | typed |  |
| 2 | `lockLot` | W | pda | A lock lot of this curve and holder. |
| 3 | `lockEpochEnd` | - | pda | PDA lockEpochEnd of (curve, lot.epoch). |
| 4 | `releaseEscrow` | W | stored | curve.releaseEscrow. |
| 5 | `holderQuote` | W | userToken | Quote token account that is paid. Checked by the Token program only. |
| 6 | `quoteMint` | - | identity | QUOTE_MINT. |
| 7 | `tokenProgram` | - | identity | SPL Token. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 14 with 8 accounts and 1 data byte. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | MissingRequiredSignature | holder is a signer. |  |
| 4 | 901 | curve is owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 5 | 901 | lockLot is writable, owned by Launch, 104 bytes, magic PULOT001, with lot.curve = the curve and lot.holder = holder, and it is PDA lockLot of (curve, holder, lot.epoch, lot.lot); releaseEscrow = curve.releaseEscrow; quoteMint = QUOTE_MINT; tokenProgram is SPL Token and executable. |  |
| 6 | 930 | lot.collected = 0. |  |
| 7 | 901 | lockEpochEnd is PDA lockEpochEnd of (curve, lot.epoch). |  |
| 8 | 929 | lockEpochEnd has data (the epoch is settled): it is owned by Launch, 32 bytes, magic PULEND01, and its epoch field = lot.epoch. |  |
| 9 | 904 | a + lot.shares <= U, where a = lot.start and U = lockEpochEnd.shares. |  |
| 10 | callee | When due > 0, where, with P = lockEpochEnd.quote and b = a + lot.shares, in exact arithmetic (the products are below 2^128): due = floor(P x b / U) - floor(P x a / U): Token TransferChecked of due from releaseEscrow to holderQuote (authority curve, 6 decimals). | `token.transferChecked` [amount = due] (when due > 0) |
| 11 | 904 | After the transfer: releaseEscrow balance = balance before - due. |  |

Effects, after every check has passed:

- lot.collected = 1. No field of the curve changes.

#### RecoverOrphan (`launch.recoverOrphan`, opcode 15)

After graduation, when no share is outstanding and no locked share is left in the pool: pays what the pool portfolio can pay now to a treasury account. Permissionless; repeatable as capital is released. Forms: 13 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `curve` | W | typed |  |
| 1 | `shareMint` | W | stored | curve.shareMint. |
| 2 | `market` | W | stored | curve.market. |
| 3 | `portfolio` | W | stored | curve.portfolio: the Core portfolio that holds the pool, owned by the curve. |
| 4 | `marketFeed` | - | stored | curve.marketFeed. |
| 5 | `rewardAuthority` | - | pda | PDA rewardAuthority of the curve: the market's rewardRecipient. |
| 6 | `feeEscrow` | W | stored | curve.feeEscrow. |
| 7 | `dex` | W | identity | DEX. |
| 8 | `dexVault` | W | callee | The DEX quote token account. Checked by Core. |
| 9 | `quoteMint` | - | identity | QUOTE_MINT. |
| 10 | `tokenProgram` | - | identity | SPL Token. |
| 11 | `coreProgram` | - | identity | CORE_PROGRAM. |
| 12 | `treasury` | W | treasury | A treasury account. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 15 with 13 accounts and 1 data byte. |  |
| 2 | 901 | No account appears twice in the account list. |  |
| 3 | 901 | curve is writable, owned by Launch, 408 bytes, magic PUCURVE3. |  |
| 4 | 900 | curve.phase = 2 (Graduated). |  |
| 5 | 901 | shareMint = curve.shareMint; market = curve.market; portfolio = curve.portfolio; marketFeed = curve.marketFeed; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable. |  |
| 6 | 901 | portfolio is owned by the Core program, 976 bytes, magic PFLO, and portfolio.owner = the curve key. |  |
| 7 | 901 | treasury is a treasury account (SPEC 4.4). |  |
| 8 | callee | When the market is live (SPEC 4.5) and accrued > 0, where accrued = market.rewardAccrued: Core ClaimReward of accrued to feeEscrow (cpi core.claimReward). Otherwise accrued counts as 0 below. | `core.claimReward` [amount = accrued] (when the market is live and accrued > 0) |
| 9 | callee | When lpPart > 0, where lpPart = 0 and carry = curve.feeCarry when accrued = 0 or the market status byte is 2 (Resolved); else, in exact arithmetic, total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000: Core DepositCollateral of lpPart from feeEscrow into the portfolio (authority curve; cpi core.depositCollateral). | `core.depositCollateral` [amount = lpPart] (when lpPart > 0) |
| 10 | 904 | After these CPIs: feeEscrow balance = balance before + accrued - lpPart; portfolio.capital = capital before + lpPart; and, when a claim was made, market.rewardAccrued = 0. |  |
| 11 | callee | When the market is live (SPEC 4.5), its status byte is 2 (Resolved) and the portfolio has a leg slot with active != 0 and marketId = curve.marketId: Core ClaimResolved for the portfolio (cpi core.claimResolved). Otherwise no CPI. | `core.claimResolved` (when the market is live and Resolved and the portfolio has the leg slot) |
| 12 | 901 | When the portfolio has a leg slot with active != 0 and side != 0: the market is live (SPEC 4.5), market.dex = DEX and its status byte is 0, 1 or 2. |  |
| 13 | 922 | Every leg slot of the portfolio with active != 0 and side != 0 has market = curve.market, lastRefreshSlot = Clock.slot, bankruptMark = 0, entryK = market.kLong (side 1) or market.kShort (side 2), when market.lastOracleSlot = Clock.slot also postOracle = 1, lockedMm >= cachedMm, cachedMm = margin(market.mmBps) and cachedIm = margin(market.imBps), where margin is the upstream margin formula of SPEC 10.2 on the market's current mark, open interest and raw totals. |  |
| 14 | 905 | When the market is live with status byte 0 (Active) and the portfolio has a leg slot with active != 0 and side != 0: marketFeed is owned by FEED, 240 bytes, discriminator 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6, feedId = curve.mint; 0 < price <= MAX_PRICE, where price = marketFeed.price; and marketFeed.conf <= floor(price x 500 / 10,000). |  |
| 15 | 906 | Under the same condition: now >= 0; publishTime >= 0; when publishTime > now, publishTime - now <= 30, otherwise now - publishTime <= 60; and postedSlot <= Clock.slot; for the market feed's publishTime and postedSlot. |  |
| 16 | 927 | Under the same condition: market.markPrice = price. |  |
| 17 | 919 | T = 0, with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q. |  |
| 18 | 911 | pay > 0, where pay = Q. |  |
| 19 | callee | Core WithdrawCollateral of pay to treasury (owner curve; cpi core.withdrawCollateral). | `core.withdrawCollateral`, 7 accounts [amount = pay] (when pay > 0 and the portfolio has no leg slot with active != 0 and side != 0); `core.withdrawCollateral`, 8 accounts [amount = pay] (when pay > 0 and the portfolio has a leg slot with active != 0 and side != 0) |
| 20 | 904 | After the CPI: portfolio.capital = F - pay and treasury balance = balance before + pay. |  |

Effects, after every check has passed:

- curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).

#### AssertPosition (`launch.assertPosition`, opcode 17)

Fails unless a Core portfolio holds exactly the stated position in a market. Permissionless; reads only; no signer, no CPI, no effect. A wallet-first transaction ends with it, so that it leaves the position at exactly the expected side and quantity or changes nothing but the network fee (SPEC 9.3). Forms: 2 accounts, 10 data bytes.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `portfolio` | - | typed | The Core portfolio asserted. |
| 1 | `market` | - | typed | The Core market asserted. |

Data: `opcode` u8 at 0; `expectedSide` u8 at 1 (0 flat, 1 long, 2 short (Core's values).); `expectedRawBasis` u64 at 2 (Expected raw basis of the leg, Core quantity atoms; 0 exactly when expectedSide = 0.).

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | InvalidInstructionData | Opcode 17 with 2 accounts and 10 data bytes. |  |
| 2 | 902 | expectedSide <= 2; expectedRawBasis = 0 when expectedSide = 0, and expectedRawBasis > 0 otherwise. |  |
| 3 | 901 | portfolio is owned by the Core program, 976 bytes, magic PFLO. |  |
| 4 | 901 | market is owned by the Core program, 464 bytes, magic MKTP; market.dex = portfolio.dex. |  |
| 5 | 901 | Among the eight leg slots of the portfolio (all eight are examined; legCount and slot order are not used) at most one has active != 0 and its market field equal to the key of market. That slot, if any, is the leg. |  |
| 6 | 926 | When expectedSide = 0: there is no leg, or the leg has side = 0 and rawBasis = 0 (its posPnl may be above 0). The instruction ends here. |  |
| 7 | 925 | When expectedSide != 0: market.oiLong = market.rawBasisLong and market.oiShort = market.rawBasisShort. |  |
| 8 | 926 | When expectedSide != 0: there is a leg, leg.side = expectedSide and leg.rawBasis = expectedRawBasis. |  |

Effects, after every check has passed:

- None. The instruction writes no account and makes no CPI.

### FEED

The instruction data is exactly one byte, the opcode. The opcode and the number of accounts select the instruction; anything else fails with 1000.

#### Observe (`feed.observe`, opcode 0)

Writes one signed observation into the record of its pool. Anyone may relay it. Forms: 4 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `payer` | W, S | signer | Pays the rent when the record is created. |
| 1 | `record` | W | pda | PDA record of (venue, mint, pool) of the message. |
| 2 | `instructionsSysvar` | - | identity | The Instructions sysvar. |
| 3 | `systemProgram` | - | identity | System program. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | 1000 | Exactly 1 data byte; opcode 0 with 4 accounts. |  |
| 2 | 1001 | No account appears twice in the account list. |  |
| 3 | 1001 | payer is a signer and writable; record is writable; systemProgram is the System program. |  |
| 4 | 1002 | instructionsSysvar is the Instructions sysvar. |  |
| 5 | 1003 | The instruction immediately before this one in the transaction is a canonical one-signature Ed25519 check of a 256-byte message (SPEC 7.2). |  |
| 6 | 1004 | The public key of that check is PUBLISHER_0. |  |
| 7 | 1005 | message.domain = "PERPUP_FEED_OBS2"; message.genesis = GENESIS_HASH; message.program = this program. |  |
| 8 | 1020 | message.signer = 0 and the 24 reserved bytes are zero. |  |
| 9 | 1006 | message.quoteDecimals = 6; message.mint is not all zero and is not FEED_QUOTE_MINT. |  |
| 10 | 1007 | message.venue and message.peerVenue are registered venue ids and differ; message.pool and message.peerPool are not all zero and differ. |  |
| 11 | 1019 | LOT_EXP_MIN <= message.lotExp <= LOT_EXP_MAX. |  |
| 12 | 1009 | MIN_PRICE <= message.price <= MAX_PRICE. |  |
| 13 | 1015 | message.conf <= floor(message.price x 500 / 10,000). |  |
| 14 | 1018 | message.depth <= MAX_DEPTH. |  |
| 15 | 1010 | The message is fresh: signedSlot <= slot and slot - signedSlot <= 150; now >= 0; obsTime >= 0; when obsTime > now, obsTime - now <= 30, otherwise now - obsTime <= 60. now is Clock.unix_timestamp, slot is Clock.slot. |  |
| 16 | 1008 | record is PDA record of (message.venue, message.mint, message.pool). |  |
| 17 | 1008 | When the record has data: it is owned by this program, 192 bytes, magic PUEVID03, and record.mint, record.pool and record.venue equal the message's. |  |
| 18 | 1006 | When the record has data: record.baseDecimals = message.baseDecimals. |  |
| 19 | 1011 | When the record has data and does not already hold this observation: message.obsTime > record.obsTime, message.obsSlot >= record.obsSlot and message.signedSlot >= record.signedSlot. The record already holds this observation when its peerPool, peerVenue, lotExp, price, conf, depth, obsSlot, obsTime and signedSlot all equal the message's; then the instruction ends here with success and writes nothing. |  |
| 20 | create | When the record has no data: create it (192 bytes, owner this program) by the procedure of SPEC 4.3. | Only when the record has no data: `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |

Effects, after every check has passed:

- On creation: every byte zero, then magic, mint, pool, venue, baseDecimals, quoteDecimals, bump.
- Always: peerPool, peerVenue, lotExp, price, conf, depth, obsSlot, obsTime, signedSlot from the message; signerMask = 1.

#### Aggregate (`feed.aggregate`, opcode 1)

Writes the market feed of a mint and lot scale from the two records of one signed round. Permissionless. Forms: 5 accounts, 1 data byte.

| # | Account | Flags | Kind | Meaning |
| --- | --- | --- | --- | --- |
| 0 | `payer` | W, S | signer | Pays the rent when the market feed is created. |
| 1 | `marketFeed` | W | pda | PDA marketFeed of (mint, lotExp). |
| 2 | `recordA` | - | typed | A record. |
| 3 | `recordB` | - | typed | The record of the peer pool. |
| 4 | `systemProgram` | - | identity | System program. |

Data: `opcode` u8 at 0.

Checks, in order:

| # | Error | Rule | CPI contracts |
| --- | --- | --- | --- |
| 1 | 1000 | Exactly 1 data byte; opcode 1 with 5 accounts. |  |
| 2 | 1001 | No account appears twice in the account list. |  |
| 3 | 1001 | payer is a signer and writable; marketFeed is writable; systemProgram is the System program. |  |
| 4 | 1008 | recordA and recordB are owned by this program, 192 bytes, magic PUEVID03. |  |
| 5 | 1008 | recordA.mint = recordB.mint. |  |
| 6 | 1012 | recordA.venue != recordB.venue. |  |
| 7 | 1014 | recordA.pool != recordB.pool. |  |
| 8 | 1006 | recordA.baseDecimals = recordB.baseDecimals and recordA.quoteDecimals = recordB.quoteDecimals. |  |
| 9 | 1017 | Same round: recordA.obsSlot = recordB.obsSlot, recordA.obsTime = recordB.obsTime, recordA.lotExp = recordB.lotExp, recordA.peerPool = recordB.pool, recordA.peerVenue = recordB.venue, recordB.peerPool = recordA.pool, recordB.peerVenue = recordA.venue. |  |
| 10 | 1010 | Both records are fresh: signedSlot <= slot and slot - signedSlot <= 150; now >= 0; obsTime >= 0; when obsTime > now, obsTime - now <= 30, otherwise now - obsTime <= 60. |  |
| 11 | 1013 | hi - lo <= floor(lo x 100 / 10,000), where lo and hi are the smaller and larger of the two prices. |  |
| 12 | 1008 | marketFeed is PDA marketFeed of (mint, recordA.lotExp). When it has data: owned by this program, 240 bytes, discriminator 0xCDF47E9D6323F122. |  |
| 13 | 1015 | conf <= floor(price x 500 / 10,000), where price = lo + floor((hi - lo) / 2) and conf = max(confA, confB) + ((hi - lo) - floor((hi - lo) / 2)). |  |
| 14 | 1011 | When the market feed has data and is not already this aggregate: recordA.obsTime > marketFeed.publishTime and recordA.obsSlot >= marketFeed.obsSlot. It is already this aggregate when its recordA and recordB are these two records in either order and its publishTime = recordA.obsTime; then the instruction ends here with success and writes nothing. |  |
| 15 | create | When the market feed has no data: create it (240 bytes, owner this program) by the procedure of SPEC 4.3. | Only when the market feed has no data: `system.transfer` (when the target holds less than the rent-exempt minimum); `system.allocate`; `system.assign` |

Effects, after every check has passed:

- On creation: every byte zero, then discriminator, writeAuthority = this program, verificationLevel = 1, feedId = mint, exponent = -6, lotExp, bump.
- On every changing write: prevPublishTime = the old publishTime (0 on creation); price; conf; emaPrice = price; emaConf = conf; publishTime = recordA.obsTime; postedSlot = slot; recordA and recordB (keys, in the order passed); obsSlot; signedSlot = the smaller of the two; depthA; depthB; venueA; venueB.
<!-- END GENERATED: instructions -->

## 17. CPI contracts

One contract per call into another program. A build may make exactly these calls, with these accounts in this order, these privileges, this data and these signer seeds.

The contracts are in [CPI.md](CPI.md), generated from `spec/cpi.json` like the tables of this document; that file is part of the normative specification.

## 18. Error codes

<!-- BEGIN GENERATED: errors -->
### Launch

| Code | Name | Meaning |
| --- | --- | --- |
| 900 | `badState` | The curve, mint state or market is in the wrong state for this instruction; or the cluster time is negative where a Buy would store it as the freeze time. |
| 901 | `badAccount` | An account is not the one the curve, the generation or the instruction requires (key, owner, size, magic, token mint, token owner, token shape, program, non-canonical PDA, duplicate, missing writable flag). |
| 902 | `badAmount` | An amount is zero or larger than allowed, the fee and spend exceed the amount sent, an unknown flag value, or an expected side and quantity that do not go together. |
| 903 | `slippage` | The result is below the caller's minimum, or a deposit would mint no share. |
| 904 | `badAccounting` | A token balance, a mint supply or an upstream account field is not the expected one after a transfer or CPI, an escrow does not cover what the curve records, or a lot extends beyond its settled share total. |
| 905 | `badEvidence` | The market feed is not a FEED account of this mint in the expected layout, or its price or confidence is out of bounds. |
| 906 | `staleEvidence` | The market feed is not fresh: its publish time is negative, too old or too far ahead of the cluster time, the cluster time is negative, its posted slot lies ahead, or its signed cluster slot lies ahead or is too old. |
| 909 | `tooEarly` | Reopen before 600 seconds of cluster time have passed since the freeze. |
| 911 | `dust` | The payment rounds to zero or nothing is due; in Redeem set flag bit 0 to redeem for nothing on purpose. |
| 912 | `residualPending` | The pool portfolio holds pending profit: a deposit and a settlement of the lock epoch are refused until it is realized (nobody can override that); a redemption that would give up at least one atom of it is refused unless flag bit 1 is set. |
| 913 | `noHolders` | No share is outstanding where holders are required: Graduate with a supply of zero, or Buy into a reserve without holders. |
| 914 | `priceOutOfWindow` | The market feed price is outside the migration window. |
| 915 | `capOutOfBounds` | A quantity cap derived from the tier, the signed depth and the price is zero or above an upstream limit. |
| 919 | `holdersExist` | Shares are outstanding or locked shares are left in the pool; the instruction requires both to be zero. |
| 920 | `badTier` | Unknown tier id, or a tier not compiled into this build. |
| 921 | `notResolved` | The previous curve has not graduated or its market is neither resolved nor closed. |
| 922 | `staleLeg` | A leg of the pool portfolio was not refreshed in this slot after the latest oracle step, carries a bankruptcy mark, does not match the market's current index, has less margin locked than cached, has cached margins other than the formula on the market's current state, or belongs to another market. |
| 925 | `reducedMarket` | AssertPosition with a non-flat expectation: a side of the market has open interest different from its raw total (reduced by ADL), so a raw basis does not state a quantity. |
| 926 | `positionMismatch` | AssertPosition: the portfolio's position in the market is not the expected side and raw basis. |
| 927 | `spotMismatch` | The pool holds a position and the market's mark does not equal the market feed price, or (Deposit) the oracle was not updated in this slot. |
| 928 | `emptyPool` | A deposit into a pool with zero equity or without shares. |
| 929 | `notSettleable` | SettleLocked: no locked shares, or the pool is not flat. CollectLocked: the lot's lock epoch is not settled yet. |
| 930 | `lotUsed` | Redeem: the holder already used this lot number in the current lock epoch. CollectLocked: the lot was collected. |

Built-in program errors also returned: `InvalidInstructionData`, `MissingRequiredSignature`, `ArithmeticOverflow`.

Codes 907 and 908 of the previous generation (venue and agreement checks of the two records in Launch) are not used: FEED alone enforces those rules. Codes 910, 916, 917, 918, 923 and 924 belonged to drafts of this generation that used the upstream Vault and an exit notice; they are not used.

### FEED

| Code | Name | Meaning |
| --- | --- | --- |
| 1000 | `badInstruction` | Unknown opcode, wrong account count or wrong data length. |
| 1001 | `badAccounts` | A duplicate account, a missing signer or writable flag, a wrong System program, or an unexpected rent exemption threshold. |
| 1002 | `badSysvar` | The Instructions sysvar account is not the real one. |
| 1003 | `noSignature` | The previous instruction is not a canonical one-signature Ed25519 check of a 256-byte message. |
| 1004 | `badPublisher` | Signed by a key other than the compiled publisher. |
| 1005 | `badDomain` | Domain tag, genesis hash or program id differ. |
| 1006 | `badPair` | Quote decimals differ, the base mint is zero or the quote mint, or base decimals differ from the record or the peer. |
| 1007 | `badVenue` | A venue is not registered, the two venues are equal, or a pool is zero or equal to its peer. |
| 1008 | `badRecord` | A record or market feed address, owner, size, magic, mint, pool or venue does not match. |
| 1009 | `badPrice` | The price is below MIN_PRICE or above MAX_PRICE. |
| 1010 | `stale` | The signed cluster slot or the observation time is out of bounds. |
| 1011 | `replayed` | Neither the stored observation or aggregate itself nor newer: Observe requires a strictly greater time and a source slot and signing slot that are not smaller; Aggregate a strictly greater time and a source slot that is not smaller. |
| 1012 | `sameVenue` | Both records come from the same venue. |
| 1013 | `disagree` | The two venue prices differ by more than the agreement band. |
| 1014 | `samePool` | Both records name one pool. |
| 1015 | `wideConfidence` | A confidence is above 5 % of its price. |
| 1017 | `notSameRound` | The two records are not the pair the publisher signed for one Mainnet slot and time with one lot exponent. |
| 1018 | `badDepth` | The signed depth is above MAX_DEPTH. |
| 1019 | `badLot` | The lot exponent is out of range. |
| 1020 | `badReserved` | The signer index is not 0 or a reserved byte is set. |

Built-in program errors also returned: `ArithmeticOverflow`.

Code 1016 belonged to a draft with a halt by exit notice; it is not used.
<!-- END GENERATED: errors -->

## 19. Guarantees

Numbered guarantees with their intended evidence. Levels: **model** (a Lean theorem about an abstract transition system), **source definition** (about a pure definition the program source uses), **source semantics** (about a handler as written in the source: a successful run implies a guard or effect), **test** (an executable test on built programs, or the validator of this specification), **conformance fixture** (a frozen input with its expected committed output or error). No level covers the compiled executables beyond what tests and fixtures run, the upstream programs, or the runtime. Nothing below is established yet.

<!-- BEGIN GENERATED: guarantees -->
**G-001. The curve escrow covers the reserve.** For every curve that has not graduated, after every instruction: tokenBalance(escrow) >= curve.reserve, and curve.virtualQuote = 19 x curve.target + curve.reserve.

- Instructions: `launch.open`, `launch.relaunch`, `launch.buy`, `launch.sell`, `launch.resetEmptyCurve`.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): model; source semantics; test; conformance fixture.

**G-002. Buy arithmetic.** A successful Buy with input amount moves exactly spend to the escrow and fee to the fee escrow and mints exactly shares, where spend = min(floor(amount x 10,000 / 10,095), target - reserve), fee = ceil(spend x 95 / 10,000), shares = floor(spend x vShares / (vQuote + spend)); spend + fee <= amount; shares >= minimumShares; reserve never exceeds target.

- Instructions: `launch.buy`.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; conformance fixture.

**G-003. Sell arithmetic and last-holder sweep.** A successful Sell of s shares burns s, takes output from the escrow and pays net = output - fee to the seller and fee to the fee escrow, where output = reserve when s = supply and floor(s x vQuote / (vShares + s)) otherwise, fee = 0 when output = 0 and min(ceil(output x 95 / 10,000), output - 1) otherwise; net >= minimumQuote; net > 0 unless flag bit 0 is set. After the sale of the whole supply the reserve is 0.

- Instructions: `launch.sell`.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; conformance fixture.

**G-004. A round trip on the curve returns no more than was paid.** For a curve whose share supply changes only through Buy and Sell: a Buy that pays spend + fee followed immediately by a Sell of exactly the shares it minted returns net <= spend. With external burns of other holders' shares in between, the bound does not hold for the last holder (the sweep pays the whole reserve); that case is stated, not excluded.

- Instructions: `launch.buy`, `launch.sell`.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; test.

**G-005. Every tier has the same price path.** For every compiled tier with target T: virtualQuote_0 = 19 x T and virtualShares_0 = 4,000 x T, so the initial marginal price vQuote / vShares is 19 / 4,000 for every tier. A single purchase of the whole target on a fresh curve mints exactly 200 x T share atoms and leaves vQuote = 20 x T, vShares = 3,800 x T: the marginal price has then risen by the factor (20 / 19)^2 for every tier. When a fresh curve reaches its target through n purchases with no sale and no reset in between, the floor in the share formula gives the buyers no more shares than the exact amount: the total minted is at most 200 x T and at least 200 x T - n.

- Instructions: `launch.open`, `launch.relaunch`, `launch.resetEmptyCurve`, `launch.buy`.
- Answers: scale: fixed virtual reserves.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; test; conformance fixture.

**G-006. A curve at its target holds the buffer seed in its fee escrow.** For every curve that has not graduated, after every instruction: tokenBalance(feeEscrow) >= min(seed, floor(reserve x 95 / 10,000)) with seed = floor(target x 80 / 10,000). At reserve = target the right side is seed.

- Instructions: `launch.buy`, `launch.sell`, `launch.sweep`, `launch.resetEmptyCurve`, `launch.graduate`.
- Answers: F-N-1.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): model; test.

**G-007. Every market starts with a funded bad-debt buffer and a real minimum margin.** After a successful Graduate: market.buffer >= floor(target x 80 / 10,000), market.bufferAuth = 0, market.minMm = 10,000. Consequently (an upstream rule, outside the evidence listed here) a market leaves Active through an uncovered shortfall only after shortfalls of at least the buffer in total have been charged, or through upstream's independent ADL floor rule.

- Instructions: `launch.graduate`.
- Answers: F-N-1; F-L-5; A3-P-02.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test; conformance fixture. Rests on upstream behaviour listed there.

**G-008. Every stored price lets the mark move.** Every price p in a record or market feed satisfies 10,000 <= p <= 10^12. Hence floor(p x 37 / 10,000) >= 37 and floor(p x 100 / 10,000) >= 100: a market with open interest whose mark differs from an accepted feed price moves by at least min(37, |feed - mark|) units per accepted oracle update (Core accepts one per slot).

- Instructions: `feed.observe`, `feed.aggregate`.
- Answers: F-H-1; A2-H2.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test; conformance fixture. Rests on upstream behaviour listed there.

**G-009. A market is created only where its first quotes are usable.** A successful Graduate implies 10^7 <= price <= 999,999,999 and conf <= floor(price x 500 / 10,000). For every price in [10,000, 10^12 / 2] and every confidence the feed can carry, with mark = feed, the Matcher's opening ask and bid computed from the compiled terms lie inside the band mark +- floor(mark x 1,667 / 10,000) that Core hands it.

- Instructions: `launch.graduate`.
- Answers: A2-M1; C-20; F-H-1.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test. Rests on upstream behaviour listed there.

**G-010. Caps follow the tier and the signed depth and are never clamped.** A successful Graduate creates the market with maxOi = floor(N_oi x 10^6 / price) and the matcher with maxInvQty = floor(N_inv x 10^6 / price), maxFillQty = floor(N_fill x 10^6 / price), where R = min(target, floor(depth x 15 / 100)), N_inv = floor(R / 15), N_oi = floor(4 x R / 45), N_fill = floor(R / 90), depth = depthA + depthB of the market feed; and 0 < maxFillQty <= maxInvQty <= maxOi <= 10^13 and ceil(maxOi x price / 10^6) <= 10^14. For the compiled tiers and the migration window, ceil(maxOi x p / 10^6) < 10^17 for every later price p up to 10^12, so no accepted price makes Core refuse an oracle update for exceeding its market notional limit. The caps are entry caps in quantity at the migration price; they are not a bound on an LP's loss.

- Instructions: `launch.graduate`.
- Answers: F-H-2; scale: caps.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test; conformance fixture.

**G-011. No arithmetic overflows silently.** Every formula of Launch and FEED yields the mathematical floor or ceiling of its exact value, or ends the instruction with ArithmeticOverflow and changes nothing; no result is ever truncated or wrapped. For every compiled tier (target T0 <= 10^12), every price P in [10,000, 10^12] (and in [10^7, 10^9) where a formula is used at graduation), every signed depth up to 10^17 per pool, every pool equity E that fits 64 bits (direct Core deposits are not bounded, so no smaller ceiling is assumed) and share supplies up to 2^64 - 1, none of the following overflows on a reachable state: Buy (budget <= amount; spend <= T0; shares <= virtualShares <= 4,000 x T0; fee <= spend); Sell (output <= virtualQuote <= 20 x T0); market terms (riskBase <= T0; each notional n <= T0; each quantity floor(n x 10^6 / P) <= n / 10; ceil(oiQuantity x P / 10^6) <= n_oi); pool pricing (5 x I is formed only when I <= floor(E / 5); reserve <= E; reserve x T, L x E and A x E are products of two 64-bit values, below 2^128; the lock ceil(shares x num / den) is evaluated exactly, its intermediate product is below 2^192, so a 256-bit intermediate suffices, and its result is at most shares; a payment floor(x x E / T) with x <= T is at most E; the fee split total = accrued x 8,000 + carry is below 2^78; forfeit = floor(x x residual / T) is at most residual, a 64-bit value). Deposit: minted = floor(amount x T / E) fails with ArithmeticOverflow when it does not fit 64 bits, and the instruction fails with ArithmeticOverflow when T + minted would exceed 2^64 - 1; so T = A + L never overflows in a later instruction (Redeem and SettleLocked lower T, nothing else mints); the locked shares of an epoch are a checked 64-bit sum; a lot's part floor(P x b / U) - floor(P x a / U) has products below 2^128 and is at most P; the lock epoch is a 64-bit counter whose largest value is never used for a lock, so the increment at settlement cannot overflow. At the share price of a fresh pool, 200 share atoms per quote atom, the limit is a pool of about 9 x 10^16 atoms.

- Instructions: `launch.buy`, `launch.sell`, `launch.graduate`, `launch.deposit`, `launch.redeem`, `launch.settleLocked`, `launch.collectLocked`, `launch.recoverOrphan`, `launch.settleFees`, `launch.sweep`, `feed.observe`, `feed.aggregate`.
- Answers: scale: numeric range.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; test. Rests on upstream behaviour listed there.

**G-012. Trading fees are settled before anyone enters or leaves the pool.** Every successful Deposit, Redeem, SettleLocked and RecoverOrphan first claims the whole market reward (when the market is live and the reward is above 0), deposits the pool's part of it into the pool portfolio unless the market is Resolved (80 %: floor((accrued x 8,000 + carry) / 10,000), with the remainder carried in the curve to the next settlement, so the totals each side receives do not depend on how the reward is partitioned into settlements), and leaves the rest in the fee escrow for the treasury; the shares it mints or burns are priced after that. SettleFees does the same alone. Hence no share is minted or burned by Launch against a pool value that lacks trading fees already accrued in Core (a transfer of share tokens settles nothing and changes no price; a burn outside Launch settles nothing and raises the value of the shares that remain), and the sequence Deposit(X), SettleFees, Redeem of the shares minted, with nothing else in between and no reserve in the way, returns at most X. The spread never leaves the pool: Core moves it between portfolios inside the trade. In a Resolved market the whole reward (which then also holds the unused buffer and the swept pool remainder) stays with the treasury, including trading fees nobody settled before resolution; anyone may settle first and anyone may resolve first, so the split of the last unsettled fees depends on that order. Clients should prefer atomic settlement before resolution and preserve direct resolution if settlement cannot run.

- Instructions: `launch.settleFees`, `launch.deposit`, `launch.redeem`, `launch.settleLocked`, `launch.recoverOrphan`, `launch.sweep`.
- Answers: F-M-1; A3 reward classification; F-I-3; fee split decision.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test; conformance fixture. Rests on upstream behaviour listed there.

**G-013. Pool arithmetic, rounded against the party that acts.** With the pool values of SPEC 10.1 (A, L, T = A + L, E, F, I, Q, reserve = E - Q): a successful Redeem of s shares burns s shares, records lock pool shares as a lock lot of the holder, one for one, and pays pay quote atoms, where num = max(0, reserve x T - L x E), den = A x E, lock = 0 when num = 0, s when num >= den, and ceil(s x num / den) otherwise, all exact, and pay = floor((s - lock) x E / T). A successful SettleLocked retires all L locked pool shares at once and withdraws floor(L x E / T) for them. A successful Deposit mints minted = floor(amount x T / E) shares and takes cost = ceil(minted x E / T) <= amount quote atoms. In each, the value per pool share of the shares not involved does not fall, whenever shares remain: (E - pay) x T >= E x (T - (s - lock)) for a Redeem, (E - P) x T >= E x (T - L) for a SettleLocked with P = floor(L x E / T), and (E + cost) x T >= E x (T + minted) for a Deposit. A deposit followed by a redemption of the shares minted, with no other change of the pool between them, pays at most the cost. A depositor pays less than one quote atom more than the value of the shares it receives. A failed instruction burns, mints and pays nothing.

- Instructions: `launch.deposit`, `launch.redeem`, `launch.settleLocked`.
- Answers: no dilution.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test; conformance fixture.

**G-014. No whole atom of pending profit is given up silently, and none is sold to a depositor.** A successful Redeem without flag bit 1 implies floor(x x residual / T) = 0 at its residual check, where x = s - lock is the number of pool shares that leave (the shares that become locked keep their part) and residual the sum of posPnl over the pool portfolio's active leg slots: the shares that leave give up less than one atom of booked pending profit to the shares that stay. The statement is about the amount booked as pending; what that profit later pays is not known at the time. A successful SettleLocked implies residual = 0: the lock epoch is never settled while any profit of the pool is pending, so no locked holder gives up pending profit without its own signature, and splitting cannot get around it because an epoch is settled once. A successful Deposit implies residual = 0: a depositor never buys shares at a price that leaves pending profit out. In a Resolved market the Core ClaimResolved of the pool portfolio precedes these checks whenever the portfolio still has its leg slot.

- Instructions: `launch.deposit`, `launch.redeem`, `launch.settleLocked`.
- Answers: A2-H1; C-18; release with pending profit.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test. Rests on upstream behaviour listed there.

**G-015. Equity is what Core holds for the pool, and only Launch can take it out.** The pool of a curve is one Core portfolio whose stored owner is the curve address. Core withdraws collateral from a portfolio to a chosen account only on its owner's signature (trading losses, fees and liquidation debit a portfolio under Core's own rules, as for every portfolio), and only three Launch instructions sign for the curve towards Core WithdrawCollateral: Redeem, for exactly pay atoms to the account the signer names, against shares burned in the same instruction; SettleLocked, once per lock epoch, for exactly the value of all locked shares, into the curve's own release escrow, from which only CollectLocked pays, each lot its part on its holder's signature; and RecoverOrphan, to an account whose token owner is the compiled treasury owner, while no share and no locked share exists. The matcher binding of the portfolio is written once, in Graduate, and no instruction signs for a change. Anyone can add collateral to the portfolio directly through Core; such an amount raises E for all shares and gives its sender no claim.

- Instructions: `launch.graduate`, `launch.redeem`, `launch.settleLocked`, `launch.collectLocked`, `launch.recoverOrphan`.
- Answers: own vault role; donations.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test. Rests on upstream behaviour listed there.

**G-016. No reserve migrates without holders.** A successful Graduate implies share supply > 0 at its supply check (error 913). A successful Buy implies supply > 0 or reserve = 0 before the purchase.

- Instructions: `launch.graduate`, `launch.buy`.
- Answers: A2-M3.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test.

**G-017. No quote is left where no instruction can move it.** For every curve: (a) not graduated and supply = 0: ResetEmptyCurve moves the whole escrow balance to a treasury account (quote sent to the escrow outside Buy is allocated to nobody before graduation: Graduate deposits it for the holders, a reset sends it to the treasury); (b) the fee escrow above the buffer seed, and all of it after graduation: Sweep; the whole fee escrow of a curve without shares before graduation: ResetEmptyCurve; (c) graduated with no share outstanding and no locked share left in the pool (all were redeemed and the lock epoch settled, or burned outside Launch): RecoverOrphan pays what the pool can pay at that moment to a treasury account, again whenever more is released; the pool's capital then has no other owner. Each is permissionless; (a) and (b) need only a treasury account, which anyone can create; (c) is conditional like every pricing instruction: with an open pool position it needs the leg refreshed and, in an Active market, the mark at a fresh feed, and it pays only when Q is above 0, so it can wait. Not covered: lamports, share tokens in a token account nobody can sign for and lock lots whose holder never collects (their part stays in the release escrow and is never paid), quote sent to a release escrow from outside, and a quote amount sent directly to the curve's escrow after graduation (no instruction moves it; the escrow is not an account anyone has a reason to pay).

- Instructions: `launch.resetEmptyCurve`, `launch.sweep`, `launch.recoverOrphan`.
- Answers: A2-M3; A2-L5; C-19; stranded treasury fees.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test.

**G-018. One record per pool.** An Observe of a message for (venue v, mint m, pool p) writes observation data only into the account at PDA record(v, m, p) (creating it debits the payer for rent). Observations of another pool never change it, and a pool that appears later gets its own record. A message equal in every stored field to the record's content that passes every earlier check (signature, domain, bounds, freshness) succeeds and writes nothing; a stale one fails with 1010 like any other; any other message must be strictly newer in time and not older in source slot or signing slot.

- Instructions: `feed.observe`.
- Answers: F-M-3.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test; conformance fixture.

**G-019. A market feed is the aggregate of one pair the publisher formed.** Every changing write of a market feed is derived from two records A and B with A.mint = B.mint, A.venue != B.venue, A.pool != B.pool, A.obsSlot = B.obsSlot, A.obsTime = B.obsTime, A.lotExp = B.lotExp, A.peerPool = B.pool, B.peerPool = A.pool, both fresh, prices within 100 bps of the lower one; price = lo + floor((hi - lo) / 2), conf = max(confA, confB) + ceil((hi - lo) / 2) <= floor(price x 500 / 10,000), so [price - conf, price + conf] contains both venue prices. Since each record holds exactly what the publisher key signed, only a pair the publisher named in both messages can be aggregated. Each message names its peer's pool and venue, not its peer's numbers: that the two numeric contents were issued as one round rests on the publisher never signing two different messages for one (pool, source slot, time), a rule of the publisher specification and not of FEED.

- Instructions: `feed.aggregate`, `feed.observe`.
- Answers: F-L-4; F-M-3; C-11.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test; conformance fixture.

**G-020. A market feed never goes back and never changes its unit.** For every market feed account: between two successive accepted aggregates that change it, publishTime strictly increases and the source slot does not decrease (the first aggregate creates the feed with prevPublishTime = 0); feedId and lotExp never change after creation; the account at PDA marketFeed(m, k) only ever holds prices per 10^k tokens of mint m.

- Instructions: `feed.aggregate`.
- Answers: F-H-1.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; conformance fixture.

**G-021. The same lock fraction for every holder.** At one state of the pool every Redeem locks the same fraction f of the shares redeemed, up to the rounding of one call: lock = ceil(s x f), with L the locked shares of the pool, f = 0 when E = 0 or reserve x T <= L x E, and f = min(1, (reserve x T - L x E) / (A x E)) otherwise. f depends only on the pool: not on the holder, on when or how the shares were acquired, or on how many are redeemed. Three bounds, each for a pool in which nothing changes except the redemptions named, with p = E / T the value of one share atom at the first state. (1) One call: lock - s x f < 1 share atom, and (s - lock) x p - pay < 1 quote atom; both differences stay in the pool. (2) One order of s shares split into k calls, against the same order in one call: lock_split <= lock_whole + k; pay_split >= pay_whole - k x (1 + p); pay_split - pay_whole < 1 + p; and pay_split <= Q of the first state. A split can lock fewer shares and pay more than the whole order: what earlier calls leave in the pool lowers f for the later ones. (3) Two holders with equal amounts who redeem everything one after the other: their payments differ by less than 2 x (1 + p) quote atoms and, for p > 0, their locks by less than 2 + 1 / p share atoms (a difference of less than two quote atoms in value is many share atoms when a share atom is cheap); the reserve is covered by both together, and the one who overlocked holds the difference as locked shares of the same value per share, settled with all others (G-024). In rational arithmetic, while ordinary shares remain, a Redeem leaves f unchanged (its numerator and its denominator both scale by (A - s) / A x (E - pay) / E). For a pool that started on the curve p is about 1/200 quote atom and the payment bounds are about one to two quote atoms; where one share atom has become valuable (most of the supply burned outside Launch, or a donation of many times the pool) they are that large, and the first of two equal holders can end up carrying the whole reserve. f changes when the pool changes for other reasons: a position opened, closed or repriced, a deposit, a donation, a loss, a burn.

- Instructions: `launch.redeem`.
- Answers: pro-rata decision, point 2.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test; conformance fixture.

**G-022. Redemptions never pay out of the reserve, and a lock epoch is settled only when there is none.** With reserve = E - Q and Q = min(F, E - 5 x I) (0 when I > floor(E / 5)): a successful Redeem pays pay <= Q, and the sum of the payments of a sequence of Redeem calls is at most the Q of its first state as long as nothing else changes the pool in between (no trade, oracle step, settlement, deposit, donation or burn). After a Redeem E' = E - pay >= min(E, 5 x I): a payment above 0 implies E' >= 5 x I, and a call that pays nothing leaves equity as it was. A successful SettleLocked implies I = 0, F = E and residual = 0 at its pricing: the pool has no position, no locked margin and no pending profit, the reserve is 0, and pay = floor(L x E / T) <= E = F. Hence, for correctly supplied accounts, Core's conditions on the portfolio for either withdrawal (payment <= free capital; remaining equity >= initial margin) hold.

- Instructions: `launch.redeem`, `launch.settleLocked`.
- Answers: reserve multiple.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source definition; source semantics; test. Rests on upstream behaviour listed there.

**G-023. The pool is priced only on current, coherent state.** Every successful Deposit, Redeem, SettleLocked and RecoverOrphan implies, at its pricing: when the pool portfolio has a leg with a position, the market account is live, bound to the DEX and in a known status; every such leg was refreshed in the current slot after any oracle step of the slot, has the market's entry index, no bankruptcy mark, locked margin not below the cached requirement, and cached margins equal to the upstream formula on the market's current mark, open interest and raw totals; and, when the market is Active and the pool holds a position, the market feed is the one the market was created on, at most 60 s old (30 s ahead), not posted in a future slot, within the confidence bound, and the mark equals its price. A Deposit with a position additionally implies an oracle update in the current slot. On reachable states of a pool created by Graduate these conditions are at least as strict as those under which the upstream Vault priced a withdrawal or a deposit and those Core demands for a withdrawal; Launch applies Core's withdrawal conditions (cached initial margin, locked margin) to deposits as well, which upstream does not. Launch's own check order (instructions.json) is normative; upstream's order is not reproduced. Launch has no rule against a deposit and a redemption in one slot (upstream refuses a withdrawal in the slot of a deposit when a position is open); G-013 bounds that round trip instead.

- Instructions: `launch.deposit`, `launch.redeem`, `launch.settleLocked`, `launch.recoverOrphan`.
- Answers: own NAV code.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test; conformance fixture. Rests on upstream behaviour listed there.

**G-024. A lock epoch is settled once, and its lots are paid exactly the amount withdrawn.** What a Redeem locks is recorded one for one: a lot of lock pool shares that is the interval [start, start + lock) of the current lock epoch, where start is the epoch's locked shares before it. The lots of an epoch are disjoint and together are [0, L). A locked pool share stays in the pool until settlement and has the same part of E, of every gain, loss, fee and donation as an ordinary share. SettleLocked succeeds only when the pool is flat (I = 0, F = E) and no profit is pending; it withdraws P = floor(L x E / T) once, records (U = L, P) for the epoch, sets the locked shares to 0 and starts the next epoch. CollectLocked pays a lot [a, b) of a settled epoch floor(P x b / U) - floor(P x a / U), once. Hence: (1) the payments of all lots of an epoch sum to exactly P, the amount withdrawn for it: nothing is left over and nothing is missing, in any order of collection; (2) a lot's payment depends only on its interval and on (U, P): not on who called SettleLocked and not on when or in which order holders collect; lots that subdivide one contiguous interval are paid together exactly what one lot over that interval is paid; (3) a lot's payment differs from its exact share P x lock / U by less than one quote atom. Which lot receives a rounding atom depends on where its interval lies, so a holder with several separate lots can differ from its exact share by up to one atom per separate run of lots, and how a holder split its redemptions can also change how many shares were locked in the first place (G-021); (4) every lot of an epoch is settled at the same moment and the same price. A lot cannot be transferred; only its holder's signature collects, to an account it names then. There is no partial release: locked value is paid only after the pool has been flat with no pending profit at a moment someone calls SettleLocked, and it remains invested and at risk until then.

- Instructions: `launch.redeem`, `launch.settleLocked`, `launch.collectLocked`.
- Answers: pro-rata decision, points 2 and 6; release of locked shares: single settlement per lock epoch.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): model; source definition; source semantics; test; conformance fixture.

**G-025. One live curve per mint.** For every mint, curve epochs are 0, 1, 2, ... without gaps. Relaunch creates epoch e + 1 only if the curve of epoch e is Graduated and its market is Resolved or closed. Hence at most one curve of a mint is in a phase other than Graduated-with-a-resolved-or-closed-market.

- Instructions: `launch.open`, `launch.relaunch`.
- Answers: C-13; F-M-2.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test.

**G-026. Accounts cannot be substituted.** Every account slot of every instruction in instructions.json has a kind (signer, userToken, burnSource, payoutToken, identity, pda, stored, typed, treasury, callee) and is validated as that kind says, by exactly the check rows that name it and on every execution path that reaches those rows. A slot of kind burnSource has one local check (it is a token account whose token owner is neither the System program nor the incinerator) and is otherwise validated by the Token program in the Burn. A slot of kind callee or userToken has no local check: a wrong account there is refused by the program that consumes it, on the execution paths that make the consuming CPI; on a path that ends before it (SettleFees with nothing accrued, a redemption that pays nothing and so makes no Core withdrawal) the slot has no effect. A userToken destination need not belong to the signer. Graduate creates every per-curve account of the market at a Launch PDA of the curve in the same instruction that binds it. This guarantee covers all instructions of instructions.json.

- Instructions: all instructions.
- Answers: A3 account and CPI contract.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): test; conformance fixture.

**G-027. No administrator and no changeable term.** Launch and FEED have exactly the instructions of instructions.json. Open, Relaunch and Graduate succeed only while the compiled DEX account is an initialized Core DEX of QUOTE_MINT whose stored quote token account is the one passed, so no curve takes funds and no market is created on a DEX bound to another mint or vault. That the stored quote token account is the canonical one for the stored bump is established by the release attestation, not by Launch. FEED has no account of Launch among its inputs and Launch has no instruction that stops FEED: no holder can halt a market. None takes a privileged signer other than the user acting for itself; none writes a compiled constant, a program id or another curve's state.

- Instructions: all instructions.
- Answers: DEX bootstrap (security review).
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test.

**G-028. Leaving the curve or the pool needs no PerpUp-operated account.** The account lists of Buy, Sell, Reopen, Redeem, SettleLocked and CollectLocked contain no treasury account and no account whose token owner or authority is a PerpUp key. The fee escrow they pass is a token account of the curve; a redemption only adds to it. The accounts that can be frozen by the quote token issuer are stated in SPEC 13.

- Instructions: `launch.buy`, `launch.sell`, `launch.reopen`, `launch.redeem`, `launch.settleLocked`, `launch.collectLocked`.
- Answers: F-L-2; A2-M8; A2-L1; F-I-4.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): test.

**G-029. Before migration the exit is a sale.** A curve in phase Open accepts Sell at any time. A curve in phase Frozen accepts Reopen once now >= frozenAt and now - frozenAt >= 600 (signed cluster time; frozenAt >= 0 because the Buy that froze it required now >= 0) and is Open afterwards. Graduate is the only instruction that sets phase Graduated.

- Instructions: `launch.sell`, `launch.reopen`, `launch.graduate`.
- Answers: F-L-6.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test.

**G-030. Every instruction stays inside its resource envelope.** Each instruction is called with exactly the account count and data length of instructions.json, reaches at most the invoke height of cpi.json, and consumes at most the compute budget of cpi.json on the release executables; the transaction shapes named in cpi.json fit 1,232 bytes in the payer configuration named there.

- Instructions: all instructions.
- Answers: A3-P-05; F-L-1.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): test.

**G-031. A wallet-first transaction ends at exactly the expected position or changes nothing.** Instruction: a successful AssertPosition(portfolio, market, side, q) implies, for the account data at that point of the transaction: when side = 0, the portfolio has no active leg whose market key is this market, or that leg is flat with raw basis 0 (the market may be reduced by ADL; this case makes no statement about quantities); when side != 0, both sides of the market have open interest equal to their raw total, and the portfolio's one active leg of this market has exactly this side and raw basis q, which on such a market is its quantity. The instruction writes nothing. Transaction: if no later instruction of the transaction changes this leg or the market's open interest and raw totals, a transaction containing the assertion either leaves the position in this market at exactly the expected side and quantity or fails as a whole and changes nothing but the network fee. The statement is about the end state. It does not by itself say which fills produced it: in the builder sequences of appendix A, and only there (the starting position asserted before the trades or the portfolio created in the transaction, the same portfolio and market in trades and assertions, no other instruction that changes the position between the assertions, an unreduced market throughout, trade directions and quantities that sum to the difference), the transaction ends at the expected position only if its fills sum to exactly that difference. A starting assertion of a non-flat position is impossible in a market reduced by ADL; the close-only journey there asserts the flat end alone. It bounds neither the execution price (Core's limit price does) nor the collateral moved (the fixed deposit and withdrawal amounts do), and it says nothing about other markets' legs or pending profit.

- Instructions: `launch.assertPosition`.
- Answers: wallet-first decision: option C.
- Status: intended. Intended evidence, by level (what each level is to show is in spec/guarantees.json): source semantics; test; conformance fixture. Rests on upstream behaviour listed there.
<!-- END GENERATED: guarantees -->

## 20. Conformance fixtures and the second toolchain

The conformance suite is the tool-neutral statement of this specification (section 2, Toolchain): a program built with any toolchain implements Generation 1 if it passes the unchanged suite. Its fixture format is the byte-level format of the upstream port's fixtures, so that one vector can be replayed against the Lean executables, against upstream's experimental Rattle model of Core, and against a second implementation of Launch:

| Field | Content |
| --- | --- |
| `schema` | Version of the fixture format |
| `program`, `instruction` | Program id and the instruction data bytes; for a transaction-level fixture the ordered list of instructions |
| `accounts` | The ordered account metas (key, signer, writable) and, per account, owner, executable flag, lamports and data bytes before the instruction |
| `clock`, `rent` | Slot, unix time, and the rent parameters the creation procedure reads |
| `expect` | Either the error (program error code or built-in error) with the index of the failing instruction and the statement that no account changed, or, for every writable account, owner, lamports and data bytes after the instruction, and for a transaction-level fixture the ordered inner instructions |

Upstream layouts are used unchanged (section 4.1, foreign views). A fixture names the guarantee or check row it exercises. Each runner (the Lean executables under LiteSVM, upstream's Rattle model, a second Launch implementation) has an adapter from this format and a stated list of what it cannot run. Upstream's refresh fixtures (four scenarios with three accounts each, expected bytes produced by an independent script) use their own instruction and account representation; they are imported through such an adapter, not taken over as they are.

**First pilot: pro-rata redemption from a flat pool.** The first property checked with the second toolchain (AnTT, with upstream's Rattle model of Core) is `Redeem` from a flat, funded pool portfolio, with no reward accrued, through Core `WithdrawCollateral` (op 7): the share burn is authorized, the payment is the rounded pro-rata amount, the backing of the remaining holders does not fall (G-013), nothing is locked because a flat pool has no reserve (the zero-reserve case of G-021), and everything is rolled back when Core refuses. Core's deposit, withdrawal, refresh and resolved-claim operations (6, 7, 10, 17) are modelled there; trading (11, 23), liquidation (12), the reward claim (21), the Matcher and the Oracle Adapter are not. The lock fraction with a positive reserve (G-021, G-022) therefore cannot be checked in that pilot: it is checked, like the settlement of lock epochs (G-024), by the exact-integer model in `tools/spec/check-spec.mjs` (`poolRedeem`, `poolDeposit`, `lockInto`, `settleLocked`, `collectLocked`) and by executable fixtures with a positioned pool, and stays with Lean and the tests. Lean remains the production toolchain; the pilot is a second check, not a release gate.
