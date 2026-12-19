<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1: CPI contracts

Section 17 of [SPEC.md](SPEC.md), kept in its own file. It is normative. One contract per call into another program: a build may make exactly these calls, with these accounts in this order, these privileges, this data and these signer seeds. Which instruction account is passed for each contract account, and under which condition, is recorded per invocation in `spec/instructions.json`; `spec/cpi.json` repeats the sequence per instruction (`invocationOrder`). Generated from `spec/cpi.json` by `tools/spec/render-spec.mjs`; do not edit between the markers.

<!-- BEGIN GENERATED: cpi -->
#### `system.transfer`: Transfer of `SYSTEM_PROGRAM`

Source: System program instruction 2. Used by: `launch.open`, `launch.relaunch`, `launch.graduate`, `launch.redeem`, `launch.settleLocked`, `feed.observe`, `feed.aggregate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `from` | W, S | The payer of the instruction. |
| 1 | `to` | W | The account being created. |

Data (12 bytes): u32 at 0 = 2; u64 at 4 = lamports missing to the rent-exempt minimum.

Signer seeds: none.

Preconditions:

- The target holds fewer lamports than the rent-exempt minimum of its future size.

Permitted mutations:

- Lamports of from and to.

Postconditions:

- to holds at least the rent-exempt minimum.

Failure: The callee's error is returned.

#### `system.allocate`: Allocate of `SYSTEM_PROGRAM`

Source: System program instruction 8. Used by: `launch.open`, `launch.relaunch`, `launch.graduate`, `launch.redeem`, `launch.settleLocked`, `feed.observe`, `feed.aggregate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `account` | W, S (seeds) | The PDA being created; signed with its seeds. |

Data (12 bytes): u32 at 0 = 8; u64 at 4 = space.

Signer seeds: `seeds of the PDA being created`.

Preconditions:

- The account has no data and is owned by the System program.

Permitted mutations:

- Data length of the account.

Postconditions:

- The account has space zero bytes.

Failure: The callee's error is returned.

#### `system.assign`: Assign of `SYSTEM_PROGRAM`

Source: System program instruction 1. Used by: `launch.open`, `launch.relaunch`, `launch.graduate`, `launch.redeem`, `launch.settleLocked`, `feed.observe`, `feed.aggregate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `account` | W, S (seeds) | The PDA being created; signed with its seeds. |

Data (36 bytes): u32 at 0 = 1; pubkey at 4 = new owner program.

Signer seeds: `seeds of the PDA being created`.

Permitted mutations:

- Owner of the account.

Postconditions:

- The account is owned by the new owner program.

Failure: The callee's error is returned.

#### `token.initializeMint2`: InitializeMint2 of `TOKEN_PROGRAM`

Source: SPL Token instruction 20. Used by: `launch.open`, `launch.relaunch`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `mint` | W | shareMint. |

Data (35 bytes): u8 at 0 = 20; u8 at 1 = SHARE_DECIMALS; pubkey at 2 = curve (mint authority); u8 at 34 = 0 (no freeze authority).

Signer seeds: none.

Preconditions:

- The mint account is 82 zero bytes owned by SPL Token.

Permitted mutations:

- Data of the mint.

Postconditions:

- Initialized mint, supply 0, 6 decimals, mint authority curve, no freeze authority.

Failure: The callee's error is returned.

#### `token.initializeAccount3`: InitializeAccount3 of `TOKEN_PROGRAM`

Source: SPL Token instruction 18. Used by: `launch.open`, `launch.relaunch`, `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `account` | W | The token account. |
| 1 | `mint` | - | Its mint. |

Data (33 bytes): u8 at 0 = 18; pubkey at 1 = token owner.

Signer seeds: none.

Preconditions:

- The account is 165 zero bytes owned by SPL Token.

Permitted mutations:

- Data of the token account.

Postconditions:

- Initialized token account of the mint, amount 0, the stated token owner, no delegate, no close authority.

Failure: The callee's error is returned.

#### `token.transferChecked`: TransferChecked of `TOKEN_PROGRAM`

Source: SPL Token instruction 12. Used by: `launch.buy`, `launch.sell`, `launch.sweep`, `launch.resetEmptyCurve`, `launch.collectLocked`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `source` | W |  |
| 1 | `mint` | - |  |
| 2 | `destination` | W |  |
| 3 | `authority` | S (signer or seeds) | The user (transaction signer) or the curve (PDA signer). |

Data (10 bytes): u8 at 0 = 12; u64 at 1 = amount; u8 at 9 = QUOTE_DECIMALS for a quote transfer, SHARE_DECIMALS for a share transfer.

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump] when the authority is the curve`.

Preconditions:

- amount > 0.

Permitted mutations:

- Amounts of source and destination.
- When a user account is spent by a delegate instead of its owner: the delegated amount of the source, and its delegate when the allowance is used up. Accounts whose authority is the curve never have a delegate.

Postconditions:

- source amount fell and destination amount rose by amount (the caller re-reads the balances it depends on).

Failure: The callee's error is returned (for example a frozen account).

#### `token.mintTo`: MintTo of `TOKEN_PROGRAM`

Source: SPL Token instruction 7. Used by: `launch.buy`, `launch.deposit`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `mint` | W | shareMint. |
| 1 | `destination` | W | The token account the invocation names; the amount is the one the invocation binds (shares in Buy, minted in Deposit). |
| 2 | `authority` | S (seeds) | The curve. |

Data (9 bytes): u8 at 0 = 7; u64 at 1 = amount.

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump]`.

Permitted mutations:

- Supply of the mint; amount of the destination.

Postconditions:

- Supply rose by amount.

Failure: The callee's error is returned.

#### `token.burn`: Burn of `TOKEN_PROGRAM`

Source: SPL Token instruction 8. Used by: `launch.sell`, `launch.redeem`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `account` | W | The share token account. |
| 1 | `mint` | W | shareMint. |
| 2 | `authority` | S (signer or seeds) | The holder (a signer of the transaction). |

Data (9 bytes): u8 at 0 = 8; u64 at 1 = amount.

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump] when the authority is the curve`.

Permitted mutations:

- Supply of the mint; amount of the account.
- When a user account is burned from by a delegate instead of its owner: its delegated amount, and its delegate when the allowance is used up.

Postconditions:

- Supply fell by amount.

Failure: The callee's error is returned.

#### `core.createMarket`: CreateMarket (op 2) of `CORE_PROGRAM`

Source: Percolator/Core/SimpleOps.lean:67-143 @7bc56732. Used by: `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | W | DEX. |
| 1 | `market` | W | Fresh account owned by Core, 464 bytes. |
| 2 | `quoteMint` | - | QUOTE_MINT. |
| 3 | `oracleAuthority` | - | PDA oracleAuthority; stored as the market's oracleAuth. |

Data (121 bytes): u8 at 0 = 2; u64 at 1 = price (initial mark); u64 at 9 = MARKET_IM_BPS; u64 at 17 = MARKET_MM_BPS; u64 at 25 = MARKET_LIQ_FEE_BPS; u64 at 33 = MARKET_TRADE_FEE_BPS; u64 at 41 = MARKET_MAX_MOVE_BPS; u64 at 49 = oiQuantity (maxOi); u64 at 57 = 0 (not read by Core at this commit); u64 at 65 = MARKET_MAX_STALENESS_SLOTS; u64 at 73 = MARKET_MIN_MM; pubkey at 81 = PDA rewardAuthority of the curve (rewardRecipient); u64 at 113 = MARKET_FUNDING_CFG.

Signer seeds: none.

Preconditions:

- The market account was created in phase 4 and is uninitialized.
- The data ends at byte 121: no maxFrontBps, no insuranceAuth, no bufferAuth, so all three are zero.
- The compiled terms satisfy Core's parameter rules (SimpleOps.lean:89-109); the validator recomputes them.

Permitted mutations:

- market data (initialized).
- dex.nextMarketId.

Postconditions:

- market.magic = "MKTP", status Active, markPrice = price, maxOi = oiQuantity, minMm = MARKET_MIN_MM, tradeFeeBps = MARKET_TRADE_FEE_BPS, rewardRecipient = PDA rewardAuthority, buffer = 0, bufferAuth = 0, insuranceAuth = 0, maxFrontBps = 0, lastOracleSlot = Clock.slot.
- Launch reads marketId from market offset 8.

Failure: Core's error (103 for a parameter Core refuses) is returned; the transaction is rolled back.

#### `core.depositBuffer`: DepositBuffer (op 24) of `CORE_PROGRAM`

Source: Percolator/Core/VaultOps.lean:171-200 @7bc56732. Used by: `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | W | DEX. |
| 1 | `market` | W | The curve's market. |
| 2 | `depositor` | S (seeds) | The curve. |
| 3 | `sourceToken` | W | feeEscrow. |
| 4 | `quoteMint` | - | QUOTE_MINT. |
| 5 | `dexVault` | W | The DEX quote token account. |
| 6 | `tokenProgram` | - | SPL Token. |

Data (9 bytes): u8 at 0 = 24; u64 at 1 = amount.

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump]`.

Preconditions:

- feeEscrow balance >= bufferSeed (checked by Launch, 904).
- Market status Active.
- bufferSeed > 0 (true for every tier).

Permitted mutations:

- market.buffer; dex.totalBuffer; dex.vaultBalance; token amounts of feeEscrow and dexVault.

Postconditions:

- market.buffer = bufferSeed; feeEscrow amount fell by bufferSeed.
- With bufferAuth = 0 nobody can withdraw the buffer (Core op 25 requires a non-zero bufferAuth, VaultOps.lean:221-222). At resolution, once no positive PnL is pending, Core moves what is left of it to the market's reward (Kernels.lean:146-154).

Failure: Core's or the Token program's error is returned; the transaction is rolled back.

#### `core.claimResolved`: ClaimResolved (op 17) of `CORE_PROGRAM`

Source: Percolator/Core/TradeAndLiqOps.lean:431-462 @7bc56732. Used by: `launch.deposit`, `launch.redeem`, `launch.settleLocked`, `launch.recoverOrphan`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | W | DEX. |
| 1 | `market` | W | The curve's market. |
| 2 | `portfolio` | W | The pool portfolio. |

Data (1 bytes): u8 at 0 = 17.

Signer seeds: none.

Preconditions:

- Market status Resolved.
- The portfolio has a leg slot with active != 0 and marketId = curve.marketId (Core fails with 125 otherwise; Launch makes the CPI only then).
- The leg slot's market key is the market account (Core compares it and fails with 110 otherwise, TradeAndLiqOps.lean:445); it is, because the slot was written by Core for this market.
- The leg is flat with rawBasis 0 (true in a resolved market: ResolveMarket requires zero active legs, SimpleOps.lean:295-297).

Permitted mutations:

- portfolio.capital; the leg slot (posPnl set to 0, slot freed when empty); market.realizedPool, totalPosPnl; at the last claim also market.rewardAccrued, insurance, buffer (dust and orphan sweep); dex totals.

Postconditions:

- The leg's posPnl is 0. portfolio.capital rose by pay, where pay = 0 when market.resolvedDen = 0 or the leg's posPnl was 0, and floor(posPnl x resolvedNum / resolvedDen) otherwise (TradeAndLiqOps.lean:448-456).
- Core frees the leg slot only when it is flat with rawBasis 0, posPnl 0 and lockedMm 0 (Core/Kernels.lean:450-459). Launch does not rely on the slot being freed: a later instruction that still finds the slot makes the CPI again, which then pays 0.

Failure: Core's error is returned; the transaction is rolled back.

#### `core.claimReward`: ClaimReward (op 21) of `CORE_PROGRAM`

Source: Percolator/Core/VaultOps.lean:243-272 @7bc56732. Used by: `launch.settleFees`, `launch.deposit`, `launch.redeem`, `launch.settleLocked`, `launch.recoverOrphan`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | W | DEX. |
| 1 | `market` | W | The curve's market. |
| 2 | `rewardAuthority` | S (seeds) | PDA rewardAuthority of the curve. |
| 3 | `quoteMint` | - | QUOTE_MINT. |
| 4 | `dexVault` | W | The DEX quote token account. |
| 5 | `destination` | W | The curve's fee escrow. |
| 6 | `tokenProgram` | - | SPL Token. |

Data (9 bytes): u8 at 0 = 21; u64 at 1 = amount (the whole market.rewardAccrued, greater than 0).

Signer seeds: `["rwrd", curve key, curve.rewardBump]`.

Preconditions:

- accrued > 0. Core treats a requested amount of 0 as "everything available" and refuses when the resulting amount is 0 or exceeds the reward (VaultOps.lean:261-264). Launch always passes the exact positive amount it read and makes no CPI when nothing has accrued.

Permitted mutations:

- market.rewardAccrued; dex.totalRewards; dex.vaultBalance; token amounts of dexVault and the destination.

Postconditions:

- market.rewardAccrued = 0; the fee escrow amount rose by accrued (Launch re-checks the net change after the pool's part was deposited, 904).
- No portfolio is an account of this CPI.

Failure: Core's or the Token program's error is returned; the transaction is rolled back.

#### `core.initPortfolio`: InitPortfolio (op 5) of `CORE_PROGRAM`

Source: Percolator/Core/SimpleOps.lean:260-269; Percolator/TypedAccounts.lean:64-68 @7bc56732. Used by: `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | - | DEX. |
| 1 | `portfolio` | W | Fresh account owned by Core, 976 bytes, all zero. |
| 2 | `owner` | S (seeds) | The curve: it becomes the stored owner of the portfolio. |

Data (1 bytes): u8 at 0 = 5.

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump]`.

Preconditions:

- The portfolio account was created in this instruction at PDA portfolio of the curve, owned by Core, 976 zero bytes.

Permitted mutations:

- portfolio data (initialized).

Postconditions:

- portfolio.magic = PFLO; portfolio.dex = DEX; portfolio.owner = the curve key; every leg slot empty; capital 0.

Failure: Core's error is returned; the transaction is rolled back.

#### `core.depositCollateral`: DepositCollateral (op 6) of `CORE_PROGRAM`

Source: Percolator/Core/VaultOps.lean:36-57 @7bc56732. Used by: `launch.graduate`, `launch.settleFees`, `launch.deposit`, `launch.redeem`, `launch.settleLocked`, `launch.recoverOrphan`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | W | DEX. |
| 1 | `portfolio` | W | The pool portfolio. |
| 2 | `payer` | S (signer or seeds) | Authority of the source token account: the curve (escrow, fee escrow) or the depositor. |
| 3 | `source` | W | Quote token account the amount is taken from. |
| 4 | `quoteMint` | - | QUOTE_MINT. |
| 5 | `dexVault` | W | The DEX quote token account. |
| 6 | `tokenProgram` | - | SPL Token. |

Data (9 bytes): u8 at 0 = 6; u64 at 1 = amount (greater than 0).

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump] when the curve is the payer; none when the depositor is`.

Preconditions:

- amount > 0 (Core refuses 0). Core does not compare the payer with the portfolio owner: anyone can deposit into any portfolio (SPEC 10.1).

Permitted mutations:

- portfolio.capital; dex.vaultBalance, dex.totalCapital; token amounts of the source and dexVault; when the payer is a delegate of the source account, its delegated amount (and the delegate field when the allowance reaches 0).

Postconditions:

- portfolio.capital rose by amount (re-checked by Launch, 904); nothing else of the portfolio changed.

Failure: Core's or the Token program's error is returned; the transaction is rolled back.

#### `core.withdrawCollateral`: WithdrawCollateral (op 7) of `CORE_PROGRAM`

Source: Percolator/Core/VaultOps.lean:59-101 @7bc56732. Used by: `launch.redeem`, `launch.settleLocked`, `launch.recoverOrphan`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `dex` | W | DEX. |
| 1 | `portfolio` | W | The pool portfolio. |
| 2 | `owner` | S (seeds) | The curve, the stored owner of the portfolio. |
| 3 | `destination` | W | Quote token account that is paid. |
| 4 | `quoteMint` | - | QUOTE_MINT. |
| 5 | `dexVault` | W | The DEX quote token account. |
| 6 | `tokenProgram` | - | SPL Token. |
| 7 | `market` | - | Trailing account: the curve's market. Passed exactly when the portfolio has a leg slot with active != 0 and side != 0. |

Short form: without `market`.

Data (9 bytes): u8 at 0 = 7; u64 at 1 = amount (greater than 0).

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump]`.

Preconditions:

- pay > 0; Launch makes no CPI otherwise.
- For correctly supplied accounts, Launch has already established what Core checks about the portfolio here (SPEC 10.5): every open leg refreshed in this slot, without bankruptcy mark, with lockedMm >= cachedMm and margins coherent with the market passed as trailing account; pay <= portfolio.capital; capital - pay + totalLockedMm >= totalIm. A refusal by Core on those grounds is therefore not expected. dexVault and the token accounts are validated by Core and the Token program, not by Launch: a wrong dexVault fails here with Core 113, and a frozen or wrong destination in the transfer.

Permitted mutations:

- portfolio.capital; dex.vaultBalance, dex.totalCapital; token amounts of dexVault and the destination.

Postconditions:

- portfolio.capital fell by pay and the destination amount rose by pay (re-checked by Launch, 904).

Failure: Core's error is returned (113 wrong DEX token account, 108 payment above free capital, 107 remaining equity below initial margin, a bankruptcy mark or a leg under-locked, 122 a stale or incoherent leg; SPEC 10.5); the transaction is rolled back, nothing is burned.

#### `core.setPortfolioMatcher`: SetPortfolioMatcher (op 22) of `CORE_PROGRAM`

Source: Percolator/Core/SimpleOps.lean:352-364 @7bc56732. Used by: `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `portfolio` | W | The pool portfolio. |
| 1 | `owner` | S (seeds) | The curve. |
| 2 | `matcherCtx` | - | The matcher context initialized by matcher.initOracleAmm. |

Data (1 bytes): u8 at 0 = 22.

Signer seeds: `["curv", curve.mint, curve.epoch as u16 little-endian, curve.bump]`.

Preconditions:

- Called once, in Graduate. No other instruction of Launch signs for the portfolio owner towards this operation, so the binding cannot be changed or cleared afterwards.

Permitted mutations:

- portfolio.matcherCtx.

Postconditions:

- portfolio.matcherCtx = the key of matcherCtx (re-checked by Launch, 904).

Failure: Core's error is returned; the transaction is rolled back.

#### `adapter.initAdapter`: InitAdapter (op 0) of `ADAPTER_PROGRAM`

Source: Percolator/OracleAdapter.lean:545-644 @7bc56732. Used by: `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `adapterState` | W, S (seeds) | Fresh account owned by the Adapter, 312 bytes. |
| 1 | `admin` | - | The payer; unused by the callee. |
| 2 | `coreProgram` | - | CORE_PROGRAM. |
| 3 | `market` | - | The curve's market. |
| 4 | `feed` | - | marketFeed. |

Data (60 bytes): u8 at 0 = 0; u8 at 1 = bump of PDA oracleAuthority; u8 at 2 = 1 (PythV2 feed); u8 at 3 = 0 (no quote feed); u64 at 4 = ADAPTER_MAX_FEED_AGE_SECONDS; u64 at 12 = ADAPTER_MAX_CONF_BPS; u64 at 20 = ADAPTER_FUNDING_BPS_PER_STEP; pubkey at 28 = curve.mint (pinned feed id).

Signer seeds: `["adpt", curve key, bump]`.

Preconditions:

- market was created by core.createMarket with oracleAuth = PDA oracleAuthority of adapterState.

Permitted mutations:

- adapterState data (initialized).

Postconditions:

- The adapter is bound to (Core, market, marketFeed, owner of marketFeed = FEED, feed id = mint) for its life; only it can update the market's mark.

Failure: The Adapter's error is returned; the transaction is rolled back.

#### `matcher.initOracleAmm`: InitOracleAmm (op 0) of `MATCHER_PROGRAM`

Source: Percolator/OracleAmmMatcher.lean:683-754, 791-871 @7bc56732. Used by: `launch.graduate`.

| # | Account | Flags | Meaning |
| --- | --- | --- | --- |
| 0 | `matcherCtx` | W, S (seeds) | Fresh account owned by the Matcher, 1,856 bytes. |
| 1 | `portfolio` | - | The pool portfolio (pinned as the LP portfolio). |
| 2 | `coreProgram` | - | CORE_PROGRAM. |
| 3 | `feed` | - | marketFeed. |
| 4 | `market` | - | The curve's market. |
| 5 | `adapterState` | - | The adapter initialized by adapter.initAdapter. |

Data (152 bytes): u8 at 0 = 0; u8 at 1 = MATCHER_PAUSED; u8 at 2 = 1 (one market); u8 at 3 = 0; u64 at 4 = MATCHER_BASE_SPREAD_BPS; u64 at 12 = MATCHER_REDUCE_SPREAD_BPS; u64 at 20 = MATCHER_MAX_SKEW_BPS; u64 at 28 = MATCHER_IMPACT_BPS; u64 at 36 = MATCHER_CONF_MULT_BPS; u64 at 44 = MATCHER_MAX_UTIL_BPS; u16 at 52 = MATCHER_CROSS_BETA_BPS; u16 at 54 = MATCHER_TOXIC_FLOW_MAX_BPS; u16 at 56 = MATCHER_BASIS_SURCHARGE_BPS; u16 at 58 = MATCHER_QUAD_IMPACT_BPS; u16 at 60 = MATCHER_VOL_MULT_BPS; u16 at 62 = MATCHER_EWMA_DECAY_SLOTS; u8 at 64 = 1 (PythV2 feed); u8 at 65 = 1 (pin the feed id); u8 at 66 = MATCHER_CORR_GROUP; bytes[5] at 67 = zero; u64 at 72 = marketId; u64 at 80 = inventoryQuantity (maxInvQty); u64 at 88 = fillQuantity (maxFillQty); u64 at 96 = MATCHER_MAX_FEED_AGE_SECONDS; u64 at 104 = MATCHER_MAX_CONF_BPS; pubkey at 112 = curve.mint (pinned feed id); u64 at 144 = MATCHER_COOLDOWN_SLOTS.

Signer seeds: `["mctx", curve key, bump]`.

Preconditions:

- The compiled terms satisfy the Matcher's parameter rules (OracleAmmMatcher.lean:700-701, 833-844); the validator recomputes them.
- The adapter state is bound to this market and to marketFeed.

Permitted mutations:

- matcherCtx data (initialized).

Postconditions:

- The context is bound to (portfolio, Core, DEX, the one market id, marketFeed and its owner and feed id) and holds the caps and the market's tradeFeeBps, imBps and minMm as read from the market.

Failure: The Matcher's error is returned; the transaction is rolled back.
<!-- END GENERATED: cpi -->
