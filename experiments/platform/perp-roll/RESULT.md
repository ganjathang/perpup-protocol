<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: 2026 The PerpUp Authors
-->

# Perp roll: result

Experimental · Devnet only · Unreleased. Part of the platform experiments, tracked in issue #2.

Every number below is measured by the harness in this directory unless the row says "estimate" (built, sized and signed, not executed). The run fails if any of its 50 cases or 6 planner unit tests misses its expectation; all pass.

## Verdict

**A complete perp roll fits in one transaction and executes.** Close on market A, withdraw, create the destination portfolio without a second signer, deposit, and reopen on market B, all as one v0 transaction with one wallet signature, using the existing Generation 2 programs in LiteSVM:

| Layout | Bytes | Margin to 1,232 | Instructions | Accounts (static + lookup) | Compute units |
| --- | --- | --- | --- | --- | --- |
| Two lookup tables (one per release) | **843** | 389 | 15 | 26 (10 + 16) | 27,957 |
| One combined lookup table | 809 | 423 | 15 | 26 (10 + 16) | 27,957 |
| No lookup table (estimate) | 1,271 | -39 | 15 | 26 (26 + 0) | – |

`@solana/web3.js` 1.99.0 decodes the signed bytes and re-serializes them to the identical 843 bytes (`results/crosscheck.json`, optional step).

Market state decides how many fills a roll needs. With the split planner every executed shape fits: up to 913 bytes and 44,835 CU (split close and split open in one roll). **1,020 bytes (212 margin) is the largest measured estimate.** It models a destination release with its own Core, two fills per side, an LP refresh on B and a counterparty refresh on A. The planner permits up to four fills per side, and four-fill shapes remain unmeasured. Lookup tables are required.

## Setup

- Two independently addressed Generation 2 markets for one synthetic mint: the same Launch v2 ELF at two program IDs, each with its own graduated curve, Core market, adapter, oracle, LP portfolio and matcher context. Both share the Core program, DEX, vault and FEED account, because Launch v2 bakes the Core and DEX identities. "Both vaults" in the brief is therefore one vault here.
- Trader: seeded Core portfolio on A, 20 USDC margin, 400,000 quantity (about 4 USDC notional at 10 USDC per lot), opened with planner-shaped fills, then 6 slots and a 2% FEED move. FEED confidence 5 bps (`PERP_ROLL_FEED_CONF_DIVISOR`).
- Market parameters as Launch v2 graduates them: base spread 15 bps, reduce spread 3 bps, confidence multiplier 2.0, max inventory 3,333,333, max fill 555,555, Core trade fee 10 bps, max oracle move 75 bps per crank, staleness 9,000 slots. Funding is zero in both markets (adapter `fundingBpsPerStep` 0 and market `fundingCfg` 0, written by `Graduate.lean:193` and `:227`; the harness asserts this). Insurance fronting is off (`maxFrontBps` 0, insurance 0).
- Compute-unit limit 200,000, price 1,000 micro-lamports: fee 5,200 lamports.

## 1. Enforced outcomes and reconciliation

Every case declares its expected outcome. Expected successes must execute. Positions (A flat, B exactly the requested side and quantity) are checked after successful asserted rolls, excluding the deliberately partial control. Expected rejections must carry the exact error (custom code, `AlreadyProcessed` or `BlockhashNotFound`) and leave **every account the transaction references** (static, lookup-resolved and the tables themselves) byte-identical in data, owner and lamports. The one exception is the fee payer, which must lose exactly the fee (5,200 lamports), or nothing for the two cases that never execute. Planner refusals must refuse for the stated reason. Any miss fails the run.

Each executed transaction is reconciled from account deltas, not from instruction data:

| Check | Result in every executed case |
| --- | --- |
| Wallet lamports = -(fee) - (rent of accounts created) | exact (fresh: -2,848,000 = -5,200 - 2,842,800; existing: -5,200) |
| Gross vault-to-wallet and wallet-to-vault transfers (executed token CPIs) = signed withdrawal and deposit; wallet delta = withdrawn - deposited; vault delta = its negative; no other nonzero TransferChecked movement | exact (roll: 0 net; two-step: +/-19.966848 USDC per step) |
| DEX `vaultBalance` = vault token amount, and C+I+R+F+B = V | exact |
| Sum of (capital + locked margin) over touched portfolios = change of DEX `totalCapital` | exact |
| Last fill price per market = matcher return slot after execution | exact |
| Trader value change = K-index settlement of pre-existing legs + spread transfer at each fill against that market's mark - fees of fills that increase the position | difference -3 to 0 atoms in every executed case; tolerance 2 per fill + 2 |

Per-fill prices come from simulating every prefix of the transaction that ends with that fill, in the exact state the transaction meets. Executed quantities come from the trader's leg deltas per market. Prices are quantity-weighted over all executed fills.

Fees, from the pinned Core (`Kernels.lean:1021-1028`, `:1127-1134`, `:1177-1246`): an opening fill (mode 0) charges 10 bps of mark notional to both sides, a hand-off inside mode 4 charges the opening buyer, and a reduce (mode 1) is free. In a roll, the trader pays the fee on the reopen only (4,080 atoms on the main long roll). The LP pays the other half (8,160 total to rewards).

## 2. Split planner

`plan_fills` (unit-tested) shapes each leg from the LP state and matcher capacity:

| Situation | Fills |
| --- | --- |
| Increasing fill for the LP (LP flat or on the far side) | mode 0, up to max fill and up to max inventory (otherwise the plan is refused) |
| Reducing fill for the LP, trader opening | mode 4, at most the LP inventory |
| Reducing fill for the LP, trader closing | mode 1 (flag = position side), at most the LP inventory |
| Trader closing while the LP increases | mode 4 (flag = trade direction) |
| Any leg above max fill | several fills; more than 4 per leg is refused |

The unit tests cover both directions, a flat and a positioned LP, quantity smaller than, equal to and larger than the LP inventory, per-fill capacity, the inventory cap, the fill limit and zero quantity. Every fill gets a nonzero limit 100 bps beyond its simulated price. If the close simulation, the per-fill quote simulation or the final simulation fails, the planner returns no executable roll plan: "stale price" refuses at the close simulation with 300. Naive shapes appear only as labeled controls built with `unchecked`.

Executed planner cases:

| Case | Close fills | Open fills | Bytes | CU |
| --- | --- | --- | --- | --- |
| Main roll | 1 x mode 1 | 1 x mode 0 | 843 | 27,957 |
| 1,000k position above max fill | mode 1 555,555 + mode 1 444,445 | mode 0 555,555 + mode 0 444,445 | 905 | 43,016 |
| LP A netted to 100k and LP B long 200k (split close and split open together) | mode 1 100k + mode 4 300k | mode 4 200k + mode 0 200k | 913 | 44,835 |
| LP A short 600k, close 400k (smaller than inventory) | mode 1 400k | mode 0 400k | 843 | 27,709 |
| 700k reopen above B's max fill | mode 1 700k (A boosted) | mode 0 555,555 + mode 0 144,445 | 874 | 35,774 |

Controls in the same states (rolled back, exact codes): a single close against 100k LP inventory gives 926, a mode-0 open against LP inventory gives 103, a single mode-4 open gives 926, and a single 700k open gives 926. With the final assertion removed, the 700k open commits only 555,555. The assertions are load-bearing.

## 3. Withdrawal policy

Withdrawal = simulated post-close free capital - cushion. Cushion = sum over close fills of the rounded-up |simulated price - limit| x quantity, plus 2 atoms per fill, plus a funding cushion of 0 (funding is zero in Generation 2). In Generation 2 the post-close capital depends only on the execution prices: settlement to the new mark plus the spread transfer from that mark equals execution price minus the old settlement mark, and the close itself is fee-free for the closer. The tested cushion covered the sampled in-limit moves under these fixture assumptions.

| Case (instructions planned, then state changes before signing and submission) | Outcome | Cushion (USDC) | Residual left on A (USDC) |
| --- | --- | --- | --- |
| Exact withdrawal (no cushion), FEED -0.3% | rejected 108, rolled back | 0 | – |
| Cushion, FEED -0.3% | executed | 0.039959 | 0.027972 |
| Cushion, FEED -0.6% | executed | 0.039959 | 0.015985 |
| Cushion, FEED -0.9% | executed | 0.039959 | 0.003998 |
| Cushion, FEED -1.5% (beyond the limit) | rejected 130 (limit), never 108 | 0.039959 | – |
| Cushion, two-fill close (1,000k), FEED -0.6% | executed | 0.099913 | 0.039969 |
| Cushion, landing 60 slots later, no move (funding check) | executed | 0.039959 | 0.039959 (no accrual) |

Main rolls leave 0.040 USDC on A (1% of notional at the 100 bps tolerance), claimable later. Not tested: nonzero funding (Generation 2 has none), fills exactly at the limit price, and rounding beyond two fills.

## 4. Insufficient liquid profit, reached through instructions

Core realizes a winner's positive PnL only when the market's realized pool covers all pending winner PnL, or through insurance fronting, which Generation 2 has switched off (`Kernels.lean:646-688`, `maxFrontBps` 0). A loser's payment reaches the pool only when the loser's leg is settled. State built with instructions only: trader T long 400k; trader Y opens short 400k (planner mode 4; LP A goes flat); FEED rises 1% per round for 6 keeper-cranked rounds; nobody refreshes Y. T's gain is credited to `posPnl` but stays pending.

| Case | Outcome | Numbers |
| --- | --- | --- |
| Roll that withdraws liquid + pending capital | rejected 108, full rollback | simulated liquid 19.946061, pending 0.120296 USDC |
| Planner roll (withdraws liquid capital only) | executed, 835 bytes | B reopened 400k; A keeps 0.040850 capital and 0.120296 pending profit |
| Recovery afterwards: anyone refreshes Y and T (permissionless `RefreshLeg`), then T withdraws (signed) | executed | 0.120296 realized into T's capital, pending 0; 0.161146 withdrawn |
| Roll that also refreshes Y (counterparty refresh before T) | executed, 875 bytes (+32 for Y's portfolio) | pending 0; the profit moves with the roll |

So the roll works with unsettled profit. The product must either show the pending amount as staying behind on A, with a later claim, or add the losing counterparties' refreshes, which costs 32 bytes per counterparty plus a few for the instruction. Finding the counterparties needs an index of positioned portfolios per market.

## 5. Independent-release candidate

The estimate derives the destination correctly: seeded portfolio = `create_with_seed(wallet, seed, Core B)`, the `createAccountWithSeed` owner is Core B, the vault is the PDA under Core B, and Core, DEX, vault, adapter, matcher and Launch IDs are all new. It is still an **estimate**: 910 bytes (one fill per leg), 980 (two-plus-two fills with LP refresh), 1,020 (plus a counterparty refresh), 946 (one combined table).

What blocks execution with Generation 2 binaries: Core, Adapter and Matcher are identity-free (the draft and release builds have identical hashes) and could be loaded at new IDs, with a market assembled from their own instructions. But the only position assertion is Launch op 17. Its `checkCoreOwner` compares owners with the compiled `CORE_PROGRAM` constant (`AssertPosition.lean:14-21`, called at `:37` and `:41`). Launch also bakes Core, DEX, adapter, matcher and quote mint (`perpup_launch_terms.rs`). The Generation 2 Launch assertion used here is bound to its configured Core, so this client composition cannot verify a destination on another Core, and section 2 shows a roll without the final assertion commits partial fills.

## 6. Economics: what a roll costs

True cost = the side-adjusted difference between the reopen price on B and the close price on A, on the rolled quantity, plus the fees the trader pays. Quantity-weighted over all fills. The cross-market mark difference is shown separately; it is part of the price gap.

| Case | Notional (USDC) | Close vs mark A (bps) | Open vs mark B (bps) | Mark B - mark A (bps) | Price gap (USDC) | Trader fees (USDC) | Total cost (USDC) | Total (bps of notional) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Main long roll (A mark lags) | 4.0255 | 11.1 | 36.0 | +124.1 | 0.0692 | 0.0041 | 0.0733 | 182 |
| Main short roll | 3.9743 | 10.9 | 36.0 | -125.9 | 0.0684 | 0.0039 | 0.0723 | 182 |
| Close 400k with LP A 600k (marks equal) | 3.9960 | 10.0 | 36.0 | 0.0 | 0.0184 | 0.0040 | 0.0224 | 56 |
| Split close + split open (marks equal) | 3.9882 | 29.5 | 23.5 | 0.0 | 0.0212 | 0.0040 | 0.0252 | 63 |
| 1,000k, 2+2 fills (marks equal) | 9.9907 | 9.3 | 41.4 | 0.0 | 0.0507 | 0.0100 | 0.0607 | 61 |
| Illiquid-profit roll (after a 6% move) | 4.0848 | 86.2 | 36.0 | +305.3 | 0.1766 | 0.0042 | 0.1809 | 443 |

With equal marks a roll costs about 56 to 63 bps of notional: about 10 bps close spread, about 36 bps open spread at 5 bps FEED confidence, and 10 bps fee on the reopen. The mark difference dominates when the source market has open interest and therefore moves its mark at most 75 bps per crank, while the destination jumps to FEED. In the main scenario A's mark lagged FEED by 124 bps, and the roll realized that lag. Rent for a fresh destination (2,842,800 lamports) and the transaction fee are separate, in SOL.

## Pass conditions

| Condition (issue #2) | Status | Evidence |
| --- | --- | --- |
| Complete fresh-destination roll with one wallet signature | met | executed, 1 required signature |
| At most 1,232 bytes on the supported v0 transport | met in LiteSVM; transport not exercised | 809 bytes with one table (today's transport accepts one), 843 with two; web3.js re-serializes 843 identically |
| Both positions reconcile | met | A flat and B exact asserted on-chain and checked after successful asserted rolls, excluding the deliberately partial control |
| All balances reconcile | met | section 1, exact in every executed case |
| Every failed atomic case leaves the source intact apart from fees | met | all referenced accounts byte-identical; payer -5,200 lamports |
| Partial fill rolls back | met | 926 on both sides; controls show partial commits without assertions |
| Long and short; fresh and existing destination | met | 8 executed rolls |
| Partial fills on either side | met | sections 2 and the controls |
| Insufficient liquid profit | met | section 4, reached through instructions, with recovery |
| Stale prices | met | planner refuses (300); unchecked send rejected (300) |
| Changed matcher context | met | 131, rolled back |
| Measurements: bytes, instructions, accounts, tables, signatures, compute, withdrawn collateral, reopened quantity, slippage, residual profit | met | `results/results.json` |
| Wallet rejection | not tested | no wallet driven; nothing is signed or sent |
| Interrupted submission | partly tested | duplicate delivery (`AlreadyProcessed`) and expired blockhash rejected; the web journal and reconcile flow (`wallet-transport.js`) not run |
| Wallet transport sends the roll | not tested, open | out of scope here |
| Roll into a release with its own Core | not met (estimate only) | section 5 |
| Two-step fallback available | met in the harness | 498 + 669 bytes, one signature each; not implemented in the web app |

**Still open:** wallet transport (one table today, two needed for the 843-byte layout or a combined table), journal recovery across an interrupted roll, a real-wallet run including wallet-injected instructions (margin 212 to 423 bytes), Devnet lookup-table activation, an executed roll into a release with its own Core, nonzero funding, and fills exactly at the limit.


## Test fixtures and injected state

- **Keys:** all keys are synthetic local test keys, generated for local simulation, with no live signing credentials required. The publisher, keeper and trader keys are deterministic, derived by SHA-256 from fixed labels (the publisher label is the Generation 2 test fixture's). Curve buyers and additional LPs use random keys.
- **Injected state:** The harness directly seeds the quote mint, selected token accounts, DEX allocation and lookup tables, controls the clock and funds test wallets locally. Program instructions create the vault and market state.

## All cases

| Case | Kind | Expected | Outcome | Pass | Bytes | Margin | Ix | Accounts (static + lookup) | Tables | Sigs | CU | Fills (close / open) | Error |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| long, fresh destination [two ALT] | roll | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 27957 | close m1Sx400000 / open m0Bx400000 | – |
| long, fresh destination [one ALT] | roll | Ok | executed | yes | 809 | 423 | 15 | 26 (10 + 16) | 1 | 1 | 27957 | close m1Sx400000 / open m0Bx400000 | – |
| short, fresh destination [two ALT] | roll | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 27990 | close m1Bx400000 / open m0Sx400000 | – |
| short, fresh destination [one ALT] | roll | Ok | executed | yes | 809 | 423 | 15 | 26 (10 + 16) | 1 | 1 | 27990 | close m1Bx400000 / open m0Sx400000 | – |
| long, existing destination [two ALT] | roll | Ok | executed | yes | 675 | 557 | 13 | 25 (9 + 16) | 2 | 1 | 26717 | close m1Sx400000 / open m0Bx400000 | – |
| long, existing destination [one ALT] | roll | Ok | executed | yes | 641 | 591 | 13 | 25 (9 + 16) | 1 | 1 | 26717 | close m1Sx400000 / open m0Bx400000 | – |
| short, existing destination [two ALT] | roll | Ok | executed | yes | 675 | 557 | 13 | 25 (9 + 16) | 2 | 1 | 26750 | close m1Bx400000 / open m0Sx400000 | – |
| short, existing destination [one ALT] | roll | Ok | executed | yes | 641 | 591 | 13 | 25 (9 + 16) | 1 | 1 | 26750 | close m1Bx400000 / open m0Sx400000 | – |
| long 50k, fresh destination [two ALT] | roll | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 27971 | close m1Sx50000 / open m0Bx50000 | – |
| long, fresh, no lookup table (compiled only) | estimate | too large | too large | yes | 1271 | -39 | 15 | 26 (26 + 0) | 0 | 1 | – | – | – |
| naive single close of 1,000k (planner bypassed) | control | Err(Custom(926)) | rejected | yes | 874 | 358 | 16 | 26 (10 + 16) | 2 | 1 | – | close m1Sx1000000 / open m0Bx555555+m0Bx444445 | ix(7, Custom(926)) |
| planner: 1,000k > max fill, split close and split open | roll | Ok | executed | yes | 905 | 327 | 17 | 26 (10 + 16) | 2 | 1 | 43016 | close m1Sx555555+m1Sx444445 / open m0Bx555555+m0Bx444445 | – |
| naive single close against 100k LP inventory | control | Err(Custom(926)) | rejected | yes | 882 | 350 | 17 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m4Bx200000+m0Bx200000 | ix(7, Custom(926)) |
| naive mode-0 open against LP B inventory | control | Err(Custom(103)) | rejected | yes | 882 | 350 | 17 | 26 (10 + 16) | 2 | 1 | – | close m1Sx100000+m4Sx300000 / open m0Bx400000 | ix(15, Custom(103)) |
| naive single mode-4 open against LP B inventory | control | Err(Custom(926)) | rejected | yes | 882 | 350 | 17 | 26 (10 + 16) | 2 | 1 | – | close m1Sx100000+m4Sx300000 / open m4Bx400000 | ix(16, Custom(926)) |
| planner: split close (LP A 100k < 400k) + split open (LP B long 200k) | roll | Ok | executed | yes | 913 | 319 | 18 | 26 (10 + 16) | 2 | 1 | 44835 | close m1Sx100000+m4Sx300000 / open m4Bx200000+m0Bx200000 | – |
| planner: close 400k with LP A short 600k | roll | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 27709 | close m1Sx400000 / open m0Bx400000 | – |
| naive single 700k open (planner bypassed) | control | Err(Custom(926)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx700000 / open m0Bx700000 | ix(14, Custom(926)) |
| naive 700k open, final assert removed | control | Ok | executed | yes | 796 | 436 | 14 | 25 (9 + 16) | 2 | 1 | 27133 | close m1Sx700000 / open m0Bx700000 | – |
| planner: 700k reopen split by B max fill | roll | Ok | executed | yes | 874 | 358 | 16 | 26 (10 + 16) | 2 | 1 | 35774 | close m1Sx700000 / open m0Bx555555+m0Bx144445 | – |
| planner: stale price | planner | refuse at close simulation failed with Custom(300) | refused before submission | yes | – | – | – | – | – | – | – | – | close simulation failed: ix(2, Custom(300)) |
| stale price, sent anyway (unchecked) | control | Err(Custom(300)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m0Bx400000 | ix(2, Custom(300)) |
| exact withdraw, feed -0.3% after planning | withdraw policy | Err(Custom(108)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m0Bx400000 | ix(8, Custom(108)) |
| cushion, feed -0.3% after planning | withdraw policy | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 28029 | close m1Sx400000 / open m0Bx400000 | – |
| cushion, feed -0.6% after planning | withdraw policy | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 28027 | close m1Sx400000 / open m0Bx400000 | – |
| cushion, feed -0.9% after planning | withdraw policy | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 28015 | close m1Sx400000 / open m0Bx400000 | – |
| cushion, feed -1.5% after planning | withdraw policy | Err(Custom(130)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m0Bx400000 | ix(6, Custom(130)) |
| cushion, 2-fill close, feed -0.6% after planning | withdraw policy | Ok | executed | yes | 905 | 327 | 17 | 26 (10 + 16) | 2 | 1 | 43621 | close m1Sx555555+m1Sx444445 / open m0Bx555555+m0Bx444445 | – |
| cushion, landing 60 slots later, no move | withdraw policy | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 27486 | close m1Sx400000 / open m0Bx400000 | – |
| illiquid profit: withdraw liquid + pending | roll | Err(Custom(108)) | rejected | yes | 835 | 397 | 14 | 26 (10 + 16) | 2 | 1 | – | close m4Sx400000 / open m0Bx400000 | ix(7, Custom(108)) |
| illiquid profit: planner withdraws liquid capital only | roll | Ok | executed | yes | 835 | 397 | 14 | 26 (10 + 16) | 2 | 1 | 28334 | close m4Sx400000 / open m0Bx400000 | – |
| illiquid profit: recovery (keeper refreshes Y then T, T withdraws) | recovery | Ok, pending fully realized | refresh true, withdraw true | yes | – | – | – | – | – | – | – | – | None None |
| illiquid profit: roll also refreshes the losing counterparty Y | roll | Ok | executed | yes | 875 | 357 | 15 | 27 (11 + 16) | 2 | 1 | 29631 | close m4Sx400000 / open m0Bx400000 | – |
| keeper cranked B first (same slot) | roll | Err(Custom(126)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m0Bx400000 | ix(9, Custom(126)) |
| changed matcher context on B | roll | Err(Custom(131)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m0Bx400000 | ix(13, Custom(131)) |
| feed +5% after planning (beyond 1% limits) | roll | Err(Custom(130)) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | close m1Sx400000 / open m0Bx400000 | ix(13, Custom(130)) |
| resend: first delivery | roll | Ok | executed | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | 27957 | close m1Sx400000 / open m0Bx400000 | – |
| resend: identical second delivery | roll | Err(AlreadyProcessed) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | – | AlreadyProcessed |
| expired blockhash | roll | Err(BlockhashNotFound) | rejected | yes | 843 | 389 | 15 | 26 (10 + 16) | 2 | 1 | – | – | BlockhashNotFound |
| two-step long: step 1 (close + withdraw) | step | Ok | executed | yes | 498 | 734 | 9 | 18 (7 + 11) | 1 | 1 | 14388 | – | – |
| two-step long: step 2 (deposit + reopen) | step | Ok | executed | yes | 669 | 563 | 8 | 19 (8 + 11) | 2 | 1 | 13869 | – | – |
| two-step short: step 1 (close + withdraw) | step | Ok | executed | yes | 498 | 734 | 9 | 18 (7 + 11) | 1 | 1 | 14394 | – | – |
| two-step short: step 2 (deposit + reopen) | step | Ok | executed | yes | 669 | 563 | 8 | 19 (8 + 11) | 2 | 1 | 13896 | – | – |
| estimate: no compute-unit price instruction | estimate | fits | fits | yes | 831 | 401 | 14 | 26 (10 + 16) | 2 | 1 | – | – | – |
| estimate: both markets already cranked | estimate | fits | fits | yes | 789 | 443 | 13 | 21 (9 + 12) | 2 | 1 | – | – | – |
| estimate: 8-character seed | estimate | fits | fits | yes | 819 | 413 | 15 | 26 (10 + 16) | 2 | 1 | – | – | – |
| estimate: independent release B | estimate | fits | fits | yes | 910 | 322 | 15 | 31 (12 + 19) | 2 | 1 | – | – | – |
| estimate: 2+2-fill composite (independent B, LP-B refresh, 2+2 fills) | estimate | fits | fits | yes | 980 | 252 | 18 | 31 (12 + 19) | 2 | 1 | – | – | – |
| estimate: 2+2-fill composite + counterparty refresh | estimate | fits | fits | yes | 1020 | 212 | 19 | 32 (13 + 19) | 2 | 1 | – | – | – |
| estimate: 2+2-fill composite, one combined table | estimate | fits | fits | yes | 946 | 286 | 18 | 31 (12 + 19) | 1 | 1 | – | – | – |

## Not tested, and why

- **Real wallets, wallet rejection, wallet-injected instructions:** no browser wallet was driven.
- **Journal and reconcile flow of the web app:** not run. Interrupted submission is covered only by duplicate delivery and an expired blockhash.
- **Devnet:** no RPC, landing rate or lookup-table warm-up.
- **A release with its own Core program:** estimate only (section 5).
- **Nonzero funding:** not available in Generation 2 markets.
- **Fills exactly at the limit price. Four-fill shapes remain unmeasured.**
- **Exit-mode or paused matchers, ADL, wind-down and resolved markets.**
- **Release-profile Launch and FEED:** the draft builds are used because the release FEED bakes the real Devnet publisher key. Core, Adapter and Matcher are the release ELFs (hashes in `run.sh`).
- **Runtime fidelity:** LiteSVM 0.18.2 with the 258-gate mainnet feature set of the pinned runner.
