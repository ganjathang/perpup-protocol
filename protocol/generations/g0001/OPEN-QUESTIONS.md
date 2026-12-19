<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1: open questions

Part A lists every decision [SPEC.md](SPEC.md) had to make that the scope decision for Generation 1 does not settle, most important first, with the options and a recommendation. The specification already contains the recommended option, so each item is a confirmation or a change request. Where the scope decision was silent, the more liberal option that still protects funds was taken. Part B lists every fact about upstream or the runtime that the specification relies on and that could not be confirmed from source.

The scope decision in short, for reference: (1) Launch takes the vault role: it owns the Core portfolio of each market; the upstream Vault is not used; Core, Matcher and Oracle Adapter are unmodified; curve shares are the only LP token; (2) redemption is pro rata, with the rest as lock lots that are paid when capital is released, the same lock fraction for every holder, and (decided later) payment pro rata among all locked holders; (3) later deposits through Launch at the current share value, after fee settlement and with no profit pending; (4) no exit right that stops a market; (5) the spread stays in the pool, the trading fee is split between pool and treasury by a fixed ratio settled before every deposit and redemption; (6) accepted and disclosed: the locked part can stay locked while positions are open, grows with the price and remains at risk. Unchanged from the earlier scope: target tiers of 10,000 to 1,000,000 USDC plus a Devnet test tier; capacity from the signed pool depth; no price band; price floor and lot scaling; buffer seed; records per pool; relaunch by epoch; the Devnet-only release profile; wallet-first trading with `AssertPosition`.

## A. Decisions made in the specification

### A-1. Decided on 19 December 2026: one settlement per lock epoch

Decided by the owner: pro rata among all locked holders, not in order of arrival. Two forms satisfy that.

| Form | Rule | Holder's worst case | Complexity and review state |
| --- | --- | --- | --- |
| Single settlement (this branch, SPEC 10.5) | Locks are recorded one for one as lots of a lock epoch. Once the pool is flat and no profit is pending, one withdrawal; each lot is paid `floor(P x b / U) - floor(P x a / U)` | Nothing is paid before the pool is flat. A small position keeps it from being flat at little cost to its holder. In eligible states (no ADL, fresh feed, enough margin, fills covering the whole inventory, no pending profit afterwards) a holder can take the pool's inventory over, on the pool's side, and settle in the same transaction; otherwise it waits for the market's end | Two 128-bit divisions; the payments of an epoch sum to exactly the amount withdrawn. No index, no remainder, no unit conversion, no cap |
| Partial releases (branch `gen1/spec`) | A cumulative index credits every release to all positions in proportion to units | Paid step by step as the reserve falls; a unit cap can stop partial releases, and rounding can leave quote in the escrow for good | 128-bit index, per-position fractions, remainder rules, unit conversion at joining; two reviews found stranded quote and ownership shifting to incumbents when a lock is split, and both recommended the single settlement |

The owner selected single settlement for Generation 1. Its cost is waiting time, which is disclosed; the other form's cost is accounting that two review rounds could not clear.

Points inside the single settlement that can be changed without touching the rest: whether a lot's rent is returned at collection (specified: no account is ever closed), and whether settlement requires `residual = 0` (specified) or tolerates pending profit worth less than one atom to the locked shares.

### A-2. Provisional terms: spread, trading fee, pool share of the fee, reserve multiple

The Team accepted these values on 19 December 2026 for Devnet trials. Calibrate them against the total cost for a trader before release. Specified, all marked provisional in `spec/terms.json`:

| Term | Value | Alternatives considered |
| --- | --- | --- |
| Matcher base spread | 15 bps | 10 (cheaper than most venues, thin for the inventory risk at 30 % margin), 25 (costlier than the previous generation's 30 bps fee once the fee is added) |
| Core trading fee | 10 bps per opening side | 6 (the earlier draft), 30 (the previous generation) |
| Pool's part of the trading fee | 80 % | 100 % (no treasury income from trading), 50 % |
| Reserve multiple | 5 x initial margin | 1 (Core's own minimum: a redeemed pool would be liquidated by the next adverse step), 10 (the Matcher's entry rule; locks about 22 % at full inventory) |

Total cost for a trader at these values, without skew, impact, surcharges and confidence pad (SPEC 9.1): 35 bps to open against the pool, 3 bps to close, 38 bps round trip; of that the pool receives 34 and the treasury 4. Two users trading directly pay 10 bps each when opening, 80 % to the pool. The previous generation charged 30 bps per opening side.

Recommendation: as specified, to be confirmed by the Matcher test matrix (A-14) and an economic check (B-14). The values are compiled constants; changing one after release means a new generation.

### A-3. Caps: the smaller of a tier fraction and a depth fraction, or the depth fraction alone

Points 2 and 3 of the scope decision can be read two ways. The design material contains both.

| Option | Rule | Effect |
| --- | --- | --- |
| a (specified) | `riskBase = min(target, 15 % of depth)`; inventory, open interest and fill caps are 1/15, 4/45 and 1/90 of it | Caps scale with the tier (point 2) and are limited by the signed depth (point 3): inventory at most 1 % of it, open interest at most 1.34 %, a single fill at most 0.17 %. A pool that grows by later deposits gains no capacity beyond the tier's caps |
| b | `riskBase = 15 % of depth` only | Capacity grows with deposits up to the depth limit (upstream's own check keeps initial margin within 10 % of equity). A fresh pool on deep pools can carry about 30 % of its equity as inventory instead of 6.67 %, which is four and a half times the risk per LP dollar of the previous calibration |

Recommendation: a. It satisfies both sentences literally and keeps the relative risk both reviewers preserved. Option b is the more liberal one for capacity; choosing it means changing one line of section 8.2 and the tier table.

### A-4. RecoverOrphan is kept, restated

One consultation kept a whole-receipt recovery, one cut it. There is no receipt any more. Specified: when no share and no locked share exists after graduation, `RecoverOrphan` pays what the pool can pay now to a treasury account, repeatedly. Without it, a pool whose shares were all burned would hold quote no instruction can move. It divides nothing and prices nothing, so the earlier objection (a caller choosing a partition) does not apply. Alternative: cut it and accept stranded quote in that case. Recommendation: keep.

### A-5. Smaller rules of the pool

- **Settlement before resolution when possible.** On 19 December 2026 the Team chose to prefer a single transaction with `SettleFees` immediately before `ResolveMarket`. Settlement must never be mandatory for exits. If unavailable, keep direct resolution accessible and disclose the effect. Anyone can still resolve first. With zero carry and five outstanding fee atoms, settlement first credits four to the pool. Resolution first credits none because the terminal reward can include the unused buffer and swept remainder. The program cannot distinguish those proceeds from fees.
- **The split's remainder is carried** in the curve (`feeCarry`), so the totals do not depend on who settles how often. It costs one field and makes `SettleFees` write the curve.
- **A redemption that gives up less than one atom of pending profit proceeds;** one that gives up more needs the holder's flag. A deposit is refused while any profit is pending.
- **Deposits only while the market is Active,** and with an open position only in a slot with an oracle update (upstream's strict mode).
- **A zero payment needs the holder's flag,** also when it only converts shares into a lock lot, and when it burns shares worth less than one quote atom for nothing.
- **The curve is the owner of the pool portfolio** and the mint authority of the share mint; the reward authority is its own PDA.
- **Donations are gifts.** A direct Core deposit into a pool portfolio or a burn of shares raises everybody else's value and gives no claim.
- **"Holder" is whoever the Token program accepts** for the burn: the owner of the token account or a delegate within its allowance. A delegate can redeem to a destination of its choice and set both flags.

### A-6. Graduate reads the market feed only

The previous Launch re-checked the two venue records (venues differ, agreement, freshness, the feed is their aggregate). Specified: FEED alone enforces the pair rules and stores the round's signed slot and both depths in the market feed; Launch checks the feed's freshness at graduation and the migration window, and creates the market at exactly the feed price. Two accounts less in Graduate and in the evidence-carrying Buy, and one place where the evidence rules live. What is lost: a Graduate no longer fails because a record was updated after the last aggregate. Recommendation: as specified.

### A-7. Relaunch by curve epoch, a mint state account, market feeds per lot exponent

Not in the scope decision; needed because a feed outage, a price outside the domain and bad debt that uses up the buffer each end a market permanently. Specified: curve PDA `("curv", mint, epoch)`; a mint state account per mint holding the newest epoch; `Relaunch` after the previous market is resolved or closed; the market feed PDA includes the lot exponent so that a later epoch can use another price scale (a token that fell a thousandfold could otherwise never be relaunched in this generation). Alternative: one curve per mint as before, with every wind-down final for the generation. Recommendation: as specified; it changes PDA seeds and cannot be added later.

**Open point: the lot exponent of a relaunch.** `Graduate` accepts any fresh market feed of the mint. During a change of lot exponent two feeds are fresh for up to 60 s and the caller of `Graduate` picks one; a market on the retired feed winds down at once. Specified: a publisher rule (no change of exponent while a curve of the mint is at its target or its market is live), stated as a limit in SPEC 7.5 and 13. An on-chain rule needs one of: a single market feed per mint whose exponent FEED may change only while the mint state says no market is bound (changes the feed PDA, the mint state and guarantee G-020), or a per-mint scale account read by `Graduate` and written by `Aggregate` (one more account in the publisher's transaction: 1,200 bytes with a compute-unit limit, which still fits). Recommendation: decide before freeze; the single-feed variant is the cleaner one.

### A-8. No lockup, no deposit cap, no minimum deposit in the pool

Specified: a depositor can redeem in the same slot (the round trip returns at most the deposit, G-013); there is no cap on pool size and no minimum beyond "mints at least one share atom". Alternative: a lockup of some slots against short-lived liquidity. Recommendation: as specified.

### A-9. Minimum maintenance margin 0.01 USDC

Options: 10,000 atoms (specified) or 100,000 atoms (0.10 USDC). It only has to be far above one atom so that rounding cannot drain a position; the buffer seed covers real dust shortfalls. The lower value keeps small positions possible and makes dust legs cheaper to open, which matters for the wind-down work per portfolio. Recommendation: 10,000, confirmed by the liquidation tests on the upstream executables before the build input is frozen.

### A-10. What "depth" is

The programs see one number per observation. Specified: the sum of the two pools' signed depths, and an inventory cap of at most 1 % of it (the round-trip cost against the vault, about 0.75 to 1 %, is the break-even of pushing both pools). Not specified because it is publisher policy: how depth is measured for concentrated-liquidity pools (which price range, which side), a per-pool floor, pool age, and when the publisher refuses to sign because depth fell far below the level the caps assumed. These calibrations have not been validated economically; they need that before real funds. Recommendation: keep the sum and 1 %; write the measurement rule into the publisher's specification before the first Generation 1 round is signed.

### A-11. The Devnet test tier is 500 USDC

Specified: tier id 0, target 500 USDC, compiled into Devnet builds only (a build for another cluster refuses id 0). It equals the previous generation's target, so rehearsal numbers carry over and the web acceptance needs 500 Devnet USDC. Alternative: a smaller target (for example 50 USDC). Recommendation: 500.

### A-12. Anyone can reset and re-tier a curve without holders; an orphaned reserve goes to the treasury

The tier is chosen at Open by whoever opens first. Specified: while the share supply is 0, `ResetEmptyCurve` (permissionless) sets a tier and sends any reserve left in the escrow to the treasury; a Buy into a reserve without holders is refused. Without the re-tier, opening every popular mint with an unsuitable tier would cost a griefer only rent. The beneficiary of an orphaned reserve was decided (treasury); the alternative for the pre-graduation case was the next buyer, which the specification excludes. What remains: a buyer, with a purchase of any size, fixes the tier for as long as shares stay outstanding, and after graduation for good (if all shares are sold or burned before graduation the curve can be reset and re-tiered again); under A-1 option a the tier limits the caps. A minimum first purchase would not price this out (the round trip costs under 2 % of it); letting the caps follow depth alone (A-1 option b) would make the tier matter less. Recommendation: as specified, with the limit stated in SPEC 6.6.

### A-13. Fixture format and the first check with the second toolchain

Decided: the conformance fixture format follows the upstream port's byte-level fixtures, and the pro-rata redemption is the first pilot (SPEC 20). Open: which upstream revision of the Rattle model the pilot pins, and whether its result is published with the release. Recommendation: pin at the time of the pilot; the pilot is not a release gate.

### A-14. Matcher terms that the design only names

The design asks for a non-zero exit cooldown and non-zero toxic-flow and volatility terms without numbers. Specified, all marked provisional in `spec/terms.json`: cooldown 2,667 slots, toxic-flow cap 50 bps, volatility multiplier 1.0, decay 150 slots. Kept at 60 s: the Matcher's feed age limit (the design proposed 30 s; the Vault uses the same value for withdrawals against an open position, so a lower limit also makes LP exits fail more often at the publisher's cadence). These need the Matcher test matrix (fills at zero, half and full inventory, both directions, with and without a mark-feed gap) before the build input is frozen. Recommendation: treat the numbers as placeholders for that test run; keep 60 s.

### A-15. The full buffer seed regardless of depth

Specified: 0.8 % of the target for every market. Alternative from the design material: `min(0.8 % of target, 12 % of the inventory cap)`, which returns part of the seed to the treasury for markets on thin liquidity. Recommendation: the full seed; it is simpler and a larger buffer harms nobody.

### A-16. Price representation

Specified: signed lot exponent from -9 to 18; price floor 10,000 and ceiling 10^12; migration window [10^7, 10^9). The design gave the floor and the window as examples and an unsigned exponent; a signed one is needed for tokens above about 1,000 USDC per whole token. Recommendation: as specified.

### A-17. Observation message

Specified: 256 bytes as before (so the publisher's transaction budget holds), new domain tag, the DEX program and quote mint fields dropped (both are compiled constants bound by the program id in the message), added: peer pool and venue, lot exponent, depth, signer index, 24 reserved bytes. The peer fields make the aggregated pair a signed fact instead of something the relayer of `Aggregate` chooses. Recommendation: as specified.

Not specified, and a decision: each message names its peer's identity, not its peer's numbers, and there is no round identifier. FEED now orders records and feeds by time (strictly) and Mainnet slot (not decreasing) and accepts an exact repeat without writing. That the two numeric contents of a pair belong together, and that no second version of a message exists for one (pool, Mainnet slot, time), is a publisher rule. Binding it on chain means a pair digest or a round id in the message (the 24 reserved bytes hold 24 bytes of a digest; a full SHA-256 needs a larger message and a re-measured packet). Recommendation: keep the publisher rule for the Devnet profile; make the digest part of the message of a real-funds generation.

### A-18. Smaller choices

- **Rent by syscall.** No Rent sysvar account in any instruction (SPEC 4.3). Recommendation: syscall, with B-2.
- **Exact cap fractions** 1/15, 4/45, 1/90 instead of 667, 889 and 111 bps: they reproduce the previous generation's constants exactly.
- **RecoverOrphan never forfeits** pending profit; it pays free capital only.
- **Error codes.** 907, 908 and the codes of earlier drafts (910, 916 to 918, 923, 924; FEED 1016) are retired and not reused.
- **The unused CreateMarket word** at byte 57 is sent as 0 instead of 10.
- **No account is ever closed** by Launch or FEED.
- **No evidence-carrying Buy.** A reopened curve stays Open at its target until Graduate.
- **Sweep has no source parameter:** it serves the fee escrow only. Quote sent to a curve's escrow after graduation is not recoverable.
- **Surplus in a curve escrow before graduation** is allocated to nobody until `Graduate` (then the holders of that moment) or `ResetEmptyCurve` (then the treasury).
- **DEX verification in Launch,** the **Devnet-only release profile** and **Open's two excluded mints** are as answered in the earlier security review (SPEC 2.1).

### A-21. Indivisible share atoms: disclose (specified) or add a rule

A lock is a whole number of share atoms. While a share atom is worth little this is invisible; where it is worth much, the first of two equal holders can end up with the whole reserve as a lock lot (SPEC 10.4: six share atoms of about 25,000 quote atoms each). How a pool gets there: only through an outside burn of nearly the whole share supply (the burner gives its value to the rest) or a donation of many times the pool. Redemptions and deposits never lower the value per share atom, and raise it only by rounding.

Worst case in quote terms, from bound (3) of G-021: the payments of two equal successive holders differ by less than `2 x (1 + p)` quote atoms, `p` being the value of one share atom.

| Pool | Value of one share atom `p` | Largest difference in payment |
| --- | --- | --- |
| As graduated (200 share atoms per quote atom) | 0.005 quote atom | about 2 quote atoms (0.000002 USDC) |
| Value per share risen 200-fold (by gains or donations of 199 times the pool) | 1 quote atom | 4 quote atoms |
| 99.9999 % of the supply of a pool burned outside Launch | 5,000 quote atoms | about 0.01 USDC |
| The reviewer's case: six share atoms left on 149,999 quote atoms of equity (0.149999 USDC in the whole pool) | about 25,000 quote atoms | 50,001 quote atoms (0.05 USDC), a third of that pool |
| The same burn on a pool of 10,000 USDC: six share atoms left | about 1,667 USDC | up to about 3,333 USDC |

The last row is what matters: the effect scales with the value of one share atom, and a pool reaches such a state only if nearly its whole share supply is burned outside Launch (each burn gives the burner's value to the remaining holders) or it receives a donation of many times its size. Lock lots are recorded one for one and paid by the interval rule, so the settlement adds no rounding of its own beyond one quote atom per lot.

| Option | Rule | Cost |
| --- | --- | --- |
| a (specified) | No rule; the bound and the example are stated | None in code. The difference is liquidity, not value: the holder who locks more holds it as a lock lot at the same value per share |
| b | Refuse `Redeem` (and `Deposit`) while one share atom is worth more than a set number of quote atoms | Blocks exits in exactly the pools where burns or donations happened; a griefer can trigger it by burning or donating |
| c | Lock rounded down and the payment computed from the exact fraction | Equal liquidity, but the redeemer loses up to one share atom of value to the pool instead of keeping it locked |
| d | A share token with more decimals from the start (for example 9 instead of 6) | Moves every bound by the same factor; changes the curve's share arithmetic, its 64-bit supply bound (about 9 x 10^13 atoms of pool instead of 9 x 10^16) and every client |

Recommendation: a. No simple rule removes the effect without blocking exits or taking value, and at any supply a pool reaches without an attacker giving away almost everything it holds, the difference is a few atoms.

### A-20. Wallet-first trading: decided, two points open

Decided by the owner: wallet-first trading in one transaction is enforced by a read-only guard in Launch, `AssertPosition` (SPEC 9.3, G-031), not by a separate execution program and not by the client alone. A separate program would have received the wallet's signer privilege in front of Core for an advantage in liveness only (adaptive retries, withdrawal of the exact balance); it can be added in a later generation. The specified form has two accounts and ten data bytes: no owner account (the trade in the same message binds portfolio to signer) and no flag (the unreduced-market condition is mandatory for a non-flat expectation). The client sequences are in the non-normative [appendix A](APPENDIX-A-WALLET-FIRST.md).

Open, each with a required fixture before the client promise is made:

| Point | Question | Required fixture |
| --- | --- | --- |
| Order size per click | A trade instruction is exact only with `maxQty <= maxFillQty`. An order above the market's fill cap needs several trade instructions in one transaction or several clicks. What is the largest order per click? Recommendation: one fill cap per click on first release; several trade instructions only after the fixture below | A transaction with two and with three trade instructions of the full fill cap in one direction, with the final assertion: bytes, compute units, and the behaviour when the Matcher's inventory or utilisation cap is reached between them |
| Second oracle update in one slot | Settled from source, not executed: Core refuses a second oracle update in a slot with error 126 (`Percolator/Core/SimpleOps.lean:189-192`), and the Adapter crank calls Core without skipping (`Percolator/OracleAdapter.lean:843-859`). A wallet transaction that carries a crank therefore fails when someone cranked the market earlier in the slot. Open: the builder rule (opening trade: skip an update already made in this slot; positioned Redeem: require the mark to match the feed; positioned Deposit: require an update in this slot even if the mark already matches; see Appendix A) and whether a party cranking every slot can keep such transactions from landing | A wallet-first transaction with its crank, sent in a slot in which another transaction already cranked the same market: the result on the pinned executables with and without the crank, and the builder rule that follows |

## B. Facts not confirmed from source

| # | Fact the specification relies on | Status | What settles it |
| --- | --- | --- | --- |
| B-1 | The upstream commit read (`7bc56732`, upstream main on 18 December 2026) qualifies as the pin, and the executable hashes of Core, Matcher and Adapter at the pin | Not established. `spec/cpi.json` carries `null` hashes | Pin qualification: build, upstream proofs, PerpUp tests, cost comparison; then fill the hashes and re-check every cited line |
| B-2 | lean-svm at the pinned revision certifies programs that call the rent syscall | The fix (`f25df95`) is an ancestor of the pinned revision (checked in the lean-svm history). Not tried with a PerpUp handler | Build Open with the syscall under strict certification |
| B-3 | Runtime limits: 1,232 bytes per transaction, invoke height at most 5, and the layouts of the Instructions sysvar and of the Ed25519 instruction | Taken from the previous generation's source, tests and public Solana documentation; not re-verified | The conformance and envelope tests on the target feature set |
| B-4 | `Clock.slot` increases strictly from block to block; `Clock.unix_timestamp` is only used with a 600 s and a 60 s tolerance | Assumed | Runtime documentation; no test here |
| B-5 | The upstream Matcher behaves as its formulas read at the new terms (15 bps base spread, 10 bps fee, non-zero toxic-flow and volatility terms, cooldown), against a portfolio owned by a Launch PDA instead of the Vault's | Formulas and parameter rules were read; the quote body was not executed. The Matcher reads the portfolio, the feed and its context and no Vault account (`OracleAmmMatcher.lean:1239-1279`) | The Matcher test matrix on the upstream executable with a Launch-owned portfolio |
| B-6 | The pool portfolio can only ever hold a leg in its own market | Read: the matcher context allows one market (`OracleAmmMatcher.lean:1266-1268`), and a bilateral trade needs the portfolio owner's signature, which only Launch can give and never gives | A fixture: a `TradeWithMatcher` naming another market against the pool's context is refused |
| B-7 | Core DepositBuffer accepts a PDA depositor whose signature is passed through Launch's CPI | The handler was read; the same pattern (a PDA depositor through a nested Token transfer) works for DepositVault in the previous generation. Not executed for op 24 | The Graduate test on the upstream executables |
| B-8 | At resolution the unused buffer reaches the market reward | Read (`Core/Kernels.lean:120-159`): it moves only once no positive PnL is pending in the market, that is after every winner's ClaimResolved (permissionless). Until then a settlement cannot claim it | A wind-down test that asserts the treasury receives the buffer after the last ClaimResolved |
| B-9 | The leg search Launch uses before ClaimResolved equals Core's | Read (`Core/Kernels.lean:170-179`); stated as a rule in SPEC 9.2 | A fixture with the leg in each slot position |
| B-10 | SPL Token and System instruction encodings in the CPI contracts | InitializeMint2 and the account layout offsets come from the previous generation's Launch source; the others are the standard encodings and were not re-read in lean-svm's helpers | Conformance fixtures against the real Token program |
| B-11 | The publisher's round transaction (two Ed25519 checks, two Observe, one Aggregate) fits a legacy transaction | See B-19: serialized, not sent | See B-19 |
| B-12 | Compute budgets in `spec/cpi.json` | Budgets, not measurements; the previous generation measured about 95,000 units for its Graduate | Envelope tests on the release executables |
| B-13 | Core accepts WithdrawCollateral for a flat portfolio with no trailing account and, with a position, with the market as the one trailing account | Read (`Core/VaultOps.lean:59-88`, `parseStrict7Trail`); not executed | Redeem fixtures with a flat and with a positioned pool |
| B-14 | The economic calibration (1 % of depth, the spread, the buffer seed) makes manipulation unprofitable | Source reading and arithmetic by two reviewers; not validated | Independent economic validation before real funds |
| B-15 | (Now also decides when a lock epoch can be settled before the market ends.) Pending profit of the pool in an Active market can always be realized by permissionless actions (refreshing or liquidating the losing portfolios), and upstream's rounding leaves no permanent pending remainder of an atom or more per large holder | Not established. Even one pending atom in the entire pool blocks settlement regardless of the locked fraction. Read: profit is realized only while the market's realized pool covers all pending positive PnL (`Core/Kernels.lean:655-688`). If a remainder of a whole atom per redeemer can stay pending for good, redemptions of that size need the forfeit flag and deposits are refused for good | LiteSVM on the upstream executables: winners and losers with non-integral PnL, all refreshed; assert the pool's pending profit returns to 0 |
| B-16 | The largest wind-down (a losing portfolio with eight legs in different markets, some bankrupt, all services stopped) completes with permissionless transactions that fit the limits | Not established; `ClearDeadLeg` can need the other markets' legs verified in the same slot (`Core/TradeAndLiqOps.lean:98-119, 403-416`) | The full sequence on the pinned executables with compute units, trace length and bytes asserted |
| B-17 | "Closed" for a market is specified as the complement of "live" (SPEC 4.5). No way was found for an ordinary caller to produce another shape at an authenticated key | Read, not executed | Fixtures: close in the same transaction, close followed by lamport funding, unexpected owner, size or magic at the correct key |
| B-18 | The summed signed depth of two pools is a meaningful capacity measure when liquidity is concentrated, asymmetric, temporary or commonly owned | Not established; one pool may contribute no depth and half the price | The publisher specification (A-10) and venue fixtures with asymmetric and withdrawn liquidity |
| B-19 | The publisher round with the five Aggregate accounts: 1,127 bytes (1,167 with a compute-unit limit, 1,179 with limit and price); with a separate fee payer 1,223, 1,263 and 1,275 | Computed from the legacy message format by a reviewer; not serialized with the release tooling, not sent | Exact-size assertions per payer configuration in the publisher tests |
| B-20 | Solana Devnet genesis hash `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` and Mainnet `5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d` in `releaseProfile` | Written from public documentation without a cluster read (this work made no network call) | `getGenesisHash` against both clusters in the release tooling |
| B-21 | Core DepositCollateral accepts a payer that is a PDA signing through Launch's CPI (fee escrow, curve escrow) and a payer that is the transaction's signer passed on (the depositor) | Read (`Core/VaultOps.lean:36-57`): the payer only has to sign and be the token authority | Graduate, SettleFees and Deposit tests on the upstream executable |
| B-22 | Launch's port of the upstream Vault's pricing conditions refuses wherever the Vault or Core would, for the predicates they share (Launch is stricter in the places SPEC 10.2 names) | Not established; the port is specified in SPEC 10.2 from a reading of `PercolatorVault.lean:656-763, 795-830` | The differential test of G-023 against the pinned Vault executable |
| B-23 | The integer bounds of G-021 (one call; a split of k calls: at most k share atoms more locked, at most k x (1 + p) less and less than 1 + p more paid, never above the first Q; two equal successive holders: payments less than 2 x (1 + p) apart, locks less than 2 + 1/p) hold for all reachable states | Reviewer counterexamples refuted tighter wordings and are regression tests; a reviewer's search of about a million exact comparisons, including full-width inputs, found no violation of the bounds now stated. Not proven | The lemmas of G-021 and G-022; executable fixtures with a positioned pool |
| B-24 | The classic SPL Token program skips the authority check of `Burn` for a token account whose token owner is the System program or the incinerator | Confirmed from the Token program's source by two reviewers (the check is on the token account's owner field at offset 32); not re-read here (no network), and not verified against the Token executable on Devnet | Fixtures for Sell and Redeem with such source accounts on the target Token program |
