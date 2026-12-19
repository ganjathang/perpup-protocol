<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1, appendix A: wallet-first transactions (not normative)

This appendix describes how a client builds the three wallet-first transactions around `AssertPosition` ([SPEC.md](SPEC.md) section 9.3, guarantee G-031). Nothing here is a rule of the programs; a client that builds its transactions differently changes its own guarantees, not the protocol. Upstream references are to Percolator Lean at the commit [SPEC.md](SPEC.md) names. Sizes come from a serialization of synthetic transactions with the previous generation's instruction builders (one signature, both compute-budget instructions, a crank, the existing lookup-table layout); nothing was sent, and the bytes and compute of `AssertPosition` are estimates until the builder fixtures of G-031 measure them.

## What the user signs

One transaction, one signature. The position after it is exactly the side and quantity on the review screen, or nothing changed but the network fee. The wallet is debited the fixed deposit amount of quote and never more (network fee and, on the first trade, the rent of the portfolio account come on top and are shown separately); the price is no worse than the limit; a close returns at least the stated amount.

## Rules for every sequence

- Every trade instruction has `maxQty <= maxFillQty` of the market's Matcher (a constant per market, fixed at Graduate) and a limit price other than 0.
- The last instruction that touches the position is `AssertPosition(portfolio, market, expected side, expected raw basis)`. Trade and assertion name the same portfolio and market.
- Whenever the portfolio exists before the transaction, an `AssertPosition` of the starting position stands before the trades, also when that start is flat. The final assertion alone fixes the end state; only together with the starting assertion (or a portfolio created in the same transaction) does it say that the order filled exactly: without it, a changed start and a clipped fill can reach the same end. Exception: in a market reduced by ADL a non-flat start cannot be asserted (925); see the close-only journey below.
- No instruction after the final assertion changes the position or the market's open interest. A `WithdrawCollateral` after it is fine.
- Mode 0 where it is available. A mode 0 fill with `maxQty <= maxFillQty` is the whole quantity or fails (the reducing branch refuses mode 0, the increasing branch has hard caps and no clip; `OracleAmmMatcher.lean:1046, 1091-1099`). It is not available when the Matcher holds inventory on the side the taker wants; then mode 4, which clips to that inventory and never flips it. An order that crosses the Matcher's inventory is two trade instructions in the one transaction (the reducing part, then the rest), because one `TradeWithMatcher` refuses two legs of one market (`Core/TradeAndLiqOps.lean:553`). A crossing order succeeds when both requested fills are available at execution; if the Matcher's inventory moved so that either is clipped, the final assertion fails the transaction.
- `RefreshLeg` needs an existing leg (`Core/TradeAndLiqOps.lean:92-96`): each refresh in the sequences below is present only when that portfolio has a leg in that market. Legs in other markets are refreshed as upstream requires; the assertion covers this market only.
- Crank rules differ by what follows. An opening trade needs the market's oracle fresh (`Core/Kernels.lean:956`): the transaction carries an Adapter crank unless the oracle was already updated in the current slot. A pool `Redeem` with a position needs the mark equal to the feed (a `SettleLocked` runs on a flat pool and needs no feed): no crank when it already is, the slot's first crank otherwise. A positioned pool `Deposit` needs an oracle update in its own slot: it carries the slot's first crank, or lands after one. In every case a second oracle update in one slot fails (Core 126), and with it the transaction ([OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-20).
- A failed transaction is quoted again and signed again. Recovery of an unknown outcome is by the original signature, never by signing a second time blindly.

## The three sequences

| Journey | Instructions, in order | Accounts | Legacy bytes | Version-0 bytes |
| --- | --- | --- | --- | --- |
| First trade | compute budget; System `CreateAccountWithSeed` of the 976-byte portfolio (wallet as payer and base, so no second signer); Core `InitPortfolio`; Adapter crank when needed; Core `DepositCollateral(shortfall)` unless the shortfall is 0 (Core refuses a zero amount); Core `RefreshLeg` of the pool's position when it has one; Core `TradeWithMatcher`; `AssertPosition(expected end)` | 18 | 901 | 782 |
| Later trade with a shortfall | compute budget; `AssertPosition(expected start)`; Adapter crank when needed; `RefreshLeg` of the trader's and the pool's legs; `DepositCollateral(shortfall)` unless it is 0; `TradeWithMatcher` (two instructions for a crossing order); `AssertPosition(expected end)` | 17 | 741 | 622 |
| Close and return | compute budget; creation of the wallet's quote token account if missing (idempotent); `AssertPosition(expected start)`; Adapter crank when needed; `RefreshLeg` of both portfolios; closing `TradeWithMatcher` (mode 1); `AssertPosition(flat)`; Core `WithdrawCollateral(W)` unless `W` is 0 (Core refuses a zero amount) | 19 | 815 | 665 |

The byte counts are without `AssertPosition`. Estimated addition: about 48 bytes for the first assertion in a version-0 message (the Launch program key cannot come from a lookup table; portfolio and market are already in the message) and about 15 for a second. Measured compute of the upstream parts in a rehearsal of the previous generation: 10,649 units for crank and opening trade, 10,885 for crank, refreshes and closing trade, 1,800 for a deposit, 2,225 for a withdrawal. The combined transactions are untested.

## Shortfall and return

- **Shortfall.** The deposit is a fixed amount computed at quote time from the collateral the portfolio already has. The promise is "never more than this", not an exact shortfall computed on chain. After a failed transaction nothing was deposited.
- **Return on close.** `W` is the free capital the simulation shows after the close, less a tolerance derived from the close's limit price. Core fails the whole transaction if free capital is below `W` or the remaining legs would be under-margined (`Core/VaultOps.lean:91-94`): "at least W", like the minimum of a swap. A result better than the bound leaves the difference as free capital in the owner's own portfolio; only the owner can withdraw it, the next trade uses it first, and the client offers to collect it. There is no assertion on a largest leftover, which would turn harmless dust into failures.
- **Pending profit.** Profit that is not yet realized stays pending on the flat leg and is not part of `W`; the client says "may be collected later"; nothing guarantees that it is ever realized.
- **Close-only fallback.** If the simulation shows that the withdrawal could keep the close from succeeding (other legs, a stale market), the client sends the close with its assertions and no withdrawal, and says so before the signature.
- **Close in a market reduced by ADL.** A non-flat expectation cannot be asserted there (925), so opening and partial reduction are not offered with this promise. A full close is its own journey: no starting assertion, the closing trade, `AssertPosition(flat)`. Its promise is weaker and is worded so: "your position is closed, or nothing happens"; no quantity is stated.
- **A close can fail for three different reasons, and the client tells them apart before it offers a retry.** (1) The Matcher refuses because the market feed is stale or too wide: it requires a fresh, confidence-valid feed before it quotes a reducing fill (`OracleAmmMatcher.lean:945-955`); leaving out the withdrawal or splitting the trade does not help, only a new price does. (2) The Matcher holds too little opposing inventory: the fill is clipped and the final assertion fails; the client offers the size that is available, or a close in steps. (3) The withdrawal fails (free capital below `W`, other legs): the client offers the close without the return.

## The pool side

The counterparty of these trades is the pool portfolio a curve owns (SPEC section 10). A trader's transaction never touches Launch's pool instructions: it refreshes the pool's leg through Core like any leg, and the trading fee it pays is settled into the pool later by anyone (`SettleFees`) or by the next deposit or redemption. The price a trader sees contains the base spread of 15 bps and the 10 bps trading fee the pool pays for opening, and the trader pays its own 10 bps (SPEC 9.1); the review screen states the total.

## Taking over the pool's inventory to settle a lock epoch

A holder of lock lots who does not want to wait for the last position against the pool to close can, in eligible states, take the pool's inventory over (SPEC 10.5). The direction is the pool's own: pool long `q`, the holder buys `q` and ends long; pool short `q`, the holder sells `q` and ends short. One transaction: Adapter crank as for any opening trade; Core `RefreshLeg` of the pool's leg and of the holder's legs, before the trade; `DepositCollateral` of the margin; one `TradeWithMatcher` in mode 4 per fill cap until the pool's inventory is covered (with `AssertPosition` of the holder's expected end position); `SettleLocked`. It fails when a fill is clipped, when the market is reduced by ADL, when the price is outside the Matcher's band, when the holder's margin is short, or when the pool has pending profit afterwards. The holder then carries the position. This is client work, its size and compute are not measured, and nothing in the programs does it for the holder.

## Not decided

Two points are open and listed in [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) A-20: the largest order per click relative to `maxFillQty`, and what an Adapter crank inside a wallet transaction does when the oracle was already updated in the same slot.
