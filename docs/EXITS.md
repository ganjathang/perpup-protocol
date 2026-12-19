<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Exit paths

LP shares can be redeemed without PerpUp: with any wallet, any RPC endpoint and the [client](../client/README.md). One case is limited: while the vault holds an open position in a live market, a claim needs a transaction the client does not build, depends on a market feed at most 60 s old, and can take out only part of the capital ([C](#c-market-live)). The holder then waits for the vault to be flat or uses the wind-down ([B](#b-market-without-price-updates)). This page gives the path for each state. Traders close positions and withdraw collateral through Percolator's own instructions, which the client does not expose. Instruction formats are in [SPECIFICATION.md](SPECIFICATION.md) and [ACCOUNTS.md](ACCOUNTS.md), error codes in [ERRORS.md](ERRORS.md).

| State | Path |
| --- | --- |
| Curve open | [A](#a-before-migration): sell |
| Curve frozen and not migrating | [A](#a-before-migration): reopen after 600 s, then sell |
| Market live | [C](#c-market-live): claim while the vault is flat; otherwise wait, build the transaction by hand, or B |
| Market live, no price updates | [B](#b-market-without-price-updates): wind down, resolve, claim |
| Market closed | [D](#d-market-closed): claim |

Setup for the commands below. A command simulates unless `--send` is given; `resolve-market` prints its plan instead, because its steps depend on each other.

```sh
K="$HOME/.config/solana/id.json"                      # Solana CLI key file
M="JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN"        # token mint of the curve
OWNER="$(solana address -k "$K")"
node client/perpup.mjs curve "$M" --owner "$OWNER"   # phase, reserve, frozenAt, balances
```

## A. Before migration

```sh
node client/perpup.mjs reopen "$M" --keypair "$K" --send    # only if the curve is frozen
node client/perpup.mjs sell "$M" all --keypair "$K" --send
```

- **Sell** (Launch op 3) pays `output − fee`. The last outstanding share takes the whole reserve. A sale that would pay zero fails with 911; `--accept-zero` burns dust shares on purpose.
- **Reopen** (Launch op 5) takes one account, the curve, and moves no funds. Anyone can send it once `reopenAt` has passed in cluster time; before that it fails with 909. A reopened curve does not freeze again unless someone buys the last amount with valid price evidence; until then, or until it graduates, shares can be sold.

## B. Market without price updates

When the market's mark is older than 2,667 slots, anyone can wind the market down. `portfolios` prints the slot from which this is possible.

```sh
node client/perpup.mjs portfolios "$M"                                  # portfolios with a leg in this market
node client/perpup.mjs resolve-market "$M" --keypair "$K" --send        # wind down and resolve
node client/perpup.mjs claim "$M" all --min-quote 0 --keypair "$K"      # simulate: prints the payout
node client/perpup.mjs claim "$M" all --min-quote "$MIN_QUOTE" --keypair "$K" --send   # MIN_QUOTE from the simulation
```

`resolve-market` runs these Core instructions in order and can be repeated after an interruption, because it continues from the state on chain:

| Step | Instruction | Note |
| --- | --- | --- |
| 1 | StartWindDown (op 14) | Fails with Core 105 before the staleness limit. Irreversible |
| 2 | ClearDeadLeg (op 13) per portfolio with an open leg in this market | Settles each open leg at the frozen mark; a flat leg is skipped (Core would refuse it with 121) |
| 3 | ResolveMarket (op 16) | Once open interest, basis and active legs are zero. Core enforces no waiting time. The client waits ten slots on its own when it started the wind-down itself |
| 4 | ClaimResolved (op 17) per portfolio | Core 125 means already settled or the leg is gone; such a step is not sent |

Then `claim` (Launch op 7) settles the accrued fees through the fee splitter, burns the shares and pays `floor(vaultShares × capital / totalShares)`. The last holder takes the whole remaining receipt.

`claim` is built only for a flat vault portfolio without unsettled PnL:

- While the vault's leg is still open (before its ClearDeadLeg), `claim` refuses and says so. Let `resolve-market` finish first. A hand-built claim at this point carries RefreshLeg and the 22-account Claim without an Oracle Adapter crank: the Adapter refuses a market that is not active, and the Vault asks for no feed in wind-down; the capital limits of C still apply.
- A cleared leg can carry positive PnL that is not vault capital. ClaimResolved after resolution credits its funded part to capital, at most the pending amount and possibly nothing. The Vault pays a claim from capital alone, so shares claimed before that take no part in what is credited. `resolve-market` runs ClaimResolved for every portfolio, the vault's included, so a claim after it is complete. If the vault's PnL is still unsettled in wind-down or on a resolved market, `claim` refuses and names the step that settles it (`resolve-market`, or `claim-resolved` once resolved). `--forfeit-pnl` claims at once without that PnL.

**Limitations**

- A portfolio with an open leg in this market and legs in other markets may need a RefreshLeg of each of those legs in the same transaction as its ClearDeadLeg (Core checks the other legs when the settlement leaves a shortfall). The client does not automate this and stops on the conservative side: `resolve-market` lists such portfolios and stops before ResolveMarket. Try `clear-dead-leg --portfolio` for each listed portfolio first: it succeeds when the other legs are flat or the settlement leaves no shortfall. Only if it is refused does the portfolio need a transaction with the RefreshLeg instructions and the other markets as trailing accounts, which the client does not build. The single-step commands `start-wind-down`, `clear-dead-leg --portfolio`, `resolve` and `claim-resolved --portfolio` cover the remaining steps. This case is not covered by the rehearsal.
- `portfolios` and `resolve-market` use `getProgramAccounts`, which some public endpoints restrict.

## C. Market live

```sh
node client/perpup.mjs claim "$M" all --min-quote "$MIN_QUOTE" --keypair "$K" --send
```

Pass a share amount instead of `all` to redeem part. Run it once with `--min-quote 0` and without `--send` to see the simulated payout and the compute units.

**Flat vault.** While the vault portfolio holds no position, the claim is the 20-account Claim and has no further condition. This is the only claim the client builds by default (`--with-legs`, below, is the manual form). It reads the vault portfolio and the market first and prints any positive PnL of the vault that is not capital; in an active market that does not stop the claim (the payout is a share of capital only).

**Vault with a position.** While the vault portfolio itself holds a position (its net position against all traders; traders whose positions offset each other leave the vault flat), `claim` refuses to build a transaction and prints the reason and these options:

1. **Wait** until the vault portfolio is flat (`portfolios "$M"` shows its leg), then run `claim` again.
2. **Build the transaction yourself.** The upstream Vault pays against an open position only if the vault's leg was refreshed in the slot of the claim, after the latest oracle step, and, in an active market, the mark equals the price of a feed at most 60 s old. The reliable construction is one transaction that carries, in this order, the instructions below (in wind-down without instruction 1); [`rehearse.mjs`](../rehearsal/rehearse.mjs) (journey 5) sends exactly this.

   | Order | Instruction | Library builder |
   | --- | --- | --- |
   | 1 | Oracle Adapter crank (active markets only; Core allows one oracle step per slot) | `build.adapterCrank(ids, m, feed)` |
   | 2 | Core RefreshLeg of the vault portfolio | `build.refreshLeg(ids, m, m.portfolio)` |
   | 3 | Claim, 22 accounts: the 20 plus the matcher context and the market feed | `build.claim(ids, holder, c, m, treasury, shares, minQuote, feed)` |

   `claim --with-legs` builds instruction 3 alone, for a caller who adds 1 and 2 to the same transaction, and skips the client's checks. On its own it is normally refused by the programs while the vault holds a position, but not always: it executes when another transaction refreshed the leg in the same slot and the mark is aligned, and when the shares redeem no vault share (`--accept-zero`). With `--send` it then burns the shares.
3. **Wind the market down** (B) once its mark is stale.

**Limits of a claim against an open position.** These are rules of the unmodified Vault, Core and Oracle Adapter. Equity is free capital plus locked maintenance margin.

Preparation and freshness, checked before any capital (the crank and RefreshLeg of a hand-built transaction can also fail on their own before Claim starts):

| Condition | Refusal |
| --- | --- |
| Another transaction stepped the oracle in the same slot as the crank | Core 126; send again |
| The vault's leg is stale or no longer matches the market: not refreshed in the slot of the claim, refreshed before an oracle step of that slot, or its entry price or cached margin differ | Core 122 |
| Active market: the market feed is older than 60 s. The claim then depends on the publisher; if it stays silent, the exit is B | Adapter 300 |
| Active market: the mark does not equal the feed price. One crank moves the mark by a bounded step (at most 75 bps), and a refused transaction keeps nothing, its crank included | Vault 509 |

Capital, checked in this order:

| Condition | Refusal |
| --- | --- |
| The payout exceeds the vault portfolio's free capital | Core 108 |
| The remaining equity would be below the initial margin of the open position | Core 107 |
| The initial margin would exceed one fifth of the remaining equity. This is the binding limit: five times the initial margin stays in the vault | Vault 510 |

A vault position of any size puts the vault into this state, and it lasts while the vault portfolio holds a position. Earlier holders can be paid while five times the initial margin stays behind. A smaller or closed vault position, more capital in the vault, or a wind-down (B) may then allow later claims, each still subject to the remaining equity, the free capital and the claim's minimum; none of them guarantees a payout.

## D. Market closed

Anyone may close a drained, resolved market (Core op 19) once its accrued reward is zero. Claims keep working: Launch skips fee settlement for a closed market and the Vault pays from a flat portfolio.

## Failure codes

| Code | At | Meaning | Action |
| --- | --- | --- | --- |
| 909 | Reopen | 600 s not yet passed | Wait |
| 903 | Sell, Claim | Payout below the caller's minimum | Recompute the minimum |
| 911 | Sell, Claim | Payout rounds to zero | Combine holdings or pass `--accept-zero` |
| 808, 806 | Claim, Crank | Wrong treasury or recipient account | Use the canonical accounts, as the client does |
| Core 105 | StartWindDown | Mark not yet stale | Wait for 2,667 slots |
| Vault 510 | Claim | The initial margin of the vault's position would exceed one fifth of its remaining equity | Claim fewer shares, wait until the vault's position is smaller or closed, or wind down |
| Core 108 | Claim | The payout exceeds the vault portfolio's free capital | As for 510 |
| Core 107 | Claim | The remaining equity would not cover the initial margin | As for 510 |
| Vault 509 | Claim | The mark does not equal the feed price | Crank the Oracle Adapter until it does, in separate transactions, or wait |
| Adapter 300 | Claim | The market feed is older than 60 s | Wait for an observation; without the publisher, wind down |
| Core 122 | Claim | The vault's leg is stale or no longer matches the market | Put RefreshLeg into the transaction, after the latest oracle step (C) |
| Core 126 | Claim | Another transaction stepped the oracle in this slot | Send again |
| Core 118 | ResolveMarket | A leg was not cleared | ClearDeadLeg for the missing portfolio |
| Token "account is frozen" | Any | The quote token issuer froze an account | None ([TRUST.md](TRUST.md)) |

## Test coverage

| Path | Exercised by the [rehearsal](../rehearsal/README.md) |
| --- | --- |
| A | On the release executables |
| B, portfolios with legs in one market | With fixture identities |
| B, portfolios with legs in several markets | No |
| C, flat vault | With fixture identities |
| C, vault with a position: the hand-built transaction, and Core 108 for the last holder | With fixture identities, by `rehearse.mjs` itself, not by the client command |
| C, refusals 107, 122, 126, 300, 509 and 510; the claim refusals of the client | No; the codes are read from the upstream source at the pin, the client's refusals are unit-tested |

B and C need a graduated market, and graduation needs price evidence signed by the publisher key compiled into FEED. The rehearsal therefore runs them on a build with a fixture publisher key.
