<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Three questions a trader asks

Core, Adapter and Matcher are the unmodified upstream programs (`percolator-lean` `6655750bab02`, `lean-svm` `82b05a61`,
Lean 4.36.0). `TraderFacts.lean` joins their theorems. It adds no model and changes no program.

## What is the most I can lose?

Liquidation can consume your entire shared free balance, this position's locked margin and unpaid profit, but cannot take other
positions' locks or wallet tokens.

Limits:

- The free balance is shared by all markets of your portfolio. Money you did not mean for this position can be used by it.
- A bankrupt position leaves no debt: what is missing comes out of the market's buffer as far as it reaches.
- Proved for the liquidation instruction. For losses that another instruction settles (price refresh, trade), only the kernel
  function is covered (`loss_split`), and no joined theorem says that those instructions leave your other positions alone.
- SOL (lamports) and fees of transactions you sign yourself are outside these statements.

## Do I get my profit?

After resolution, a successful claim credits your funded share, rounded down, and cancels the remainder.

The share is `min(funded, all pending profit) / all pending profit`. For positive profit and positive total pending profit, you get less than your profit exactly when the funded
amount is smaller than all pending profit.

Limits:

- Only free balance can be withdrawn. Pending profit cannot.
- How much pending profit becomes free balance while the market is still active is not covered here.
- `claim_after_resolution` assumes that the claimed market still carries the ratio that resolution wrote. A successful claim keeps
  it (upstream); no theorem used here says it for every other instruction.
- A claim that succeeds is described. That the last claim succeeds is not proved
  (`op17_claimResolved_constructive` excludes it), and no witness of it is given here.

## Can my position be closed although it is healthy?

A healthy sole active position resists liquidation, but wind-down or deleveraging can still affect it, and a healthy portfolio
can contain a liquidatable position.

Core judges the portfolio and the single position separately (upstream `Core/Impl/LiquidateDsl.lean`, `handleLiquidateDsl`):

- **Portfolio health** is free balance plus every position's lock and counted profit against the sum of the maintenance margins.
  Profit counts only from a market that is active and current (upstream #337). Health is measured after settlement. Open
  positions marked bankrupt contribute neither locks nor profit to portfolio equity.
- **Position health** is free balance plus this position's lock and pending profit against this position's margin.
- **Takeover.** Needs the price loss to be covered, and then: the portfolio is below maintenance, or the position is below half of
  its own margin, rounded down (upstream #366). A position that covers its own margin is left alone while another one is below
  its own (upstream #338).
- **Bankruptcy closing.** The price loss exceeds free balance, this lock and this pending profit. Portfolio health is not tested,
  so unpaid profit in another market does not protect the position (upstream #336). Collecting enough profit first can
  prevent it, but cannot stop anyone from being faster.
- The other positions keep their locked margin in both cases.

Further limits:

- **Wind-down.** When a market winds down, anyone may clear its positions (upstream `ClearDeadLegSettlesAndClears`).
- **Auto-deleveraging.** A bankruptcy on the other side can reduce the effective size of your position.
- The margin is 16.67 % of the value at Core's price, at least 0.01 USDC, before any deleveraging. A price older than 9,000 slots
  is refused.

## Theorems

| Theorem (`PerpUpG0003.Trader`) | Says | About | Upstream basis |
| --- | --- | --- | --- |
| `bankruptcy_takes_free_balance_and_one_position` | Free balance to zero, one position closed, others unchanged, only the fee leaves the vault, buffer pays the rest, frame | compiled `dispatch`, Liquidate mode 0 | `liquidateMode0BankruptcySafety_proved` |
| `takeover_touches_one_position` | Frame; only the fee leaves the vault; the only other portfolio changed belongs to a signer | compiled, mode 1 | `liquidateMode1TakeoverAndPartial_proved` |
| `loss_split` | Loss = exactly pending profit, then free balance, then this lock, then shortfall | kernel function | `settleFirewallLoss_spec` |
| `claim_credits_the_funded_share` | Exact credit, rounded down; when it is less than the profit | compiled, ClaimResolved | `claimResolvedPayoutAndSolvency_proved` |
| `claim_after_resolution` | On the same market, the ratio is `min pool total / total` | compiled, two instructions | plus `resolveMarketTransitions_proved` |
| `healthy_single_position_is_refused` | Healthy single position: refused, nothing changes | compiled, Liquidate | `liquidateRejectsHealthyOrStale_proved` |
| `single_position_hypotheses_satisfiable` | The hypotheses of the row above hold on upstream's healthy chain | witness | `liqHlth_setup` |
| `resolution_then_claim_satisfiable` | All hypotheses of `claim_after_resolution` hold together | witness | `op16`, `op17` constructive |
| `maintenance_margin_R1` | Upstream's margin formula with R1's numbers, side not cut | definition | `liqLegMmNat` |
| `stale_price_is_refused` | Price older than 9,000 slots: refused | compiled, Liquidate | `liquidateRejectsHealthyOrStale_proved` |

Not restated here because upstream already says it: the per-leg healthy rejection for several positions
(`op12_rejects_healthy_perLeg_or_stale`), withdrawal limited to free balance (`withdrawCollateralBooksAndOwner_proved`), that a flat
account can withdraw (`op7_flat_withdraw_exists`, classic Token program) and the authorisation of trades
(`tradeAuthSolvencyAndFrame_proved`).

## Assumptions

- The market fields `mmBps`, `minMm` and `maxStaleness` carry the R1 values (`../../PerpUpG0003/Policy.lean`). The Verifier requires
  them at graduation; that no instruction changes them is upstream's `mktRulesFrozen`, stated per operation.
- Upstream's transaction setup (`LocalTxSetup`, `AgaveTxBounds`, `Live`, `VaultLive`) and, for liquidation frames, a Core program id
  that is not Token-2022.
- Non-vacuity: upstream's witness theorems are replayed for the liquidation, resolution and claim statements. The two witnesses of
  our own use upstream's test chains and accounts, which do not carry R1's market values.
- No witness: `loss_split`, `maintenance_margin_R1`, `stale_price_is_refused` with the R1 values, the last claim.

## Check

```bash
check.sh <percolator-lean at the pin, built> <lean-svm at the pin, built>
```
