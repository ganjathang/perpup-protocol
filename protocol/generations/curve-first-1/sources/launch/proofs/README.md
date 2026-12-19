<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Launch proofs (curve-first-1)

Lean 4 proofs about `../Launch.lean`, imported unchanged, on lean-svm `3a065765` and Lean 4.36.0 (pins: `protocol/upstream-pins.json` `next`).
Levels: **(S)** a statement about a definition of `Launch.lean` under lean-svm's source semantics (`SolanaM = SvmState → SvmStep`); **(M)** a statement about a function written in these files. **Nothing here is about compiled code**; the lean-svm compiler is trusted, not proved.
An (M) result says something about the program only through the (S) theorem named in its row, and only about the fields and guards that theorem states.

**Reproduce:** `protocol/generations/curve-first-1/build.sh --verify-upstream` (Lean 4.36.0 on `PATH`) is the one command for the generation; `check.sh <launch stage> <lean-svm lib>` reruns only these proofs. `check.sh` runs, in order:
1. a heuristic lint, `../../../proof-source-audit.mjs`, as a fast pre-check (also run by `build.sh` on the splitter's proof files);
2. Lean on every module in its list, refusing any `.lean` file outside it;
3. the authoritative Lean audit `AuditCore.lean`, which inspects the elaborated environment. It collects axioms transitively for every constant and allows only `propext`, `Classical.choice` and `Quot.sound`. It rejects `axiom`, `opaque`, `unsafe`, `@[implemented_by]` and `@[extern]` declarations and `∃ x, P x → Q x` conclusions, and requires the module set to equal the files on disk;
4. `audit-selftest.sh`, which shows that the audit rejects one deliberately bad module per known bypass.

Options that weaken checking (`set_option debug.*`) are visible only to the lint. Each compiled file is recorded, and the generation coverage gate (`proof-coverage.mjs`) takes its checked list from that record.
The summary line reports a theorem count that includes Lean's generated helper lemmas; it is not a coverage measure.

## Assumptions (hypotheses, never proved here)

- `StackOk s` is exactly `1024 ≤ stackSp ≤ 0x300000000`. `InInput p n` is `0x300000000 ≤ p` and `p + n < 2^64`. The `Layout` structures require those spans for the curve data, instruction data, supply and escrow fields, and supply and escrow fields disjoint from the curve data. `handleClaim_settlement` also assumes `stackSp ≤ arr` and `arr + 224 < 2^64`. Agave's serializer is not modelled.
- `SvmState.cpiHandler` is arbitrary. Balances after CPIs come only from the program's own post-call checks. `Solvency.TokenNoWrap` (escrow + spend and supply + shares below 2^64) is a hypothesis of `buy_link`. The claim model's exact decrements are modelling assumptions, not hypotheses of any source theorem.
- The Clock sysvar is the state's `unixTimestamp` field. `checkPriceEvidence` appears only as one opaque step of `handleGraduate`; nothing about evidence is assumed or proved.

## Statements

W = premises witnessed by a kernel-evaluated run. Q = outcome predicate (and layout) witnessed on fabricated states; run premises not witnessed; execution evidence is the LiteSVM suite `rehearsal/launch/launch_tests.rs`.

| Theorem | Says | Level | Witness |
|---|---|---|---|
| `Arith.buyFee_ceil` | fee brackets the exact 95-bps fee; positive spend pays at least one fee atom | M | numeric control |
| `Arith.buyOutput_le_exact`, `buy_spend_fee_le`, `buy_reserve_le_target` | shares ≤ exact amount; modelled spend + fee ≤ amount; reserve + spend ≤ target (given reserve < target) | M | numeric |
| `Arith.sellOutput_le_exact`, `sellNet_le`, `sellFee_spec`, `sellNet_eq_zero_iff` | non-last output ≤ exact amount; net ≤ gross; fee is the nominal ceiling for gross ≥ 2; net 0 iff gross 0 | M | numeric control |
| `Arith.roundTrip_noProfit`, `roundTrip_noProfit_of_cases`, `roundTrip_bound` | modelled buy-then-sell: net < amount if supply > 0, or (sufficient, not necessary) if reserve = 0; always net ≤ spend + orphaned reserve | M; no composed two-run source theorem | arithmetic premise tuple (not an `Inv` state) |
| `BuyLink.buyCore_spec` | successful `buyCore`: signer, Open, guards, spend/shares/fee as Arith, tracked post-values (escrow, supply in wrapping addition); fee delivery and buyer credit not specified | S | Q |
| `Sell.handleSell_spec` | successful `handleSell`: signer, Open, amount, dust, slippage, accounting guards, tracked post-values; fee delivery and seller credit not specified | S | Q |
| `Solvency.inv_opened`, `inv_buy`, `inv_sell`, `inv_externalBurn`, `inv_donate`, `sellOutput_covered`, `sellAll_covered` | the model invariant covers buyStep, sellStep, supply reduction and escrow donation before graduation; sale quotes ≤ reserve; model sale sequences pay ≤ reserve | M | model states |
| `Solvency.sell_link`, `buy_link`, `inv_after_handleSell`, `inv_after_buyCore` | conditional source preservation: a successful `handleSell`/`buyCore` moves the five tracked fields exactly by sellStep/buyStep | S | Q |
| `StateMachine.handleReopen_spec` | every successful Reopen satisfies the listed preconditions (Frozen, frozenAt + 600 ≤ clock) and postconditions (Open, reopened, frozenAt 0, other bytes above sp and other fields unchanged); not enabledness | S | W (`reopen_run_ok`, `reopen_witness`, no signer in the state); 1 s earlier refused |
| `StateMachine.handleOpen_gate`, `handleGraduate_gate`, `handleClaim_gate` | success ⇒ payer signed and writable (Open, Graduate); Graduate: Open/Frozen, reserve = target; Claim: holder signed, Graduated | S | none |
| `StateMachine.handleGraduate_post`, `graduate_refused_when_graduated` | Graduate leaves the phase byte Graduated; a Graduated phase excludes a successful Graduate | S | none |
| `Dispatch.entrypoint_accepts_only`, `entrypoint_rejects`, `entrypoint_sell` | every successful source entrypoint execution uses one of these opcode/account-count alternatives: 0, 1 (9/12), 3, 5, 6, 7 (20/22); other alternatives cannot succeed; opcode 3 runs `handleSell` after collecting 9 accounts | S | `entrypoint_rejects` premises witnessed (opcode 2); no successful-run witness |
| `Claim.claimBurn_le_exact`, `claimBurn_last`, `claim_ratio_monotone`, `claimBurn_le_held`, `claimAll_covered` | rounding against the claimant, last-holder sweep, ratio monotone; claim sequence results concern a model that assumes exact receipt and LP-supply decrements; no handler-to-model transition equation is proved | M | numeric control; dust sequence (model only) |
| `Claim.handleClaim_burn` | success ⇒ 0 < amount ≤ supply, flags ≤ 1, no pending request, dust guard on `claimBurn`; does not identify the burn passed to the Vault | S | none |
| `Claim.handleClaim_settlement` | slot 15's key matches the stored market; from an existential computation state, `marketClosed` succeeds, and either reports closed or a successful `cpiSettleFees` execution exists. Execution ordering, settlement effects, redemption pricing and closed ⇒ no crank are absent | S | none |

## Boundary cases

Round trip at supply 0 (`Arith.roundTrip_profit_counterexample`, kept deliberately). If every share was burned directly through the Token program while reserve remains, the next buyer holds the whole supply, and selling it takes the last-holder branch, paying out the whole reserve. Instance: reserve 10 USDC, buy of 1,010,000 atoms, sale nets 10,895,990. This is an arithmetic example; reachability and ownership are not established by this theorem. `roundTrip_bound` caps the modelled gain at the orphaned reserve.

## Not proved

- Anything about compiled code; concrete successful runs of `handleSell`, `buyCore`, `handleClaim`, `handleGraduate`, `handleOpen` or `entrypoint` (only Reopen has one).
- No source initialisation theorem for `opened`; no whole-entrypoint or multi-transaction invariant (Graduate moves the escrow into the Vault and leaves the reserve field; Claim is outside the model); no source refinement for external burns, donations or claim sequences; no recipient-credit specification; no proof that `marketClosed` corresponds exactly to authoritative Core closure; no composed two-run round trip.
- Freeze exactly at target (`handleBuy` after `buyCore`). Missing: TransferChecked and MintTo CPIs leave the caller's stack array unchanged (lean-svm `sysInvokeSignedC_preserves_non_writable` instantiated for them).
- Open refuses an existing curve. Missing: the frame of `sysTryFindProgramAddress` (writes only its two stack outputs); a draft elaborates too slowly at the case split on the SHA-256 PDA search.
- Graduated is terminal across Claim's CPIs (missing: `sysInvokeSignedC_preserves_foreign_account_data` instantiated for them); closed market ⇒ no splitter call.
- Permissionlessness as a universal statement; Graduate's CPI chain; price-evidence authenticity (FEED); Vault redemption value; exit liveness under contention.
