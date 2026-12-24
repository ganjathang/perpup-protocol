<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 3 proofs: what a user can ask

To check these proofs in your browser, open [ProofTab](https://prooftab.perpup.fun/).

Each answer starts in plain words; the exact statement and its limits follow. Each answer is taken from the README of the program it is about; that README has the full statement, its assumptions and what
is not proved. Everywhere: the theorems are about the Lean functions of the programs (or, where said, a model), not the compiled
binary; an order to Core or the Token program is not proof that it is carried out; a failed transaction is assumed to change
nothing. Paths are relative to `../sources/`.

## Known gap

Five assumptions say what a called program leaves alone: `Undisturbed`, `Shielded`, `KeysKept`, `Shields` and `LeftAlone`. Within
each one's own conditions they cover arbitrary memory and calls, invalid account lists included. The default handler of the
pinned runtime model does not satisfy them for invalid lists. The theorems stay valid as conditional statements, but a result
that uses one of the assumptions is not yet established for that handler. Affected are:

- Curve: `sweep_runs`, the recorded reserve in `sell_runs` and `buy_runs`, and the account addresses in every theorem that uses
  `Stable`, `reset_runs` included;
- Wrapper: among others `settle_runs`, `settle_locked`, `execute_deposit`, `execute_redemption` and `cancel_whole`, and the use of
  the history in `LpReach.lean` for real runs.

Questions 1 to 3, 5, 7 and 10 use such results directly, question 6 uses them through the history.

The runtime model checks the account list before a program's call runs and limits what is written back. The proof for the calls
these programs make is missing. We know of no input that makes a program break these results.

## 1. Can someone take my money?

We checked who can move pool funds and where they go. Some of these checks still rely on reading the code. Anyone you authorize
to sell your shares can choose where the proceeds go.

The curve's sale, purchase, reopening, recovery reset and sweep do only what is listed and ask the Token program only for the
listed movements; every place where the pool program orders money out is listed with who may send it and who receives it.

- Limits: some rows of those lists are read in the source and marked open; who may burn shares is the Token program's decision, so
  a delegate you approved can sell and choose the receiving account.
- Theorems: `sell_runs`, `buy_runs`, `reopen_runs`, `reset_runs`, `sweep_runs` in `curve/proofs/CurveHandlers.lean`
  (`curve/README.md`); `withdraw_runs`, `move_runs` in `wrapper/proofs/`, and the table "Every order that moves money out" in
  `wrapper/README.md`.

## 2. Does my withdrawal go to me?

Direct withdrawals, refunds and collections go to an account registered to you. Some payments stay owed to you until you collect
them.

When you take out, collect or cancel, direct payment orders name a destination whose token owner field matches your recorded
wallet or signing holder.

- Limits: some amounts can stay owed for later collection; the deposit's rest and shares assume `KeepsOwner`; you must not have
  given someone else a spending right over the account. Selling on the curve is different: the signer of the sale names the
  receiving account.
- Theorems: `collect_request`, `collect_request_owner`, `collect_locked`, `cancel_request`, `redeem_resolved`,
  `execute_redemption_owner` (`wrapper/README.md`, "Can someone else take my money?").

## 3. Can I be paid less than I accepted?

When a purchase, sale, deposit or active-market withdrawal goes through as priced, it respects your minimum. That withdrawal also
respects your limit on unpaid profit you give up. A deposit that does not go through can be returned.

A sale on the curve, a deposit and a redemption from a pool succeed only within the limits you named: the sale pays at least
your minimum, a purchase gives at least your shares, a deposit at least `minOut` shares, a redemption pays at least `minOut`
and gives up at most `maxForfeit`.

- Limits: a sale's zero payment needs explicit acceptance; a redemption may return your shares or keep part of them locked
  instead of paying; `minOut` of a redemption from a closed market is outside the pool model; the price of a trade in the market
  is not covered.
- Theorems: `sell_runs`, `buy_runs` (`curve/README.md`); `execute_deposit`, `execute_redemption`, `deposit_no_dilution`,
  `executed_redemption` (`wrapper/README.md`).

## 4. Can an old price be used against me?

Priced pool deposits, withdrawals and market starts require a price reported as recent. Trades can use a price that lags
the market, and closing a position can still be possible without a recent price update.

Deposits and redemptions, when priced, and the start of a market require a reported price time at most 60 s old or 30 s ahead
and a reported signing slot at most 286 slots old; with a threshold of two an accepted round carries two matching
observations with different signer bits, whose signing times may differ.

- Limits: signers can agree on a wrong price; times are what the reports say; no single theorem joins signature and accepted
  round across transactions; **trades are protected less** (publication age and confidence only, read in upstream code, not
  proved here); closing a market reads no price.
- Theorems: `executeLpRequest_current` (`wrapper/proofs/LpFreshness.lean`), `assertGraduation_fresh`
  (`verifier/proofs/VerifierFreshness.lean`), `observe_writes`, `aggregate_accepts`, `accepted_two_signers`, `publish_shows`
  (`feed/README.md`).

## 5. If I cancel, do I get everything back?

A successful cancellation returns your full deposit or all your withdrawal shares, at once or as a claim. A successful collection
pays that claim in full. That a collection always goes through is not proved.

You cannot always cancel: while the market is active and a price qualifies, only you can cancel, after 3,429 slots without an
accepted, adopted or candidate round or from request age 411,429 slots (about 24.8 hours on Mainnet, 27.3 on Devnet).

- Limits: this bounds when you may cancel, not when you are paid; that a cancellation you may send succeeds is not proved, and
  no successful run is constructed; a claim is collected into a usable account of yours; Solana and the Token program are
  trusted to carry out the orders.
- Theorems: `cancel_eligible`, `cancel_whole`, `cancel_then_collect`, `cancel_once` (`wrapper/proofs/LpCancel.lean`;
  `wrapper/README.md`, "Who may cancel, and when").

## 6. Is money there for everyone who has not collected after a settlement?

The pool's records cover everyone still owed money after a settlement. That the tokens are there is a separate question these
proofs do not answer.

Over every history of one pool, the unpaid counter covers all uncollected lots of settled epochs together, and no range is
collected twice.

- Limits: only under the assumptions of "One pool over a history" (every other instruction leaves the pool's words, records and
  lots alone, checked by reading the source); not a statement about token balances.
- Theorems: `reached_follows`, `holders_covered`, `unpaid_is`, `collected_le`, `lots_apart` in `wrapper/proofs/LpReach.lean`;
  `settle_locked`, `collect_drawn`, `collected_once` (`wrapper/README.md`).

## 7. What happens when a market closes?

Locked shares are settled before the final withdrawals. Anyone can ask for the settlement, though it may have to wait. Holders
collect their own payments.

Locked shares are settled first, which anyone may ask for; lots of settled epochs stay covered; the redemption of all shares is
calculated to pay the whole of the pool's equity.

- Limits: no theorem says that a settlement or a redemption succeeds; a settlement needs a lock epoch below its maximum, which is
  out of reach in practice; the holder has to act; burns or deposits from outside
  change what others are paid; the figures of `last_holder` are calculated amounts, not what arrives.
- Theorems: `settle_locked`, `holders_covered`, `last_holder`, `collect_request` (`wrapper/README.md`).

## 8. What is the most I can lose, and do I get my profit?

Liquidation can consume your entire shared free balance, this position's locked margin and unpaid profit, but cannot take other
positions' locks or wallet tokens. After resolution, a successful claim credits your funded share, rounded down, and cancels
the remainder. This assumes the payout percentage set at closure stays unchanged.

- Limits: the free balance is shared by all markets of your portfolio; proved for liquidation, not for losses settled by other
  instructions; only free balance can be withdrawn; the last claimant's success is not proved.
- Theorems: `bankruptcy_takes_free_balance_and_one_position`, `takeover_touches_one_position`, `loss_split`,
  `claim_credits_the_funded_share`, `claim_after_resolution` (`policy/proofs/trader/README.md`).

## 9. Can my position be closed although it is healthy?

A healthy sole active position resists liquidation, but wind-down or deleveraging can still affect it, and a healthy portfolio
can contain a liquidatable position.

- Limits: with several positions, one that is backed by less than half, rounded down, of its own margin can be taken over although the
  portfolio as a whole is healthy.
- Theorems: `healthy_single_position_is_refused`, `maintenance_margin_R1`, `stale_price_is_refused`
  (`policy/proofs/trader/README.md`).

## 10. What fees can be charged?

Pool fee income is shared between liquidity providers and the treasury. The treasury can collect only its recorded share.

The curve charges at most the pool's stored rate, rounded up to the next atom; the pool's fees go only to the treasury named in
the program and never more than was booked for it.

- Limits: on tiny amounts rounding is large (two atoms can cost one); that the stored rate never changes is proved in the model
  only; **the trading charge after graduation and the price spread are not bounded by any theorem here.**
- Theorems: `sell_runs`, `buy_runs`, `sweep_runs`, `th9_terms_never_change` (`curve/README.md`); `claim_fees`, `fee_split_exact`,
  `settle_runs` (`wrapper/README.md`).

## Run every check

```bash
check-all.sh <percolator-lean at the pin, built> <lean-svm at the pin, built>
```

It needs the pinned Lean toolchain on `PATH`, Node 20 or later and about 11 GB of memory. Allowed axioms: `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.
