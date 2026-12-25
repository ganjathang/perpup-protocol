<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 4

**In development. Nothing of it is deployed.** This tree holds the base on a newer upstream, every account layout,
constant and instruction of the new Core and OracleAdapter that this project reads or sends, checked against the programs
built from that pin, the [pool's matcher](sources/matcher/README.md), graduation in two steps with its Wrapper and
Verifier, and the [pool's shares](#the-pools-shares): deposits, redemptions, fees and the way out. See
[Not here yet](#not-here-yet).

The pin is the `next` line of [`upstream-pins.json`](../../upstream-pins.json): Percolator Lean `457977bf` with lean-svm `1285f53c`.
Generation 3 keeps its own tree and pin and does not change.

| Path | Content |
| --- | --- |
| `sources/interface/` | Lean: one file per upstream program (`Core`, `OracleAdapter`, `Token`), proofs that upstream's decoders read our instruction data, and `Emit.lean` |
| `sources/matcher/` | Lean: the pool's matcher, its rule and its proofs |
| `sources/policy/` | The terms of a new market, the evidence bounds and the graduation's quantities, with their commitment |
| `sources/wrapper/`, `sources/verifier/` | Lean: the two steps of a graduation, and the check the Curve asks of it |
| `sources/proofs/` | Proofs about the graduation, the layouts and the pool accounting |
| `client/` | Account decoders, instruction builders and the matcher's quote; `fixtures/lean.json` is written by Lean, `fixtures/accounts.json` by the harness |
| `harness/` | Runs the built programs in a local simulator (LiteSVM) |

## Build and test

Needs git, Node 20 or later, the Rust toolchain named in `../rust-toolchain.toml`, and network access for the first fetch.

```bash
protocol/generations/g0003/build.sh ../g0003-build      # the released Register, Curve and FEED
protocol/generations/g0004/build.sh ../g0004-build      # from the repository root; a directory outside the repository
protocol/generations/g0004/harness/run.sh
node --test protocol/generations/g0004/client/*.test.mjs
```

`build.sh` fetches upstream at the pin, compiles Core, OracleAdapter, the matcher, the Wrapper and the Verifier with certification, checks the Lean files with their proofs, builds the faulty Wrappers that the harness expects to be refused, and
fails when `client/fixtures/lean.json` is not what Lean writes now. The programs go to `protocol/.build/generations/g0004/components/`.

## Graduation in two steps

Upstream's Core creates a market without a price, and takes its first price in a later slot. A graduation therefore has two
instructions of the Wrapper.

1. `ReserveMarket(number)`, opcode 24. It creates an empty market of Core at `["mrkt", pool, number]`, with the terms of the
   policy and the ceiling that the price account gives. No token moves, and neither the curve nor the pool is written. It
   needs a curve that is bound to the release, not a full one, so it fits into the transaction of the filling purchase. The
   payer puts down the market's rent and gets it back when the market is closed.
2. `Graduate(number)`, opcode 6, in a later slot, in one transaction with `Curve.FinalizeHandover`. It creates the other
   accounts, gives the market its first price through the Adapter, takes the curve's handover, deposits buffer and capital,
   binds the pool's matcher and checks every balance by its exact growth.

The reserved ceiling serves while it is at most the ceiling of the graduation's own evidence and at least half of it. The
depth risk `D`, the base capacity `C0` and the matcher's ceiling come from that evidence and the pool's cash. The caller sets
none of them; the Verifier derives all three again and compares them with the matcher's account.

Reservations are numbered from zero. The client takes the first that fits and is younger than 4,500 slots, or else the first
free number (`client/graduation.mjs`). Anyone can wind down a market that has no price after 9,000 slots.

Register, Curve and FEED are the released programs, unchanged: they read nothing that differs, and take what does from the
release record. The released Register asks a release's Wrapper for its identity, so the Wrapper also has opcode 1.

The identities are those of the released line's test drafts (`sources/generate.mjs`). There is no release build.

### Proved

About the functions of the programs, not the compiled binary, and about one accepted run:

| Theorem | Statement |
| --- | --- |
| `graduate_runs` | A successful `graduate` passed the reservation check, the evidence check, the derivation, the account creation, the steps that move money and the check of their result, in this order |
| `reservation_checked` | The market is Core's, active, unpriced, created before this slot, for this DEX, paying the pool's reward address |
| `evidence_checked` | Price inside the bounds, signed no more than 286 slots ago |
| `derived`, `quantities`, `matcher_requires` | Wrapper and Verifier compute the same `D`, `C0` and matcher ceiling, the reserved ceiling is between one half and the whole, and the Verifier accepts a matcher account only with its own three values |
| `deposited` | Buffer and vault grew by exactly the curve's amounts whatever was there before, capital is the reserve, the mark is the evidence price |
| `graduate_means` | A successful run had the reserved market, the deposit result and, for its stack block, the evidence and quantities above |
| `sources/proofs/LayoutProof.lean` | The offsets used for Core's and the Adapter's records are upstream's |

**Not proved.** That only this Wrapper can create a market under a pool's address, and that a reservation leaves it unpriced
and moves no money: both need the data of the call to Core and upstream's statement about it. That a failed graduation
leaves nothing behind is the runtime's atomicity. That strangers cannot block a graduation and that a curve graduates once
rest on the runtime's account rules; the harness tests them. What Core, the Adapter and the matcher do with the calls is
upstream's and the matcher's matter. The two theorems about leaving a curve before its market runs are about the released
Curve's source, which is unchanged; `../g0003/proofs` checks them.

## The pool's shares

Requests, lots, locks, cohorts and their rules are the released ones, and so are the opcodes 7, 9, 10, 12 to 16 and 21 to
23. What the new Core changes:

- A pool is valued after Core's refresh of its portfolio in its one market: capital `F`, locked margin, the gain that is not
  paid yet `R` and, while the market is active, the market's buffer `B`. A deposit pays `(F + margin + R + B)` per share and
  goes back when `R` is more than a twentieth of that. A redemption is paid from capital and margin; its part of `R` is
  given up within its stated limit.
- A request is priced at the mark that the newest evidence shows.
- The reward pot is split four to one between the pool's capital and the treasury. The buffer pot is the pool's after the
  resolution and is not touched before.
- There is no capacity refresh and no pause; the matcher replaces both.
- In a resolved market a holder redeems after every position was claimed, which anyone may do. The client says what an
  instruction waits for and what anyone can send next, and names no amount before that.

Three files of `sources/proofs/` are about the rules and one about the program. `LpModel.lean` restates the released
arithmetic and request model for these rules, `LpDecision.lean` the decision of an execution, `LpPots.lean` who gets
what, and `LpRuns.lean` accepted runs of the functions of the program. Each statement holds under its conditions only:

| Statement | About | Conditions |
| --- | --- | --- |
| `deposit_no_dilution` | arithmetic | the joiner paid at least the minted share, rounded up, of equity, unpaid gain and buffer; at most the unpaid gain arrives |
| `reserve_passes_core` | arithmetic | the payment is positive and within the available money; that Core then accepts it is assumed |
| `holders_covered` | model, every reachable state | the release escrow covers what the receipts of settled cohorts say; it says nothing about other receipts |
| `last_holder` | model | the redeemer holds every share, nothing is locked, the request is not returned, and the whole equity is free (equity at most the quote) |
| `buffer_has_one_place`, `buffer_released_once` | model, every reachable state, and from the resolution on | the run starts with the buffer in the market's pot |
| `cash_conserved`, `resolution_cash` | model, from the resolution on | the pool was not swept when the market was resolved |
| `executeLpRequest_current` | program, `executePriced` | accepted run: the round was posted after the request and the evidence is current; with a position, the mark is the price |
| `executed_or_returned` | program, `executeLpRequest` | accepted run: it ends in `executePriced` or in the return of the escrow |
| `current_after_refresh`, `refresh_accepted` | program | accepted run with a position: Core's Refresh was called and accepted before fees were settled and values read |
| `settle_runs`, `collected_ok`, `deposited_ok`, `taken_ok` | program | accepted settlement: the calls in their order, and the balances each one is checked against |

The statements about the program hold on any state and whatever a called program does, so they cover exactly what the
Wrapper checks. They leave open:

- what Core's Refresh changes in the accounts. Upstream proves that its own handler books the results; that the call
  from the Wrapper leaves the accounts as that handler does is not connected.
- the accounts between the start of the instruction and the pricing. `executeLpRequest_current` speaks about them as
  they stand when `executePriced` starts, which `executed_or_returned` does not tie to the start of the instruction.
- the balances after a whole fee settlement: what each call is checked for is proved, that a later call leaves the
  earlier balances alone is not.
- that Core accepts every payment the pool offers it, and the settlement of locked shares and the redemption after
  the resolution. These are covered by the harness runs and the comparison of the client with the program.

### Limits

- A redemption in a running market gives up two things, which the client shows apart: the leaver's part of the pool's gain
  that is not paid yet, which the holder can bound, and of the market's buffer, which the pool only gets at the resolution.
- Whoever redeems every share of a running market gives up the whole buffer: nobody is left to receive it, and after the
  resolution it goes to the treasury. The same holds for the settlement of the last locked shares. Keeping a small rest of
  shares avoids that; `lastShares` of `client/pool-values.mjs` suggests one and blocks nothing.
- While such a rest exists the pool is not empty: it takes joiners, at a price that includes the buffer.

## What is checked, and how

- Lean takes every offset, size, constant and operation number from upstream's declarations. A field that upstream removes or renames
  stops the build. Where upstream has only a decoder or an accessor, a theorem connects our definition to it.
- Lean lists the accounts of every call. Their names are those of upstream's account tables, which a theorem checks. The harness sends
  each call with exactly those signatures and writes, and then without one of them at a time: the program must refuse. The fee payer is
  left out, because every transaction grants it both.
- The harness sends the instruction data that Lean encoded, so every instruction is accepted by a real program. It runs only the
  Core and OracleAdapter whose hashes `harness/pinned.json` records for the pin. It runs offline: the Cargo cache must already hold
  the crates of `harness/Cargo.lock` (`cargo fetch --locked` in `harness/`).
- `build.sh` reads the recorded records, and two patterns in which no two places of a record read alike, with upstream's own decoders
  (`fixtures/decoded.json`). The tables of the client and of Lean must read the same, and a test shows that swapping any two neighbouring
  fields of equal width is noticed. Token accounts and the mint, which the Token program made, are compared with what was sent. Not
  covered by these values: the option tags of a token account (`delegateTag`, `nativeTag`, `closeAuthorityTag`), which are only all
  set or all empty here, so that one read at the place of another would go unnoticed.

Covered runs: an adapter with two Pyth feeds, trades with and without a named price and "only reduce", a matcher fill, a takeover and a
liquidation in one market. **Not run:** an adapter without a quote feed, the custom, Chainlink and Switchboard formats, a takeover
across several markets, and a close of the first market. Op 0, 1 and 2 of the OracleAdapter are literals in upstream's dispatch, and the
decimals of a mint have no upstream accessor: only the harness checks these. The matcher fill of these runs is answered by the harness's
own small matcher, not by the pool's.

`PERPUP_RECORD=1 harness/run.sh --test agreement` rewrites `client/fixtures/accounts.json` after a deliberate change; `build.sh` then
writes the new `decoded.json` into its work directory and stops until it is committed. `client/fixtures/keys.json` holds the public keys
of the harness's fixed test seeds, which Lean writes into instruction data.

## Not here yet

- The release's assertion about a portfolio and the capacity refresh have no counterpart: the matcher reads the market itself.
- The statements listed above as left open.
- Changes to the Register and the Curve, among them reopening after an emptied pool.
- A release build with identities of its own.
- The keeper and the other off-chain tools of the client.
- A CI workflow for this generation.
