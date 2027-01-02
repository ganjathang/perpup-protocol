<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 4

**In development. Nothing of it is deployed.** This tree holds the base on a newer upstream, every account layout,
constant and instruction of the new Core and OracleAdapter that this project reads or sends, checked against the programs
built from that pin, the [pool's matcher](sources/matcher/README.md), graduation in two steps with its Wrapper and
Verifier, the [pool's shares](#the-pools-shares): deposits, redemptions, fees and the way out, and its own Register and
Curve with [several offers for a coin](#an-offer-a-coin-with-its-terms) and
[a new curve for an emptied pool](#a-new-curve-after-an-emptied-pool). It is under review
and **must not be released** yet; see [Not here yet](#not-here-yet). What holders and traders rely on, the
assumptions and the limits are in [TRUST.md](../../../docs/TRUST.md#next-version-not-deployed).

The pin is the `next` line of [`upstream-pins.json`](../../upstream-pins.json): Percolator Lean `be0d1cf1` with lean-svm `08d64ff0`.
Generation 3 keeps its own tree and pin and does not change.

| Path | Content |
| --- | --- |
| `sources/interface/` | Lean: one file per upstream program (`Core`, `OracleAdapter`, `Token`), proofs that upstream's decoders read our instruction data, and `Emit.lean` |
| `sources/matcher/` | Lean: the pool's matcher, its rule and its proofs |
| `sources/price/` | Lean: [the pool price program](sources/price/README.md), a draft, with the proofs about it, and its big-integer model |
| `sources/policy/` | The terms of a new market, the evidence bounds and the graduation's quantities, with their commitment |
| `sources/wrapper/`, `sources/verifier/` | Lean: the two steps of a graduation, and the checks that the Curve and the Register ask for |
| `sources/register/`, `sources/curve/` | Lean: the Register and Curve of this line, built on the released ones: offers with their own terms, slots and curves, the mark of an emptied market, and their proofs |
| `sources/proofs/` | Proofs about the graduation, the layouts, the pool accounting and the emptied pool |
| `client/` | Account decoders, instruction builders and the matcher's quote; `fixtures/lean.json` is written by Lean, `fixtures/accounts.json` by the harness |
| `harness/` | Runs the built programs in a local simulator (LiteSVM) |

## Build and test

Needs git, Node 20 or later, the Rust toolchain named in `../rust-toolchain.toml`, and network access for the first fetch.

```bash
protocol/generations/g0003/build.sh draft ../g0003-build  # the released programs, for the harness
protocol/generations/g0004/build.sh ../g0004-build      # from the repository root; a directory outside the repository
protocol/generations/g0004/harness/run.sh
node --test protocol/generations/g0004/client/*.test.mjs
```

`build.sh` fetches upstream at the pin, compiles Core, OracleAdapter, the matcher, the pool price program, the Register, the Curve, the Wrapper and the Verifier with certification, checks the Lean files with their proofs, builds the faulty Wrappers and Curves that the harness expects to be refused, and
fails when `client/fixtures/lean.json` is not what Lean writes now. The programs go to `protocol/.build/generations/g0004/components/`.

What imports nothing unfinished runs at the same time, in the order of the `import` lines (`schedule.mjs`): by default on
half the processors and in half the memory, set with `PERPUP_JOBS` and `PERPUP_MEMORY_MB`. A step's output is printed
when it ends; the first failure names it, stops the others and fails the build. Only a run that ends without one
replaces `components/`, as a whole and with exactly the seven programs, their logs and the faulty programs.

The price program compiles the addresses of one cluster, `mainnet` unless `PERPUP_CLUSTER` names another entry of
`sources/clusters.json`. The run then writes `client/` beside the programs: the client with that cluster's addresses
(`sources/deliver.mjs`), which is the one that belongs to them. The client in this repository is Mainnet's. For another
cluster's build, with `PERPUP_PRICE_ELF` naming its `price.so`, the harness test `the_delivered_client` shows that the
delivered client opens that program on a pool of that cluster and that the other cluster's client does not.

While working on the Lean files, `build.sh --dev ../g0004-build` does not repeat a step whose source, imports,
toolchain and pins are unchanged since an earlier `--dev` run. **It is not the release check**: that is the run without
`--dev`, which starts from clean outputs and is what CI runs. A `--dev` run writes its programs to
`<work directory>/dev-components` and never to `components/`; `harness/run.sh` uses them only if
`PERPUP_COMPONENTS` names that folder by its absolute path. Its stored results are in `dev-cache/`, which can be deleted
at any time. The tests of the build's own steps need no Lean:
`node --test protocol/generations/g0004/schedule.test.mjs`.

**Two kernels.** `PERPUP_REPLAY=1 build.sh ../g0004-build` exports the main theorems of each program with everything they rest
on and checks them again with Lean's own kernel and with nanoda, a second implementation. The main theorems are the names in
the tables of theorems in this file and in those of the [matcher](sources/matcher/README.md) and the
[price program](sources/price/README.md); `replay_names.py` reads them there and refuses a name that no proof file declares. The Curve
and the Wrapper are exported in parts, which `replay_parts.tsv` lists, so that a browser has the memory to check each part;
the script refuses parts that do not hold every claimed name exactly once.

**The statements in full.** `sources/proofs/Statements.lean` and `sources/matcher/proofs/MatcherStatements.lean` write main
statements out in full and close each with its theorem, so a theorem that says less stops the build. `replay_names.py` puts them
into the exports of their theorems. `proof_definitions.tsv` holds a hash of every definition of the proofs that they use. A
changed one stops the build: read what it says now, then take over the lines that the build writes.

**The second kernel.** nanoda
is pinned at `7aa17cf` in [replay.sh](../replay.sh), because the version that comes with Lean 4.36.0 runs out of stack on some of
these proofs. Put that clean `nanoda_lib` checkout at `../g0004-build/nanoda`.

`sources/testing/faults.mjs` lists the faulty Wrappers and Curves, each with the tests that have to refuse or catch it.
`node protocol/generations/g0004/harness/faults.mjs` runs exactly these tests and fails if one of them does not run, or does
not load and catch every fault that names it. A fault is caught when the test has met the refusal, or the wrong amount, that it
expects of this fault; a build that is only loaded, as for a control case, does not count.

## Slots and time

Many limits are counted in slots. How long a slot takes is up to the cluster, so the time behind such a limit follows
the speed of the cluster. The programs do not change with it. At about 0.216 seconds a slot, as at the end of December
2026:

| Slots | Time | Limit |
| ---: | ---: | --- |
| 16 | 3.5 s | a sample of a pool price, which also needs 4 seconds of the cluster's clock |
| 64 | 14 s | the client brings the price of your other markets up to date when it is older |
| 150 | 32 s | a pool price without a look this long starts its run again and is not settled |
| 286 | 62 s | oldest evidence by slots, which its 60 seconds end a little earlier; a request without a price can be cancelled |
| 1,500 | 5.4 minutes | a request is priced within this; after it anyone returns it |
| 3,429 | 12 minutes | outage: anyone returns a request that never had a price |
| 4,500 | 16 minutes | a reservation is reused up to here; the keeper's heartbeat |
| 9,000 | 32 minutes | a market whose price is older can be wound down, from 9,001 |

Limits in seconds, such as the 60 seconds of a publication or the ten minutes before a frozen curve reopens, are read
from the cluster's clock and do not depend on the slot time. The harness moves both together: `PERPUP_SLOT_MS` sets
the milliseconds of a slot, from 150 to 600, and 216 without it.

## Graduation in two steps

Upstream's Core creates a market without a price, and takes its first price in a later slot. A graduation therefore has two
instructions of the Wrapper.

1. `ReserveMarket(number)`, opcode 24. It creates an empty market of Core at `["mrkt", pool, number]`, with the terms of the
   policy, the margins and the trading fee of the curve's offer and the ceiling that the offer's price account gives. No token moves, and neither the curve nor the pool is written. It
   needs a curve that is bound to the release, not a full one, so it fits into the transaction of the filling purchase. The
   payer puts down the market's rent and gets it back when the market is closed.
2. `Graduate(number)`, opcode 6, in a later slot, in one transaction with `Curve.FinalizeHandover`. It creates the other
   accounts, gives the market its first price through the Adapter, takes the curve's handover, deposits buffer and capital,
   binds the pool's matcher and checks every balance by its exact growth.

A reservation asks for three quarters of the ceiling `M` of its price, rounded up. A graduation takes it while it is at
most the `M` of its own evidence and at least half of that, rounded up. With the depth unchanged, one reservation so
serves prices from about two thirds to four thirds of its own. A change of depth moves `M` as well and has no such
bound; anyone can then reserve again under the next number.

The matcher's ceiling is Core's market ceiling, the reserved one, per side. The matcher quotes the pool into every
position up to it, for whoever asks, so it does not refuse a close for its quantity
([`close_has_room`](sources/matcher/README.md#proofs-proofs)). A close that reduces the pool's position ends where the
pool holds nothing; what is left is a second fill. One that adds to the pool is quoted whole or refused for its price:
an old one, one not checked in this slot, or one that does not fit the band. Core asks that the pool can fund it.
The matcher cuts a quote to its own room, the ceiling less the pool's position; Core
refuses, whole, a fill that takes a side of the market beyond the ceiling (error 114). `openingRoom` in
`client/graduation.mjs` says for one direction what the next fill takes and at which price (against the pool's own
position: what it holds, which the ceiling does not bind), and what one adding fill takes after it, on request within a
price limit. At an old price and in wind-down it gives no room. What accounts that fill the
ceiling on purpose can do is under [limits](../../../docs/TRUST.md#its-limits).

The depth risk, 15% of the depth `D`, and the base capacity `C0` come from the opener's target (see [the size of a
market](#the-markets-price)), the price in that evidence and the pool's cash. Whoever starts the market sets neither;
the Verifier derives both again and compares them with the matcher's account, and the matcher's ceiling with the reserved
market's.

Both steps take the price account that the offer names, compared by its whole address. The client numbers a
reservation after it: the upper seven bytes are the account's first seven, the lowest byte counts from zero. It takes the first number that fits and is younger than
4,500 slots, or else the first free one (`client/graduation.mjs`). Anyone can wind down a market that has no price after
9,000 slots.

The quote mint is the released line's, unchanged. The Register asks a release's Wrapper for its identity, so the Wrapper
also has opcode 1.

## The market's price

The price account is a keypair account of the [price program](sources/price/README.md), from one pool, two pools or a
Pyth feed; the released line's FEED is no part of a market of this line. Both steps of a start check its owner, size,
layout, level, exponent and sampling parameters against the compiled ones, and the coin. A graduation and a deposit also
need it settled. A redemption reads its publish time, posted slot and signed slot and, while
anything is open in the market, its price, which must be the market's mark, also when the pool has no position.

The size of the market comes from the opener's choice, not from a depth. The offer names no size, so the programs
take `D = 10 x` the curve's target (`Policy.openerDepth`). The offer names the price account, by its whole address, and **a
curve opens only on a finished one**: a record of the price program of its size, which `Policy.recordDiff` accepts (the
layout, version and compiled sampling parameters that a start writes) and which prices the coin of the offer. So the
sources are fixed before anybody pays into the curve. The record need not be seeded or hold a price yet. A coin with no
pool or Pyth account that the price program reads can open no curve. A finished account whose pools give no price, or
stop giving one, has a curve that sells and buys back, and no market. Starting the account and opening the curve go in
one transaction, at most 1,202 bytes with a priority fee for every route that the price program takes. With the mark of
the last market in the same transaction they are up to 1,372 bytes; the mark then goes first, alone (`openingTransactions`,
[`price-packets.test.mjs`](client/price-packets.test.mjs)).

A fill that adds to the pool's position is taken only at a mark of its own slot, after the matcher's
[`CheckMark`](sources/matcher/README.md). A fill that reduces it, on a market priced from a pool, looks too: at a current
price, a reducing fill with a look of its slot is priced at the worse of the mark and the look for the taker, plus the
half-spread against the taker, within the band. It is refused (1702) while the last look is 1 to 150 slots old. With no look
or an older one, its distance from the mark is at most the rounded-up half-spread. At an old price it is quoted exactly at
the mark
([three limits](sources/matcher/README.md#reducing-fills-and-the-last-look)). Whether a
fill adds depends on the pool and not on the trader: **a close that the pool does not offset is priced like an opening.** Without a current price
such a close waits, at the latest until the market ends, which anyone may start 9001 slots after the last mark. The
market's ceiling is the reservation's share of `D`'s ceiling and does not grow with deposits.

A market on a pool records and adds on a publication of at most 60 seconds, a market on Pyth on one of at most 120
(`Policy.PYTH_MAX_AGE_SECONDS`). A graduation and a deposit or redemption keep the 60 seconds. A new pool's half-spread
is 30 basis points: a fill that reduces the pool pays it, on a pool price and on Pyth alike, and an addition on Pyth
pays at least 50 basis points. The check of the mark is about the observation that it read; a later look in the same
slot changes nothing for that check ([matcher](sources/matcher/README.md#additions-only-at-the-current-mark),
`a_later_look_of_the_slot_changes_nothing_for_a_checked_quote`).

This line has its own Register, Curve, Wrapper, Verifier, Core, Adapter, matcher, DEX, vault and policy identities, all
test drafts (`sources/generate.mjs`); there is no release build. `harness/tests/coexistence.rs` runs both lines side by
side: a released pool takes a deposit while a market of this line starts, a coin with a released market opens a curve
here, and no program takes the other line's records.

### Proved

About the functions of the programs, not the compiled binary, and about one accepted run. The matcher's own statements
are in [its description](sources/matcher/README.md#proofs-proofs).

| Theorem | Statement |
| --- | --- |
| `graduate_runs`, `market_quantities` | A successful `graduate` passed the reservation check, the evidence check, the check of the reserved ceiling, the account creation, the steps that move money and the check of their result, in this order. The matcher's quantities are derived within the steps that move money, right after the check of what the handover paid |
| `trading_fee`, `graduation_terms` | An accepted `assertGraduation` found the market with the trading fee that its data names, from 10 to 1,000 basis points, and the pool's portfolio with the capital that they name. Premise: list, data and the two accounts lie above the stack in use, where the loader puts them |
| `reservation_checked` | The market is Core's, active, unpriced, created before this slot, for this DEX, paying the pool's reward address |
| `evidence_checked` | Price inside the bounds, signed no more than 286 slots ago |
| `ceiling_checked`, `derived`, `quantities`, `matcher_requires` | Wrapper and Verifier compute the same depth risk and `C0`, the Wrapper from the capital that the curve's record says was paid; the reserved ceiling is between one half, rounded up, and the whole of the ceiling at the price and the opener's depth, and the program hands on the number in the market's record; the Verifier accepts a matcher account only with its own depth risk and `C0` |
| `graduation_same`, `market_margins`, `margins_of` | **What the Verifier compares at the start of a market.** An accepted `assertGraduation` found a leverage of 2 or 3 in its data and in the market the margins of that leverage (5,000 and 2,500 basis points, or 3,334 and 1,667); the matcher's ceiling is the number in the market's record; and the price account's key is the one in the data. Premise as for `graduation_terms`, for the price, market and matcher accounts |
| `data_terms`, `data_fee_target` | The data that the Curve makes for the Verifier have the leverage, the price account, the trading fee (the low 16 bits of its word) and the target of the curve's record. Premises: the block of the data lies at least 1,000 bytes below the curve account, and that account at least 1,000 bytes below the end of the 64-bit addresses |
| `deposited` | The market's buffer and the vault, each less its snapshot word in the program's block, are the curve's amounts as 64-bit differences, capital is the paid capital of the curve's record, the mark is the evidence price. That the balances did not wrap and that the words are the balances before the deposits is not part of it |
| `graduate_means` | With 120 bytes of stack at the entry, a successful run passed the steps in order to its final state, each from the state the one before left, with the reserved market, evidence and ceiling above and the 64-bit differences of `deposited`. The quantities hold there if the price in the program's block is within its bounds when they are derived; `graduate_quantities` has no such condition |
| `conserved` | Over whole numbers, between a state after the handover and a later one: the capital and buffer that the receivers held are gone from them, the vault has both more, the market's buffer the buffer and the portfolio's capital is the paid one, **if** the named stack, account-list and curve words are the same in both, the later one passes `checkDeposited` and the sums fit in a word |
| `conserved_premises_met` | The premises of `conserved` hold together in a memory with these figures: they exclude no run by contradicting each other |
| `reserved_ceiling`, `reserve_runs`, `reservation_fits` | The ceiling that `reserveMarket` hands to the call of Core is three quarters, rounded up, of the ceiling at the price account's price and ten times the curve's target, and fits the graduation's bounds at that price and depth. The price account has the key that the curve's record names. The trading fee and the leverage it hands over are those in the curve's record |
| `graduation_run`, `graduate_money` | An accepted `graduate` is cut where the Wrapper's successful call of the Curve's `handover` ends (`GraduationRun`, the only such cut of the run). From that state `a` to the end, under the conditions below: the receivers held in `a` exactly the paid capital and the buffer of the curve's record; at the end Core's vault has both more, the market's buffer the buffer more, the portfolio's capital is the paid one, the buffer receiver is empty and the curve record's two amounts are unchanged. Accounts outside positions 0, 1, 3, 7, 8, 10, 11, 12, 15, 16 and 19 keep their header except lamports and their first 4,104 data bytes, if they lie beside the accounts in those positions |
| `entered_of_entry`, `graduate_money_from_entry` | `graduate_money` with premises about the entry only: an accepted `graduate` that starts with the accounts laid out as below reaches `a` with the layout `graduate_money` asks for. Both receivers had no data at the entry; the statements about `a` and the end hold for the accounts the list named at the entry, with sums in 64-bit arithmetic, so without the condition that they fit; and from the entry to the end accounts outside the positions in `named` (all but 2, 5, 6 and 23) keep their header except lamports and their first 4,104 data bytes, if they lie beside the accounts in those positions |
| `graduate_quantities` | Under the premises about the entry of `graduate_money_from_entry`, but its record of lengths: the matcher's risk and base capacity are those of the specification for the price of the price account and ten times the curve's target, both **at the entry**, and the capital that the curve's record in `a` says was paid. Its ceiling is the number in the reserved market's record at the entry. The base capacity is above zero |
| `graduate_vault_delta` | From the entry of an accepted `graduate` to its end, under the further condition below: Core's vault ends with its balance **at the entry** and the paid capital and buffer; the receivers, without data at the entry, held exactly these in `a` and the buffer receiver ends empty; the market's buffer has the buffer more than in `a` and the portfolio's capital is the paid one. Capital and buffer are the curve record's two words in `a`, not at the entry. Sums are in 64-bit arithmetic. It does not say what left the escrows (`graduate_joined` does), nor that the reserve receiver ends empty |
| `call_outside`, `distance_is_not_enough` | A successful call changes a byte of the accounts only between the owner field and the end of the room reserved for the data of an account that the call names as writable; derived from the runtime's `sysInvokeSignedC_preserves_non_writable`, if the runtime's write window of this call ends within that room, which `sized_fits` shows from the recorded lengths. The end of the data afterwards is no such boundary: a call that shortens an account may still write behind its new end. A concrete successful call shows that 10,328 bytes between two addresses do not protect the second: its writable account has 10,256 bytes of data. The room excludes it |
| `sized_fits`, `call_housed`, `loaded_sized` | If the state records the lengths of the accounts (`Sized`, below), the write window of every accepted call ends within the room of its account, whatever the called program does. The caller's list of accounts must lie below them and name each at its own place (`Listing`); the statements about the programs derive that from how the calls are built. Accounts that lie beside each other are so recorded after the call too (`Housed`), so this is asked of the state in which a run begins only. In the state that the runtime model's loader makes of a transaction (`serializeTx`), every account that is given for the first time meets it |
| `window_of`, `proposed_lengths_must_agree`, `proposed_is_not_committed`, `growth_counts_from_start`, `window_is_not_length` | The write window for data is at most the account's length at the call and 10,240 bytes, whatever the called program does. Concrete calls show what the runtime model checks beyond that: it refuses a call that hands back two different lengths of an account, and one that lengthens an account to more than 10,240 bytes above its length at the start of the instruction, if the state records that length. A length that a called program proposes need not be committed. Without the record a linked program can leave a length in the header that is larger than the window, which is why the record is a condition |
| `handover_conserves` | From the entry to the exit of an accepted Curve `handover`, under the conditions below, with the curve record's words at the entry: the supply is at least the target; with `extra` the smallest of pot and pool part together, of the supply above the target and, in a fair launch, of the curve fee rate of the target, the reserve receiver ends with exactly the reserve and `extra`, the buffer receiver with exactly buffer, pot and pool part less `extra`; the escrow has the reserve less and the fee escrow the three counters; the share mint's supply at the exit is what it was at the entry. The record says the same (`Paid`): the capital paid and the buffer paid, nothing left in the three counters, and the protocol's and the ownerless part as they were |
| `graduate_joined` | The money of a market start in one statement, from the entry of an accepted `graduate` to its end, under the premises of `graduate_vault_delta`, those of `Parties` and the premise that the Curve's `handover` ran for the call (`Ran`, below). With reserve, target, buffer, pot and pool part as the curve record names them **at the entry**, and `extra` as in the row above: the supply is at least the target; the reserve escrow ends with exactly the reserve less and the fee escrow with exactly buffer, pot and pool part less; the share mint's supply is what it was; the receivers, without data at the entry, held exactly the reserve and `extra`, and the rest, when the call returned, and the buffer receiver ends empty; Core's vault ends with its balance at the entry and both; the pool's capital in Core is the paid capital, exactly the reserve and `extra`; the market's buffer has what the buffer receiver held more than when the call returned. The sums of the vault and of the market's buffer are in 64-bit arithmetic. It does not say that the reserve receiver ends empty. What it says about the end is about the words in memory where these fields lie, as in `graduate_vault_delta`; whether the accounts are still long enough for them is open (below) |
| `receivers_sized` | An accepted Curve `handover` found both receivers with the length of a token account |
| HandoverJoinedChecks.lean | An accepted `graduate` in which the Curve's own program answers the call: it starts at its entry point, in the state that the model's loader makes from the call, and reads the first byte there; with another first byte it refuses the same call. With every premise of `graduate_joined`, `Ran` included, and its conclusions: for a curve without pot and pool part, and for one with both and a supply that leaves room for only a part of them. Evaluated by `#guard`, not proved; the Token program, Core, the Adapter and the others are stand-ins, and the curve's record is chosen for the sums, with a larger buffer than the Curve lets it grow |
| `handover_order`, `graduation_order`, `commit_order`, `reserve_order`, `release_order`, `resolved_order`, `emptied_order`, `identity_order`, `create_market_order`, `init_portfolio_order`, `bind_matcher_order`, `deposit_buffer_order`, `deposit_capital_order`, `deposit_order`, `withdraw_order`, `withdraw_positioned_order`, `refresh_order`, `claim_resolved_order`, `claim_reward_order`, `withdraw_buffer_order`, `init_adapter_order`, `crank_order`, `new_round_order`, `record_order`, `init_matcher_order`, `adapter_table` | **Which operation a call asks for** (SentOrders.lean). For each of these functions of Wrapper, Curve and Register there is one byte, for the handover 30, which `Ran` names as `handoverOp`. The function runs the same, whatever the called programs do, if every call is refused whose data are empty or begin with another byte. Where the called program is the Curve, the Register, the Verifier or the Wrapper, the same theorem says that its dispatcher runs the function meant for that byte; where it is Core, that Core's table has the entry meant for it. For the price adapter `adapter_table` has its table, for the matcher `init_order` in [its own list](sources/matcher/README.md). Calls of the Token program and the System program are not among them |
| `sell_pays`, `buy_pays` | A `sell` or `buy` of the Curve makes the listed calls in this order and no others; a run that fails may stop early. A sale orders the burn of the shares, the payment of the amount less the fee and the fee out of the reserve escrow, and the seller's part of the pot out of the fee escrow; a purchase orders the payment of the price into the reserve escrow, of fee and entry into the fee escrow, and the mint of the shares. What the Token program then does with the balances is not part of it. An accepted run passed the checks named in the theorem: signature, phase, pool accounts, the signed limits on everything that is paid or received, fee and entry. Under the premises below every account still has its entry address at each call, also in a run that fails later, and after an accepted run the recorded reserve has fallen by exactly the amount or grown by exactly the price |
| `SaleBooks`, `BuyBooks` | The last part of these two. After an accepted run the five counters of the fee escrow together have grown by the fee and fallen by the seller's part, or grown by fee and entry: by exactly what was ordered into and out of that escrow. The pot is within its cap. A purchase raises the buffer by the smaller of the fee and what it lacks to 80 basis points of the recorded reserve; a sale leaves the buffer, but for the last shares of an overtaken curve. Two conditions on the record at the entry are premises: the carry is a remainder of five, and, for a sale, no more shares are in circulation than the curve issued. The model shows both for every reachable state |
| `reset_pays` | The same for `recoveryReset`: it orders at most one payment, the recorded reserve into the pool's own fee escrow, only with a share supply of zero, and the record ends with a reserve of zero. The five counters together have grown by exactly that reserve |
| `sweep_pays` | An accepted `sweep` of a curve that has not graduated, under the premises below, orders at most two payments, both to the given account of the treasury: what the reserve escrow holds above the record, and what the fee escrow holds above buffer, pot and pool part. Every account has its entry address at each call. The recorded reserve and these three counters are unchanged, and the protocol's and the ownerless part are zero. It says nothing about a sweep that fails or of a graduated curve |
| `selling_met`, `buying_met`, `resetting_met`, `sweeping_met` | The premises of these four hold in concrete states, with a stand-in for the Token program. That the runs from these states are accepted is evaluated by `#guard`, not proved |
| `checks_unstarted`, `record_marks` | Successful checks of a handover read the phase open or frozen; the successful record write leaves the handover phase |
| `handover_whole`, `finalize_ends`, `sweep_phase` | An accepted `handover` found the curve open or frozen and leaves it in the handover phase, at the end of the instruction and after all its calls. An accepted `finalize` found the handover phase and leaves the graduated phase and a recorded reserve of zero. An accepted `sweep` found another phase than the handover and leaves the phase as it was, if the curve's key is none of the keys of the four accounts that its calls may write |
| `accepted_turn` | **The phase of a curve, for every accepted instruction of the Curve**, from the loader's state on. `openCurve` found an account without data; a purchase, a sale and a reset found the curve open, a reopening found it frozen and leaves it open; `sweep`, `handover` and `finalize` as in the row above. Which phase an opening, a purchase, a sale and a reset leave is not part of it |
| `hands_over_once` | **A curve hands its reserve over at most once and is finalized at most once.** For any number of accepted instructions of the Curve with one account as the curve, in any order and beginning with any phase: at most one is a `handover` and at most one a `finalize`; behind the `handover` the phase is handover or graduated, and behind the `finalize` graduated. The premise is the history `Lived`: each instruction finds the phase byte that the one before left |
| `open_place`, `opens_once`, `open_from_loader` | An accepted `openCurve` found account 1 without data and at the canonical address of an offer and the epoch that its data names. The offer is the SHA-256 digest of the mark `PUOFFER2` and of the coin, the target, the curve fee, the trading fee, the leverage, the price account and the kind (byte 104) that the data name (`Offered`), computed in the run; no account and no byte of the data gives it. Two accepted ones of the same program for the same coin, terms and epoch were given the same account, and the second found it without data, too. So an offer and an epoch have one place for a curve record. That the record stays there between instructions is not part of it |
| `kind_apart`, `kind_text` | **A curve of another kind stands at another address.** Two accepted `openCurve` of one program whose data name different kinds were given different accounts, whatever coin, terms and epochs they name. The texts of two such offers always differ, in the last byte. That their digests differ, and that the seeds of two different digests give different addresses, is assumed of SHA-256, for the two openings in question only |
| `open_stores`, `opened_with_signed` | **A curve opens with the terms that its opener signed and its address was made from, or not at all**, from the loader's state to the accounts as they are written back. After an accepted `openCurve` the data of account 1 is 688 bytes long and holds the coin (byte 1 of the instruction's data), the target (byte 59), the curve fee (67), the trading fee (69), the leverage (71), which is 2 or 3, the price account (72), the kind (104) and the offer, which is the digest of these seven; the account's key is the canonical address of that offer and the epoch. That these words stand in the run's memory at the end is proved for any called programs. That they lie within the account's data needs one premise about the System program, `SystemSizes`: `createCurve`, begun with the accounts as they are at the start of the instruction, leaves the account with the 688 bytes that its `Allocate` orders. With the runtime model's own System program that is so, and with one that accepts and does nothing the account stays empty: `CurveTermsChecks.lean` executes both, which is a test, not a proof; that the state is one the premise speaks of is proved (`creating_met`). It speaks of the end of the instruction (`commitIx`); an account without lamports is removed at the end of the transaction. It says nothing about who signed, nor about the other words of the record |
| `open_source`, `opened_on_source` | **A curve opens only on a finished price account of its coin.** After an accepted `openCurve`, from the loader's state: the account at position 13, as the instruction found it, has the address that the data name (72), which is the one that the record keeps; it is owned by the price program, 304 bytes long, names the coin of the curve, and `Policy.recordDiff` accepts its bytes. A market start reads the price account at the address that the curve record names. That the account keeps its sources is `names_stay`, about a live account of a history that the price program of the same deployment reached ([price program](sources/price/README.md#proved)) |
| `reopen_keeps` | An accepted `Reopen` reads no price account and leaves bytes 240 to 687 of the curve account as they were, the price account of the record among them |
| `signed_terms_stay`, `terms_stay`, `accepted_keeps` | **The terms of a curve stay as its opener signed them.** After an accepted `openCurve` and any number of accepted instructions of the Curve with that account as the curve, in any order (`Passed`), the record still holds the coin, the target, the curve fee, the trading fee, the leverage, the price account and the kind that the opening's data named. The mark that another opening sets on an overtaken curve is one of the steps. Each step begins with the data that the one before left: that a chain keeps the data of an account between transactions is the premise, not a result. `SystemSizes` is needed as for `opened_with_signed` |
| `accepted_in_use`, `record_in_place` | Every other accepted instruction of the Curve was given an account of that program with the length and mark of a record, whose key is an address of the offer and epoch that the record names. If an accepted `openCurve` of the same program was given an account with this key, the record names the offer and epoch of that opening, so its offer is the digest of the coin and terms that were signed then, and the key is their canonical address (`record_in_place`), under the assumption about addresses below |
| `reservation_run`, `reserve_money` | An accepted `ReserveMarket` is cut before its accounts are created (`m`), after that (`n`) and at its call of the program in position 8 (`x`) (`ReserveRun`). Under the conditions below, from `m` to the end: accounts outside positions 0 to 4 that lie beside those keep their header except lamports and their first 4,104 data bytes. At the call, the words of the instruction block name account 8's key as the program, op 2, the ceiling that `reservedCeiling` returned (three quarters, rounded up), the policy's staleness bound and, as the one who gets the rent back, the payer's key as read after the accounts were created. The whole call is in `reserve_call` below |
| `ten_of_entry`, `reserve_money_from_entry` | `reserve_money` with premises about the entry only: the checks before the creation call nobody and leave the list of the ten accounts as it was, so the statement holds from the entry to the end. The payer's key in the block is still the one read after the accounts were created |
| `reserved_for`, `graduated_for` | An accepted `reserveMarket` had as account 5 an account of the Curve program with the length and mark of a curve record, and as account 1 the address of the market of the given number of the pool of that account's key and of the epoch in its record. An accepted `graduate` had such a record as account 24, that pool's address as account 1 and, as account 12, the address of the market of that pool with the number in its data. An address here is the digest of the seeds, a bump and the program; that the bump is the canonical one is not part of it |
| `serves_own_curve` | A reserved market serves only its own curve: if the account that an accepted `reserveMarket` reserved is account 12 of an accepted `graduate` of the same program, both were given the same curve account, with the same epoch in its record, and the same number. Two offers of one coin have two curve accounts, so neither starts the other's market. Under the assumption about addresses below |
| `pool_starts_once`, `market_starts_once` | After any history of a pool (the steps of the pool history further down), an accepted `graduate` that begins with the accounts as they are stored does not create that pool again, and does not start again the market that the pool's own `graduate` started, also if that market was closed and its address reserved anew. The second statement is under the assumption about addresses below |
| `use_met` | The premises of the last two about the state, the pool and its history hold together in a concrete memory. Its instruction accounts are blank, the pool is one that exists already, apart from those accounts, its history has no step, and the assumption about addresses is taken for one list of seeds with itself. The accepted runs are not in it. They are evaluated by `#guard` in other memories, not proved: the reservation and the start of one market, the refusal of the same start with the pool there, and of a start that names another number. No example has two accepted graduations of different pools in one history |
| `reserve_call` | The whole call of an accepted `ReserveMarket` to account 8, at the moment of the call: that program is Core, by its key; the list names accounts 2 and 1 as writable, account 1 also as signer, and accounts 3 and 4; the data are 209 bytes, op 2 and Core's terms. In the terms are the policy's numbers, the margins of the leverage and the trading fee in the curve's record, and the ceiling that `reservedCeiling` returned, nobody for the insurance key, the pool of `reserved_for` for the buffer key and account 0, with its key at the entry, as the one who gets the rent back. The reward address is the one that the program derived before; how it is derived is not part of it |
| `terms_asked`, `created` | If Core gets these 209 bytes as data, the terms that it reads are those (`asked`). A market that Core made in an accepted call has these terms, is active, has nothing in it and counts its staleness from this slot. The second is read off Core's own proof (`exactlyAsAsked`) |
| `closes_iff_empty` | For a market of Core that is active, stored without a sign of use (`Unused`, below) and whose last price is older than its staleness bound: Core's ops 14 (wind down) and 16 (resolve) are accepted, whoever sends them, and op 26 (close) is accepted exactly if buffer and insurance were both empty before. If it is, the market is closed and the account that it names for its rent has all its lamports. Under the premise `Ending` below |
| `reservation_closes`, `handed_closes`, `reserved_closes` | An unused reservation can be closed: the same three calls, for a market that is still as the accepted call that made it left it, after more than the staleness bound. `handed_closes` says it for an accepted call that got the bytes of an accepted `ReserveMarket` (`Handed`, below), without saying which program or market that call names. `reserved_closes` says it from the run of `ReserveMarket` on, if the call ran as it was made (`Called`, below) and Core accepted it: the three calls are calls of Core, the market they close is account 1 of the reservation, and its lamports go to account 0 |
| `made_ok`, `closing_met`, `funded_met`, `handed_met`, `called_met` | The premises hold together: Core accepts a call with the terms of a reservation, and three calls as `Ending` asks close the market that it made. If in this market the buffer or the insurance is set to one atom, and nothing else is changed, there are three such calls, too, and the close is refused; the deposit itself is not part of it. `Handed` can hold for any memory. `Called` holds for the same accepted call in two states made for it, which are not those of a run. These are proved, not evaluated |
| `entered_premises_met`, `handover_premises_met`, `ten_premises_met` | For each of the three money theorems, its premises about one state (layout, room, lengths, keys and, for `graduate_money`, the sums) hold together in a concrete memory. They do not show that an accepted run reaches such a state |
| `start_premises_met`, `reserve_start_premises_met` | The same for the premises about the entry state of the statements from the entry. They do not show that the program accepts a run from such a state |
| `sources/proofs/LayoutProof.lean` | The offsets used for Core's and the Adapter's records are upstream's |
| `begun_on_chain`, `evidence_starts`, `side_starts`, `oracle_starts`, `escrows_start`, `pool_numbers`, `supply_covers`, `tail_bump` | **What a pool begins with** (`Begun`). If the Verifier accepts an instruction whose first byte is 0, the chain stores the accounts like this: market, portfolio, matcher account, adapter account and price account belong to the programs that the release names; the price of the price account stands in the market and in the adapter's account, taken in the same slot; the portfolio has no position; the four escrows are empty, unfrozen token accounts of the pool without delegate or close authority. The others say what each check read. Nothing is assumed about the accounts |
| `release_versions` | An accepted `AssertReleaseV1` was asked for the interface and the evidence schema that this Verifier knows |
| `terminal_ok`, `assert_resolved_reads`, `resolved_on_chain` | **When a market has ended** (`Ended`). An accepted `AssertResolvedV1` writes nothing and found the release as a record of the Register that names this Verifier, the pool as one of this release's Wrapper that names this release and this market, and in the market's own record the state of an ended market, with the number that the pool holds |
| `handover_checked`, `evidence_fresh`, `handover_sound_from_loader` | **What the Curve finds in vault and price account before a handover** (`Sound`), before it writes its record or calls another program: the release is the one that the curve names; vault and snapshot are the ones that the release names; the vault belongs to the Token program and has the length of a token account; the price account is the one that the curve's record names, belongs to the feed program of the release and has at least the length that the release asks for; and its time and its slot are recent by the runtime's clock, the time at most 60 seconds old and at most 30 seconds ahead, the slot at most 286 slots old (`Fresh`). `handover_sound_from_loader` says this of the accounts, the data and the clock as the loader laid them out (`Laid`). Time and slot are the words at the two places in its data that the release declares. That these places lie within the account, and that the feed program writes the truth there, is not part of it |
| `finalize_checked`, `shares_final`, `money_final`, `finalize_from_loader` | **What the Curve finds before it finalizes** (`Final`), before it calls another program: the phase is the handover's; release, pool, receiver, vault, snapshot, share mint, escrow and Verifier are the ones that curve and release name; the share mint counts the recorded supply, only the pool can mint, and nobody can freeze; the escrow holds what the handover recorded, the vault has grown by capital and buffer, and the receiver of the reserve holds no lamports. `finalize_from_loader` says this of the accounts as the loader laid them out (`Laid`) |
| `finalize_copies_checked` | What `finalize` copies into the Register record comes from a market and a portfolio that the program of the release's DEX holds, each with the length and mark of its kind, and the price unit of the data is the one that the price account names |
| `Loader.Register.operator_from_loader`, `operator_ok` | **Only the operator governs.** An accepted `ProposeOperator`, `CancelOperator`, `ActivateRelease` or `CancelRelease` was signed by account 0, which the config, a record of this program, names as the operator |
| `Loader.Register.proposal_from_loader`, `propose_window` | A proposed operator is neither the zero key nor the present one, and has at most `OPERATOR_PROPOSAL_MAX_SECONDS` after the clock's time to accept |
| `Loader.Register.successor_from_loader`, `proposal_ok`, `programs_ok`, `frozen_ok` | **What a release may be made of** (`Successor`). An accepted `ProposeRelease` was signed by the operator while no release was pending. Wrapper, Verifier, feed program and every component are programs of the upgradeable loader whose code account names no upgrade authority; the Wrapper is neither the Register nor the Curve; and the vault is an initialized, unfrozen token account of the quote mint. That such a program can no longer change is the loader's rule, and so is what the mark for executable accounts means (below) |
| `release_new`, `config_new` | The record of a release and the config are created only at an address without data that the System program owns. The state is the one in which the function that creates it begins |
| `pending_ok`, `initialize_by` | Only the pending release that the config names can be activated or cancelled. The config is created by the bootstrap key alone, with an operator that is not the zero key and a notice within its limits |
| `Loader.Register.resolved_from_loader`, `resolved_asks` | An accepted `MarkResolved` asked the program that the market's release names as its Verifier, about the release, market and pool that the market's record names. The flag was not set before and is written after that call succeeded. The call in the statement is not tied to the one that the runtime records |
| `WrapperNamed.fixed_ok`, `reserve_fixed`, `WrapperNamed.release_ok`, `reserve_curve` | At the fixed positions of a graduation and of a reservation stand the programs, the DEX, the vault and the quote mint that this Wrapper was built for, and the payer signs. The release is the one that the curve's record names, and it names this Wrapper |
| `payment_agreed` | The last redemption after a market's end pays at least the minimum of its instruction, and nothing only if byte 17 allows it |
| `back_fits`, `one_place`, `canonical_ok`, `pair_found` | Refusals of the Wrapper that no transaction is known to reach, as facts about an accepted run: the lamports of a closed record and of their receiver fit in a word together; every used place of the pool's portfolio is the one in the pool's market; a new request stands at the address that the search found; and the address of a reservation is one that a search found |

**Conditions.** They are premises, not results:

- In the state each premise names, the stack holds a list of the accounts, each given once. For `graduate_money`
  (`Entered`, about `a`) also the program's blocks and the address of the curve record, the data of account 24, with a stack pointer of at
  least 100,000 in `a`; for `handover_conserves` (`Paying`, about the entry) a stack pointer of at least 101,000; for
  `reserve_money` (`Ten`, about `m`) a stack pointer of at least 20,000 in `m`. These are address bounds.
- `Entered` and `Ten` are about states inside the run. The statements from the entry derive them from the same layout at
  the entry of the function: the list with each account once (`Start`, `Ten`) and a stack pointer of at least 120,000 for
  `graduate` and 21,000 for `reserveMarket`. Both follow from the loader's state for every accepted instruction
  ([From the loader to a function](#from-the-loader-to-a-function)). Accounts given twice or closer than their room are outside
  the statements.
- What a call leaves alone is not assumed: it follows from the runtime for successful calls (`call_outside`) and from how the program lists the accounts of its calls (`Listing`), which is proved for each of them. An account
  that a call is not given keeps its header except lamports and its first 4,104 data bytes, and so does one whose key is
  none of the keys that the call names as writable. An account that is given keeps its key.
- This needs the accounts to lie beside each other: apart by at least 10,328 bytes, and each with room for its data before the
  next one begins (`Beside`, `Spaced`). The statements from the entry of `graduate` and `reserveMarket` take as room the
  length of the data at the entry and 10,240 bytes (`roomOf`), which is what the loader leaves.
- The state records for each account the length of data with which it was serialized, the length in its header is at most
  10,240 bytes more, and so many fit its room (`Sized`, `Lengths`). The statements from the entry of `graduate` and
  `reserveMarket` ask that the recorded length is the one in the header (`Recorded`). The runtime model's loader records it
  so for every account that it serializes for the first time (`loaded_sized`), and it is still so for the list that the
  entry point gives to these two functions (`Wrapper.accepted_ready`). From there on it is proved, not assumed: nothing in a run changes the record, and the length in a header may change but stays within that bound. The runtime refuses a call that lengthens an account further, and the
  program's own steps leave the length as it is or, where a request is closed, set it to zero.
- So no premise of these statements is about what a called program does or writes. `graduate_joined` has one, `Ran`.
- `handover_conserves` also assumes that the curve record's key is none of the keys of the five accounts that its calls may
  write. The calls name the record as read only.
- For the Curve's trades, reset and sweep, too, nothing is assumed about what a called program leaves alone. Their
  premises are: the accounts lie above the stack and do not overlap (`Input`), 2,048 bytes of stack for a purchase, 1,024 for
  a reset and 4,096 for a sale and a sweep, and instruction data that lies above the stack and, for a purchase, does not overlap the
  curve account. The statements about addresses at the calls also need the accounts to lie beside each other (`Spaced`),
  with their lengths recorded (`Lengths`); they hold for the calls of a run that fails later, too. Those about the recorded
  reserve after a trade or a sweep need, further, an accepted run and that the curve account's key is none of the keys of the accounts that the calls may write (`KeyApart`): five for a trade, three
  for a sweep. The function does not check this. For an accepted instruction the layout and these keys follow from the loader's
  state (`Curve.accepted_ready`).
- `graduate_money` assumes that the vault and the market's buffer do not overflow a word with what is added. The
  statements from the entry do not assume it and state the sums modulo 2^64.
- `serves_own_curve` and `market_starts_once` assume that two different lists of seeds have no common address (`Apart`), for
  the lists of the two runs only: those of the two markets and, for the first, those of the two pools. `ReserveMarket` is
  not given the pool as an account, so there the list of its market is taken with every address, one per bump, that the
  pool's seeds have. Addresses are SHA-256 digests, so the assumption is not proved. For two numbers of one pool it is
  evaluated over all 256 bumps. Both theorems need the layout at the entry (`Ten`, `Laid`) and the instruction data and the
  program's id above the stack, as the loader leaves them.
- `record_in_place` makes the same assumption (`Apart`) for the two lists of seeds of the curve record: with the offer and epoch
  that it names, and with those that it was opened for.
- An offer is a SHA-256 digest. The model computes it as the runtime's hash call does (`sysSha256`): that the validator's
  call returns the same is assumed. That two different sets of terms have different digests is assumed too, and no theorem
  above uses it: each speaks of the offer of the terms that were given.
- `hands_over_once` assumes a history `Lived`: accepted instructions of one Curve program with one key as the curve, each with a
  `Small` input, and each finds the phase that the one before left. That the transactions of a chain give such a history, also if
  the account is removed and made again, is not proved. Two things speak for it: only the program that owns an account may write
  its data, which is a rule of the runtime, and the one write of the Curve into another curve's record, the mark `overtaken`, is
  another byte.
- `reserve_call` has the premises of `reserve_money_from_entry`, and the instruction data and the program's id lie above the stack.
- `terms_asked` and `handed_closes` assume that Core receives the bytes that stand in the Wrapper's memory at the call
  (`Handed`), and `handed_closes` also that Core accepted that call.
  `reserved_closes` assumes that and the rest of the call (`Called`): the program that runs is account 8 of the reservation,
  and its four accounts, dex, market, mint and price key, have the keys of the reservation's accounts 2, 1, 3 and 4.
  `reserve_call` proves that the Wrapper asks for this; that the runtime does it is the premise, listed under
  [What is assumed](#what-is-assumed). `reserved_closes` also assumes that Core accepted that call.
- `closes_iff_empty` and the two after it assume that the three calls are well formed and follow each other (`Ending`): each has
  its accounts, once each and writable, and one byte of data; each finds the market as the one before left it, the first as it
  is stored; and the lamports of the payer have room for those of the market. `closes_iff_empty` also assumes that buffer and
  insurance have a sum below 2^64, and that the market is `Unused`: open interest and units of both sides, active legs, the sum
  of the gains, the realized pool and the accrued rewards are all zero. That is a condition on the market as it is stored when
  the first call begins, not on its history: no theorem derives it from nobody having traded. For a market just made it is
  proved.
- `pool_starts_once` and `market_starts_once` take the premises of the pool history: it begins with a pool as the Verifier
  accepts it (`Fresh`), and each instruction begins with the accounts as they are stored (`Loaded`).
- `graduate_vault_delta` also assumes that the vault's key is none of the keys of the six accounts that the Curve's `handover`
  gets as writable.
- `graduate_joined` assumes that the Curve's `handover` ran for the Wrapper's call (`Ran`). The states right before and after
  the call are those of the run (`Cut`). Between them the Curve's function was accepted; the program that ran is account 23,
  whose key `graduate` checks; it got the ten bytes that the Wrapper sends, `handoverOp` (30) first (`handover_order`), and
  the fifteen accounts with key, owner, length and data as they stood in the Wrapper's memory, laid out as
  `handover_conserves` needs them; the Wrapper got back the six writable ones as the function left them; and the Token
  program left the lengths of the five that it may write. The last is a property of the Token program, the rest of the
  runtime, the loader and the Curve's entry point. `Ran` states no amount that is moved. It is listed under
  [What is assumed](#what-is-assumed).
- `graduate_joined` also assumes of the accounts at the entry (`Parties`) that the vault's key is none of those of the six
  accounts named above, the curve record's none of those of the other five of them, and the share mint's none of those of the
  accounts that may be written before the call; and that the two escrows are at least as long as a token account and the
  share mint as a mint. The loader gives one key one place, and the Curve makes the escrows and the mint with these lengths;
  `graduate` does not check it.

**Not proved.**

- That Core's vault, the pool's portfolio, the market and the buffer receiver are at the end of `graduate` still long enough
  for the fields that `graduate_vault_delta` and `graduate_joined` name there. `Ran` keeps five lengths, and only through the
  `handover`. Later calls may write these accounts, and `graduate` then compares the words, not the lengths.
- That the calls run the called programs, listed under [What is assumed](#what-is-assumed). Upstream provides conditional
  call-to-execution theorems
  (`LeanSVM.Verify.AcceptedAll.ran` with `Deployed`, used by `Percolator.Insurance.Proofs.DepositArrives`). We have not
  established their handler, invocation, serialization and writeback premises for these calls. The premise we cannot meet is
  `Presents`: it needs the caller's account infos, stored lengths, privileges and slots as the runtime serialized them,
  and upstream derives it (`presents_of_tables`) for callers written as its handlers, from a memory that is the
  transaction's input outside the stack and the data the caller wrote. These programs marshal their calls by hand. Of
  serialization the premises above only fix the recorded lengths.
- So `graduate_joined`, which says what left the curve's escrows and that the share supply is unchanged across `graduate`, has
  `Ran` as a premise. Without it, in `graduate_vault_delta`, the amounts in the receivers and the vault rest on
  the checks of the balances the calls left, not on the Curve's `handover` having run or on upstream's statements about Core.
- That the market's buffer in `a`, when the `handover` has returned, is the one at the entry, or zero. `graduate_joined` too
  compares it from there on only. The Adapter's `Crank` before the `handover` gets the market as writable, and what it leaves
  is not derived. That the buffer of a market just reserved is zero (`created`) does not carry over: anybody may pay
  into it before the start, and `graduate` does not ask for an empty one.
- That a failed graduation leaves nothing behind, and that strangers cannot block one: the runtime's atomicity and account
  rules. The harness tests them.

Still open about the reservation:

- That the curve records given to `reserveMarket` and `graduate` stand at the canonical address of their offer and epoch.
  The Wrapper checks owner, length and mark, and derives the pool from the account's key. The Curve checks the address when it opens a curve (`open_place`), and that
  nobody but the Curve writes such a record is a rule of the runtime. The Wrapper also accepts any bump for the pool, and the
  Verifier only the canonical one.
- That only the Wrapper creates the market, that it starts without a price and that no token moves. The tests look at
  these; no theorem here states them.
- That the pool that a `Graduate` made is the one that the Verifier accepts behind it, as one theorem over both
  instructions. For the pool that an accepted `AssertGraduationV1` names, the beginning of its history is proved
  (`graduated_from_start`). One premise of it the Verifier does not check: the share mint is not the release escrow.
- That the transactions of a chain keep a curve's phase between its uses, so that they are a history `Lived`. Within one
  `FinalizeHandover` nothing is open: it calls the Verifier and the Register before it writes the graduated phase, and
  `finalize_ends` states phase and reserve at its end.
- That nothing else changes the market between the reservation and its end. Core lets anybody wind down a market with an old
  price, and resolve it; the closing can then go on from there. The order of the three calls with others between them is not
  part of the theorems.
- An unused reservation with money in its buffer or insurance cannot be closed ([limits](../../../docs/TRUST.md#its-limits);
  `harness/tests/graduation/limits.rs`, `an_unused_reservation_returns_its_rent`, makes both deposits). At the
  resolution the insurance, for which nobody holds the key, becomes a reward, and a reward keeps the market open as the
  buffer does.
- That the money then stays for good, and with it the reservation's rent, the rent of one market account, and its number. This is
  read from the sources, not proved. Core pays a buffer out only with the signature of the market's buffer key
  (`Core/Impl/PotPayout.lean`) and a reward only with that of the recipient (`Core/Impl/ClaimReward.lean`). The first is the
  pool's address and the second one derived from the pool, so that only the Wrapper can sign for them, which rests on the
  runtime's rule for derived addresses. The Wrapper asks for either payment only in `settleFees` (`LpFees.lean`), and every
  instruction that gets there first requires the market that the pool records (`marketBindings`, `LpMarket.lean`). An unused
  reservation is in no pool's record. No money of a curve or a pool is in it, and the pool can start with another number.

What Core, the Adapter and the matcher do with the calls is upstream's and the matcher's matter. Leaving a curve
before its market runs, by a sale and by a reopening, is proved for the Curve of this generation: `sell_from_loader` and
`reopen_from_loader` in `sources/proofs/LoaderCurveJoined.lean`.

The harness compares balances and the share supply on its runs.

## Compute

A transaction may use at most 1,400,000 compute units. Measured in the harness: `ReserveMarket` 20,590, with the filling
purchase 27,104; publication, `Graduate` and `FinalizeHandover` together 144,481; a first trade 10,015.

These depend on the pool's addresses. Every program address is searched by trying bumps from 255 downwards, and each
further try costs 1,500 units, so another pool or other program identities measure differently. There is no fixed upper
bound below the limit: a search may take up to 255 tries. `ReserveMarket` makes five searches and a graduation
thirteen, and each try succeeds with a chance of about one half. The graduation above has 17 further tries and room for about 830 more, so
it exceeds the limit only if one of its searches takes more than 65: a chance below 1 in 10^18 for a pool. A client has to request the limit.

Publication, `Graduate` and `FinalizeHandover` with both compute budget instructions need an address lookup table: 1,080
bytes with the one of the harness, 1,447 without, where a packet holds 1,232.

## A trade bound to a portfolio

`AssertPortfolio`, opcode 17 of the Wrapper with the released data of 51 bytes, checks what a portfolio holds in one market. It
takes the portfolio and the market, needs no signature, only reads, and is for every trader. Beside a trade it makes the
whole transaction fail if a selected condition does not hold at its place. The portfolio and the market have to be Core's and of the
release's DEX, and the market has to have the signed number: a market that was made again at the address of a closed one has
another. A portfolio that names the market by its key or its number alone, or twice, is refused.

| Bit | Condition | Code |
| --- | --- | --- |
| 0 | side and raw quantity are the signed ones | 1460 |
| 1 | the position is worth no contract | 1461 |
| 2 | the market owes the position at most the signed gain | 1462 |
| 3 | free capital is at least the signed amount | 1463 |
| 4, 5 | the owed gain, the free capital are exactly the signed ones | 1466, 1467 |
| 6 | free and locked capital together are exactly the signed sum | 1468 |
| 7 | the position is worth exactly the signed contracts | 1469 |

The first selected condition that fails decides. 1465 is a wrong market, 1472 a wrong portfolio; the released code for a portfolio,
1464, has another meaning here (`errOtherMarket`).

Core may fill an order in part. A trade is therefore bound by two assertions with bits 0 and 7, one right before it and one right
behind it with the holding after a full fill, the second with bit 3 too (`AROUND_TRADE` in `client/portfolio-assert.mjs`). One of
the two alone does not bind the filled quantity. With both, another fill passes only where Core's rounding hides it, on a side
that was cut. Two fills that begin and end alike differ by at most two units, each a millionth of a contract: by none when the
position is closed, by one when it is reduced, turned to the other side or opened from nothing, by two when it is added to. This
is derived by hand from Core's rounding (`Impl/TradeSides.lean`) and not a theorem here. Two are possible: a buyer with 2 raw
units long, worth 1 contract, has 11 units worth 7 after a fill of 5 with 13 units and 7 contracts on the long side, and after one
of 7 with 37 and 26, where the seller closes 11 and 10 units. The client's tests have this case and a count of small ones, the
harness one with a difference of one. `afterFill` of the same file gives the holding after a full fill; the harness compares it
with Core's. The two assertions add 144 bytes and about 1,150 compute units to a transaction.

`LpAsserted.lean` of `sources/proofs/` is about an accepted run:

| Statement | About | Conditions |
| --- | --- | --- |
| `accepted_holds` | program, `assertPortfolio` | accepted run, and the address of the portfolio's account lies where the runtime puts accounts. With the data of the two accounts read by Core's own decoders: owner, length, mark and DEX of both are as above, the market has the signed number, which is not zero, and is active, winding down or resolved. At most one position in use names this market, by key and number, and none by one of them alone. Of this position, or of Core's empty place if there is none, every selected condition holds, with the contracts as Core counts them (`contracts` of its audit) and the sum of the capital without overflow. The state is unchanged, so no account changed and no call was made |
| `asserting_met`, `worth_five`, `nothing_there`, `refused` | program, `assertPortfolio` | none: in states of bytes, one accepted run with seven conditions and a position of 7 units worth 5 contracts, one with all eight and no position, and eleven runs with one thing wrong, each refused with its code. The premises of the theorem and of the step of a history hold together in the first |

They leave open what a trade between two assertions did beyond these values, at which price it was filled, and that Core changes
nothing else. An accepted run says nothing about a condition that was not selected. That a refused instruction undoes the
whole transaction is the runtime's part. Nor do they say when a run is accepted; the harness compares that with a count of its own.

## The pool's shares

A holder deposits, asks to redeem, and leaves the usual way: what is free is paid now, what is not stays theirs as
shares. Nothing is locked, set aside or settled later.

**The pool's account.** While the pool's market is not gone, `ExecuteLpRequest`, `RedeemResolved`, `RecoverOrphan` and
`SettleFees` take the account that the pool names only as a portfolio of the release's DEX in Core, by its owner, its
length, its marker and its DEX (`1472`). Once the market is gone, `RedeemResolved` and `RecoverOrphan` still ask it before they value the portfolio; returns of
requests and the settlement of fees go without it.

**What a deposit signs.** In a running market a share costs `(E + R + B) / T`: with the pool's gain that is not paid yet
`R` and the market's buffer `B`, which a holder who leaves does not take along. A deposit of `D` mints
`m = floor(D * T / (E + R + B))` shares for `C = ceil(m * (E + R + B) / T)`. Leaving with them at once would pay
`floor(m * (E + C) / (T + m))` less the exit fee. The difference to `C` is signed with the request as the most that may
be lost; an execution that finds more does not take the deposit.

**The worse of the mark and the look.** The published price follows its source in small steps, so the mark can still be on its
way while the source already shows where it goes. In a market priced from a pool, while the pool has a position, the
Wrapper therefore also reads the last look, which is the source's price without the limit per step. With `d` the
contracts of the position times the difference between the mark and the look, rounded up:

- Where the pool gains by the look, a deposit pays for that too: `B + d` stands for `B` in the formulas above.
- Where it loses, a redemption is paid out of `max(0, min(E, E + R - d))`: the unpaid gain bears the loss first, as in
  Core. The largest loss that a deposit signs is checked against the same figure.
- How many shares a redemption burns, and the reserve, are counted at the mark as before.
- If the pool has equity at the mark and nothing is left of it at the look, no share is burned; the request waits.
- The look must be of the slot of the execution, and it must have a price (`1474`). Anybody can take it, in the same
  transaction.
- **Anybody but the user of a request executes it only near the mark**: a redemption while the loss that lowers its
  payment is at most 0.2% of `E`, a deposit while the pool's gain up to the look is at most 0.2% of `E + R + B`, the part
  that the exit fee takes. Farther away the request stays (`1473`) and waits for a nearer look, while its user executes it at
  any look within the signed limits. So somebody else's execution costs a user at most about as much as the exit fee. After
  a real move of the price others wait until the mark has followed: 80 to 90 seconds after 10%, about the whole
  window of 1,500 slots after 30%. Whoever disturbs the price in every slot can hold off others' executions, not the user's own.
- The client brings the price in transactions of its own, in every round, and only then sends the look with the execution:
  refused together with them, the steps of the mark would be rolled back, and the next attempt would meet the same. Where the
  pool cannot be looked at (`1474`) it says so and sends nothing: the record and the crank bring no look.
- A pool without a position, a price from Pyth, which has no looks, a market that is no longer running and
  `RedeemResolved` are priced as before.
- If Core has already refreshed the market in this slot and the look moves the price, the mark cannot follow in the same
  slot, and the execution is possible from the next slots on. After 1,500 slots a request can be returned without any price.

- The client signs the amount times one setting, the slippage, 3 percent unless changed (`--slippage`, or an exact
  `--max-loss`), and as the least number of shares what the deposit buys now less the same part (or an exact `--min`). With `--slippage` or its default it builds no deposit
  while the pool needs more, and says how much. If it cannot read the pool's value, it asks for `--min`; with that named it
  signs amount times slippage without this check, and the program holds that limit. An explicit `--max-loss` is signed as given.
- The figure covers the unpaid gain, the buffer and the exit fee, at the values of the execution. Money that is added to
  the buffer after the signature counts.
- It does not cover what happens afterwards: the pool's trading results move what a share is worth. Nor does it say when
  the money is free.
- Deposits and redemptions of others at unchanged values do not lower what a share is worth in cash.
- A gift to the buffer can lift the figure above the signed one. The deposit then waits, and the gift stays in the
  buffer.
- `model/deposit.mjs` states the rule by itself, with [vectors](model/deposit-vectors.json);
  `harness/tests/lp/signed_loss.rs` holds the compiled program against it.

**What a redemption gives.** In a running market, with `E` the capital and locked margin of the pool's portfolio, `T` the
shares outstanding and `V` the value of the pool's position at the mark (its contracts times the mark):

- Free is `Q = max(0, min(free capital, E - reserve))`. Free capital is what Core lets leave.
- **The reserve.** While anything is open in the running market, it is the larger of four times the larger open side and
  two and a half times `R`, the market's ceiling per side (Core's `maxOi`), both at the mark and rounded up; the pool's own
  position counts in its side. It is then never less than 1.025642 USDC (`LP_RESERVE_LEAST`): Core takes no position with less
  than 1 USDC of margin, whatever its size, and the rest is the highest trading fee on the largest value for which this
  matters. It is never less than 3.33 times `V`. With nothing open there is no reserve beyond that,
  so everything is free. It holds also while the pool itself has no position, and then too a redemption is priced only at
  the mark that the evidence shows (`1418`). A figure that does not fit a 64-bit word counts as the largest one: nothing
  is free. The figure is rounded up twice, so it can be up to three base units above a single rounding. The matcher has no
  rule of its own for it; its limit stays `R`.
- While anything is open, a redemption waits as long as the mark still runs after the price; a price that stands still is
  reached. A request can be got back after 1,500 slots, and a market without a price for more than 9,000 slots can be
  ended.
- In small markets the least amount is what counts (`harness/tests/lp/least.rs`: targets of 2, 3 and 15 USDC, both
  leverages, the lowest and the highest trading fee, at the first price and after a fall by four fifths). Every
  close there goes through after all have taken what is free. That is why the least target is 2 USDC: the pool of a
  smaller curve would hold less than the least amount, and pay nothing out while anything is open.
- The reserve is counted at the mark of the redemption. After a large rise of the price a small market can need more for
  one whole close than was kept: then the close goes in parts or waits until the pool has new money.
- What the reserve gives: positions that are opened or filled after others have left the pool can still close, also after
  the price has moved, in the states of `harness/tests/lp/left.rs`: with moves from a third to three times the price,
  and, where the coin had doubled or tripled before the positions were opened, at that price and at half of it. It is not
  a proof for every state. In particular, where the price has risen after others left, a further rise can make a close
  go in parts or wait until the pool has more money. One small open position holds back the part of the ceiling.
- Burned are `min(asked, floor(Q * T / E))` shares. Their payment is `floor(burned * W / T)`, with `W` the smaller of `E` and
  what the pool has at the look ([above](#the-pools-shares)), less an exit fee of 0.2%,
  rounded up. The fee stays in the pool and is the other holders'. With `--flags 2` or `3` the other shares go back to
  the holder.
- The last shares of a pool pay no fee, because nobody would be left to own it. No fee is taken after the resolution, and
  none on a request that goes back.
- A position needs at least one USDC of margin, the smallest maintenance margin of a market; no more than the money it has
  is ever locked.
- A request is **in full or nothing** unless its flags say otherwise: `2` takes what is free, `1` accepts a payment of
  nothing, `3` both. The client's own choice is `2`.
- A request that an execution cannot fill as signed, whether deposit or redemption, **waits**: the money or the gain of
  the moment does not meet its limits, or not all of it is free for a request in full or nothing. Only its holder's
  execution then ends it, and what went in comes back. Anybody else's execution is refused with `1473` and changes
  nothing, so the request can still be filled, within the signed limits, by anyone's execution inside its window of
  1,500 slots. It waits in the same way, for everybody but its user, while the look is too far from the mark. After the window, or once the market is no longer running, anyone's execution returns it.
- `minOut` and `maxForfeit` are stated for the shares asked for and hold for the burned part in proportion. The least
  payment is `ceil(minOut * burned / asked)`, and the most unpaid gain given up is `floor(maxForfeit * burned / asked)`.
- A pool with `E = 0` at the mark burns the shares of a request that accepts nothing.
- A request is priced within 1,500 slots of being made. At age 1,500 slots anyone can execute it to return the escrowed
  asset to the holder without pricing.
- What is free goes to whoever executes first. **There is no date for the rest**: it becomes free when the pool's
  position or the open positions get smaller, when others deposit, when the pool gains, or when the market is resolved.

The reserve, the pricing window and the exit fee are constants of the [policy](sources/policy/PerpUpG0004/Policy.lean)
(`LP_RESERVE_OPEN_BPS`, `LP_RESERVE_CEILING_BPS`, `LP_RESERVE_LEAST`, `LP_RESERVE_POSITION_BPS`, `LP_PRICE_WINDOW_SLOTS`, `LP_EXIT_FEE_BPS`);
all but the last are working values.
[`model/redeem.mjs`](model/redeem.mjs) states the rule by itself, with [vectors](model/redeem-vectors.json);
[`harness/tests/lp/reserve.rs`](harness/tests/lp/reserve.rs) holds the compiled program against it. Opcodes 13 and 14 of
the released line are retired, and the words at 504, 512 and 608 of the pool stay zero. The opcodes 7, 9, 10, 12, 15 to
17 and 21 to 23 keep their meaning. The request of a redemption carries the deposit for its record instead of a lot, so
its accounts and data differ from the released ones.

What the new Core changes:

- A pool is valued after Core's refresh of its portfolio in its one market: capital `F`, locked margin, the gain that is not
  paid yet `R` and, while the market is active, the market's buffer `B`. A deposit pays `(F + margin + R + B)` per share and
  is not taken when leaving at once would lose more than signed. A redemption is paid from capital and margin; its part of `R` is
  given up within its stated limit.
- A request is priced at the mark that the newest evidence shows, and at the look of its slot where that is worse for
  whoever asks.
- The reward pot is split four to one between the pool's capital and the treasury. The buffer pot is the pool's after the
  resolution, and only what is left of it then.
- There is no capacity refresh and no pause; the matcher replaces both.
- In a resolved market a holder redeems after every position was claimed, which anyone may do. For
  `RedeemResolved` the client says what is waited for, with a next step or what is missing, and no amount before that.
  For a pool that cannot pay its loss, and whose portfolio Core therefore does not refresh, that step is the fee
  settlement where the unsettled reward covers what is missing, and otherwise Core's liquidation (opcode 12). In the
  states of `harness/tests/lp/differential.rs`, drawn and fixed, the programs accept each step that it names; other
  states are not tested. The client reads the pool's portfolio only: it does not see whether a trader's portfolio needs
  the liquidation.

### What is proved of the pool's shares

The statements are in `sources/proofs/`. The model of the arithmetic and of a request is `LpModel.lean`, the decision table
`LpDecision.lean`, who gets what `LpPots.lean`, what leaving right after a deposit costs `LpLoss.lean`. The redemption is in `LpRedeemSteps.lean`, `LpRedeemed.lean`,
`LpExecuteSteps.lean`, `LpReturned.lean`, `LpExecuted.lean`, `LpRedeemValue.lean`, `LpReserve.lean`, `LpRequestSteps.lean` and `LpRequested.lean`,
the deposit in `LpDeposited.lean`, `LpDepositSteps.lean` and `LpDepositValue.lean`, the fee settlement in `LpFeeCalls.lean`,
`LpFeesSettled.lean` and `LpFeesMet.lean`, payouts in `LpPayees.lean`, `LpResolved.lean` and `LpPayouts.lean`, what every
instruction leaves alone in `LpPassing.lean`, `LpRedeemPass.lean`, `LpCancelled.lean`, `LpTerminal.lean`, `LpAsked.lean` and
`LpLeaving.lean`, and a pool's history in `LpHistory.lean`, `LpHistorySteps.lean`, `LpHistoryQuiet.lean`, `LpStored.lean`,
`LpFounded.lean`, `LpRefreshed.lean` and `LoaderGraduated.lean`. The files whose names end in `Checks` and `LpRedeemRuns.lean`, `LpRequestRuns.lean`
evaluate concrete runs with stand-ins for the called programs: tests, not proofs.

The statements about the program hold whatever the called programs do, unless a row names a premise about them. "Accepted run"
is a condition where a row says so.

**Requests and receipts of the model**

| Statement | About | What it says |
| --- | --- | --- |
| `escrows_cover` | model | after every sequence of steps from the start, the escrows cover all pending deposits, pending redemptions, receipts and fees |
| `receipt_collectible` | model | in every state that meets the whole invariant of the model (`Inv`), of which that property is one part, the owner can collect a receipt, in every phase, for exactly what is owed; the receipt is gone afterwards |

**A redemption while the market runs**

| Statement | About | What it says |
| --- | --- | --- |
| `full_redemption` | model | if the quote of the redemption at the mark covers the whole request, all its shares are burned and the payment is their whole part of the equity at the worse of mark and look, less the exit fee. It does not say that the execution goes through |
| `paid_from_free` | program, `executePriced` | accepted redemption that pays: the payment is at most the pool's capital, and after it the equity still covers the initial margin and the reserve, each on its own. The reserve is the word that the program computed; the next rows say what it covers |
| `reserve_left` | program, `executePriced` | accepted redemption that pays, with the figures read after Core's refresh and the fee settlement: **the equity that it leaves is at least the reserve.** While anything is open in an active market, that covers four times the larger open side and two and a half times the ceiling per side, both at the market's mark, for all amounts, and 1.025642 USDC. It also covers 3.33 times the value of the pool's own position as the program computes it. That a later close finds enough money in the pool is tested in some states, not proved |
| `open_reserve_carries` | model | what stays while anything is open is at least the initial margin, Core's least margin included, of any position up to the larger open side, together with the fee for taking it, at every leverage and trading fee of an offer. For a side that was not cut, and before any later loss of the pool |
| `no_reserve` | program, `executePriced` | accepted redemption: with no contract open in the market and no position in the pool's portfolio, in the same figures, the reserve is zero |
| `redemption_at_mark`, `accepted_reserve` | program, `executePriced` | accepted redemption: **if anything is open in the market at the entry, the market's mark is the price in the price account**, also when the pool has no position. That Core's refresh, which follows, leaves the mark, the open sides and the market's status as they are is not proved. `accepted_reserve` joins this with the rows above for one run; its premises are that the run redeems and that no more shares are asked for than there are |
| `worth_numbers` | program, `executePriced` | accepted redemption: the shares burned are the model's `burnable`, that is all of them, or as many as the free quote is worth, rounded down. The payment is their part of what is left of the equity at the look (`worthOf`: the equity after the fee settlement less the drop), rounded down, less the exit fee: 0.2% of it, rounded up, and nothing if the last shares end. **Shares burned and shares that go back or stay owed are together the shares asked for** |
| `no_dilution` | program, `executePriced` | accepted redemption: **the equity for each share that stays does not fall, the exit fee included.** The equity is capital and locked margin after the fee settlement. Core's later changes of the margin are not part of it |
| `no_dilution_at_look` | program, `executePriced` | accepted redemption: **the same holds at the look**: the equity less the drop up to the look, for each share that stays, does not fall, for the same mark and the same look |
| `priced_values_ok`, `Accepted.looked`, `Priced.fresh` | program, `readPriced`, `executePriced` | accepted redemption at a price, and accepted deposit that mints: **if the pool has a position and the price is not Pyth's, the last look was taken in the slot of the clock and has a price above zero**, both read in the price account at the entry. Rise and drop are the move that `lookMove` computes, on the side that `lookGains` names, the drop less the pending profit. Without a position, or with a Pyth price, both are zero. That a look shows the true price is not stated |
| `signed_bounds` | program, `executePriced` | accepted redemption: the least payment and the most pending profit to give up were signed for all shares. For the burned part each holds at the same rate, as exact products. A payment of zero, and a part, are taken only with the holder's flag for it |
| `Accepted.filled`, `Accepted.by_user`, `unfilled_refused` | program, `executePriced`, `executeRedemption` | **an accepted execution by anybody but the user of the request fills it**: it redeems within the signed terms, as the rows above say. If an accepted run gives the shares back at a price, the caller, account 0, is the user. A request that cannot be filled as signed, `unfilled`, ends the deciding function with error 1473 for anybody else, and the runtime discards what a refused instruction wrote. `unfilled`: all or nothing was asked for and not all is free, or no share would be burned, or nothing is left at the look of a pool that has equity at the mark, or a signed limit is missed |
| `Accepted.near` | program, `executePriced` | accepted redemption by anybody but the user of the request: `drop * 10,000 <= equity * 20` in the values that the run read, `drop` being the loss up to the look beyond the unpaid gain |
| `redeemed_supply` | program, `executePriced` | accepted redemption: the supply falls by exactly the burned shares |
| `owed_covered` | program, `executePriced` | accepted redemption whose payment stays owed, if the balance of the deposit escrow and the payment have a sum below 2^64: the escrow covers the pending deposits and the owed quote if it did before |
| `redemption_model`, `Accepted.model` | program and model | accepted redemption: for every model state with the figures read after the fee settlement and the pool's amounts at the entry, the model's decision is to redeem too, with the same shares and payment, and it ends with the supply, capital, pending shares and owed amounts of the exit. Premise: equity and pending profit have a sum below 2^64. The reserve is one of the figures. It is not stated that the model's `step` accepts the request |
| `request_orders` | program, `executeLpRequest` | any run for a request to redeem, from the entry of the function: it makes at most Core's Refresh, the calls of a fee settlement, and then either the transfer of the shares back, or the burn, the transfer of the shares that are not burned back to the owner, and Core's withdrawal of the payment, in this sequence; or, without a price, at most the one transfer back. Accepted run: at the entry the pool, its accounts, the request, its owner and the owner's two token accounts are those that the records name (`Checked`) |
| `Accepted.at_price` | program, `executeLpRequest` | accepted run of a priced request: the books from the entry to the exit are those of a redemption (`Worth`, `Executed`) or of a return (`Returned`), for the values that this run read |
| `Accepted.unpriced`, `Accepted.late` | program, `executeLpRequest` | accepted run of a request without a price: it settles no fee and redeems nothing. **A request 1,500 slots old or older, or in a market that is not active, is only returned.** The slot is the one that the runtime gives when the program reads the clock |
| `prices_timely` | program, `pricesRequest` | a request is priced only in an active market and less than 1,500 slots after it was made |
| `redemption_passes` | program, `executeLpRequest` | accepted run: the request is closed, or it is the receipt for what stays owed. The run writes nothing but the pool, this request and the listed accounts |
| `far_kept`, `stranger_near` | model, deposits and redemptions | a priced execution by anybody but the owner is refused where the look is too far from the mark, and an accepted one had a look near it |
| `unfilled_kept`, `stranger_fills`, `unfilled_returned`, `late_returned` | model, deposits and redemptions | the step of a priced execution: a request that cannot be filled as signed is refused to anybody but its owner, who gets the asset back; so an accepted step of somebody else fills it. Once the window is over or the market is not active, whoever executes gives the asset back |
| `last_holder` | model | an accepted execution for the holder of every share, with the whole equity free, pays the whole equity at the worse of the mark and the look, without a fee. Where the pool loses nothing up to the look beyond its unpaid gain, that is the whole equity |
| `redemption_keeps`, `deposit_keeps` | model | a redemption or a deposit that is executed does not lower, for each share that stays, what the pool is worth at the worse of the mark and the look, nor what a joiner pays there, at an unchanged mark and look |
| `scaled_exact` | program and model | `scaledUp` is the product divided and rounded up, or the largest word where that does not fit, for all amounts and a divisor above zero |
| `reserve_exact`, `open_reserve_exact`, `available_exact`, `burned_exact`, `share_exact`, `fee_exact`, `forfeit_exact` | program and model | each 64-bit function of `LpMath.lean` computes the model's number: `burned_exact` if no more is free than the equity, `share_exact` and `forfeit_exact` for a part of a supply above zero, `forfeit_exact` also only if equity and unpaid gain have a sum below 2^64 |
| `start_inv`, `run_inv` | model, every reachable state | the deposit escrow covers the pending deposits and the owed quote, the share escrow the pending and the owed shares, and each of the four is the sum over the requests |
| `redemption_holds`, `deposit_holds`, `step_holds` | model, every reachable state | the equity for each share does not fall through a redemption, a deposit, or any other step that is not trading. So nobody who stays loses to somebody who joins or leaves. Trading, with its gains, losses and fees, is left out |
| `redeem_met`, `request_met` | program | the premises about the entry hold in a concrete state of bytes |

A redemption that is accepted needs one more premise for these numbers: a pool **without equity** has at least the shares that are
asked for. The program compares the supply after the burn as a 64-bit word, and the Token program refuses to burn more than there
are. `LpRedeemRuns.lean` has a stand-in that burns more, and that run is accepted.

**Fees, deposits, payouts and what an instruction leaves alone**

| Statement | About | What it says |
| --- | --- | --- |
| `deposit_no_dilution` | arithmetic | the joiner paid at least the minted share, rounded up, of equity, unpaid gain, buffer and the rise up to the look; at most the unpaid gain arrives |
| `buffer_has_one_place`, `buffer_released_once` | model, every reachable state, and from the resolution on | the run starts with the buffer in the market's pot |
| `cash_conserved`, `resolution_cash` | model, from the resolution on | the pool was not swept when the market was resolved |
| `executeLpRequest_current` | program, `executePriced` | accepted run: the round was posted after the request and the evidence is current; with a position, the mark is the price |
| `executed_or_returned` | program, `executeLpRequest` | accepted run: it ends in `executePriced` or in the return of the escrow |
| `current_after_refresh`, `refresh_accepted` | program | accepted run with a position: Core's Refresh was called and accepted before fees were settled and values read |
| `settle_gone` | program, `settleFees` | any run whose market is gone: no call, and an accepted run changes nothing |
| `settle_orders` | program, `settleFees` | any run whose market is not gone: it orders at most these calls to Core, in this sequence: ClaimReward for the reward that the market records at the entry, DepositCollateral out of the fee escrow for the pool's part of it, computed with the carry recorded at that call, and in a resolved market WithdrawBuffer for the whole buffer recorded at that call and DepositCollateral for the same amount. An amount of zero is no call. A failed run may stop after any of them; the amounts of calls it did not reach say nothing. Accepted run: the checks listed in `Checked` hold, whatever Core did |
| `settle_books` | program, `settleFees` | accepted run under the premises below: what the pool holds for the treasury rises by the treasury's part as natural numbers, the lifetime total by the same amount modulo 2^64, the carry is the next one, and every other word in the first 4,104 data bytes of the pool stays |
| `settle_exact` | program, `settleFees` | the same, and the carry at the entry is below 10,000: the pool's part is four fifths of the reward with the carry, rounded down, the treasury's part is the rest, both as natural numbers, and the new carry is below 10,000 |
| `settle_money` | program, `settleFees` | accepted run under the premises below, as 64-bit words that wrap: the balance of the fee escrow rises by the treasury's part, the capital in the pool's portfolio by the pool's part and the withdrawn buffer. If the market was resolved, no buffer is left in it |
| `settle_keeps_other` | program, `settleFees` | accepted run under the premises below: every account that is not the pool and that no order names as writable keeps its header except lamports and its first 4,104 data bytes, so requests and escrows stay |
| `settle_keeps_treasury` | program, `settleFees` | the same, and the fee escrow's balance and the treasury's part have a sum below 2^64, which the program does not check: if the balance covered what the pool holds for the treasury, it does afterwards |
| `refresh_runs`, `refresh_keeps` | program, `callRefresh` | any run: at most one call, Core's Refresh of portfolio and market. Accepted run under the premises below: every account that the call does not name as writable keeps the same bytes as above, the pool among them |
| `fees_meets`, `orphan_meets`, `terminal_meets`, `request_meets` | program, `settleFeesAlone`, `recoverOrphan`, `redeemResolved` and `executeLpRequest`, the instructions that call `settleFees` | **They call it where the premises below hold.** Accepted run whose accounts have the layout that the loader makes: put in the place of `settleFees` any function that does the same as `settleFees` in every state in which the premises of the statements about it hold for an accepted run (`Met`), and that may do anything elsewhere (`Agrees`), and the instruction still runs to the same end. So whatever those statements say of a fee settlement holds of the one inside an accepted instruction. `holes` and `request_hole` say that the instructions with `settleFees` in that place are the released functions, by definition or by the split of the checks. For `executeLpRequest` it covers deposits and redemptions. A priced execution settles the fees before it decides, so it does so also if it then returns the asset; only the return without a price does not settle fees. The market may be gone or not: the statements about what is booked ask for one that is not |
| `settling_met` | program, `settleFees` | none: the premises of the statements about `settleFees` hold in a concrete state, with a stand-in for Core. That the run from it is accepted is evaluated by `#guard`, not proved |
| `create_within`, `create_keeps` | program, `createRecord` | any run: it orders at most three calls to the System program, in this sequence: Transfer of the lamports that the address lacks, none if it lacks none, then Allocate with the size and Assign. The funding target is the `fund` argument. Accepted run under the premises below: Assign names the supplied program id, and every other account that meets the spacing and key conditions keeps its header except lamports and its first 4,104 data bytes. What the new account holds, how long it is and who owns it afterwards is not checked by the program and not stated |
| `accepted_leaves` | program, `settleFeesAlone`, `claimFees`, `collectRequest`, `cancelLpRequest`, `redeemResolved`, `recoverOrphan`, `requestDeposit`, `requestRedeem`, `executeLpRequest` for a request of either kind | accepted run under the premises below (`Accepted`): the pool keeps its header but for the lamports, the keys that it records and its three reserved words. An account that the run creates or ends was a request or unused, and is afterwards closed or has the mark of a request. Every other account of the instruction keeps its header except the lamports and its first 4,104 data bytes, unless it has the key of one of the listed accounts that an order may write. Each of these has a key that the pool records, that of the vault or that of a signer, or it is an account of the Token program whose authority is the treasury, a signer or the user of a request (`Leaving.known`, `Leaving.named`) |
| `fees_bound`, `claim_bound`, `collect_bound`, `cancel_bound`, `terminal_bound`, `orphan_bound`, `deposit_bound`, `redeem_bound`, `execute_bound` | program, the nine instructions | accepted run, whose accounts lie above the stack and are the same account or do not overlap (`Input`), and 4,096 bytes of stack; `execute_bound` also needs the program id above the stack: the accounts of the pool, of Core and of a paying user that an order may write have a key that the pool records (share mint, market, portfolio, fee escrow, deposit escrow, share escrow) or that of the vault, or they sign (`Bound`). That the recorded keys differ from the release escrow is a fact of the new pool (`PoolOf.others`), which every step keeps; that the vault and the signers do is a premise about steps below |
| `collect_pass`, `cancel_pass`, `deposit_asked`, `redeem_asked` | program, the single instructions | accepted run under the premises of `accepted_leaves`. `collectRequest` closes the request. `cancelLpRequest` closes it or leaves a receipt. `requestDeposit` and `requestRedeem` create the request: its address had no data and belonged to the System program, and afterwards it has the mark of a request. The record then holds (`Filed`) the kind, the flags, the nonce, the amount and the signed limits as the instruction's data say, and the keys of pool, user and the user's two token accounts as the accounts have them. Its bump, slot and time are not named |
| `cancel_accepts` | program, `cancelLpRequest` for a waiting redemption | **It is accepted**, and the owner field, the length and the first 104 bytes of data of the request's account are zero (`Closed`; of its lamports nothing is said). The premises say what the instruction needs: owner, pool, addresses and waiting time (`Cancellable`), amounts and usable token accounts (`Returnable`), no two accounts with one address except the owner's, and 4,096 bytes of stack. Before a market is over the time is 286 slots without a price behind the request and 1,500 with one. The Token program answers as the runtime model's does (`TokenAnswers`), and the accounts may be passed on (`Reach`) |
| `request_accepts` | program, `requestRedeem` | **It is accepted.** The premises: a pool whose market is Active, the holder's signature, usable token accounts and an unused address for the request (`Redeemable`); the shares that are asked for, room in the pool's count and in the escrow, and lamports for the new account (`Fundable`); ten different accounts, their rights in the transaction (`Rights`), and 4,096 bytes of stack. The System and the Token program answer as the runtime model's do (`CpiPolicyNested`). It says nothing of the later execution |
| `transfer_goes` | program, `transferSigned` | the pool's transfer out of an escrow is accepted: both token accounts usable, not native, the source without a delegate, the amount there and no overflow, under the same premises about the Token program |
| `deposit_passes`, `redemption_passes` | program, `executeLpRequest` | accepted run under the premises of `accepted_leaves`, from the start of the function, with a price or without one: the request was a request of this pool, and it is closed or a receipt. The accounts that an order may write are share mint, market, portfolio, fee escrow, vault, the two escrows and the owner's two token accounts |
| `receipt_orders` | program, `collectRequest` | any run: it orders at most two transfers, first the owed quote amount that the receipt records from account 3 to account 5, then the owed shares from account 4 to account 6, naming the pool as signer; an amount of zero is no order. At the entry an account that is paid is a token account of the mint that the order names, not frozen, whose authority is the user that the receipt records; for the second order too this is said of the entry, before the first transfer. Accepted run: this user signed, accounts 3 and 4 are the escrows that the pool records and the mints are the quote mint and the share mint, by their keys, and the request is closed |
| `cancel_orders` | program, `cancelLpRequest` | any run, whoever signs: it orders at most one transfer, of the whole amount of the request from account 6 to account 7, naming the pool as signer. If the transfer is ordered, account 7 was at the entry a token account of the mint that the order names, not frozen, whose authority is the user that the request records. Accepted run: account 6 is the escrow that the pool records for the asset, account 8 its mint, and either nothing stays owed, or no transfer was ordered and the request is a receipt over the whole amount for the same user |
| `resolved_orders` | program, `redeemResolved` | any run: it orders at most Core's claim, the calls of `settle_orders`, the burn of shares out of account 13 with account 0 as signer, and Core's withdrawal of the payment into account 14; a payment of zero is no withdrawal, and no refresh is ordered. The burned shares are those that the instruction data names at the entry. When the burn is ordered, account 14 is a token account of the quote mint, not frozen, whose authority is account 0 by key. Accepted run: account 0 signed, account 13 belonged to the Token program at the entry and records account 0 as its authority, and the payment is the one that the program computes from the values that this run read and from the data, whose number of shares is still that of the entry (`Tied`) |
| `resolved_ends` | program, `redeemResolved` | accepted run: the supply of the share mint ends as the one of the entry minus the shares that the instruction data names, modulo 2^64. It is lower as a number if the shares are not more than the supply at the entry, which is not part of it. The pool's capital in Core is what the fee settlement left less exactly the payment, which was at most that. The premises: `Input`, `Spaced`, `Lengths`, 8,192 bytes of stack, the plan of this run (`Tied`), and the key inequalities `kp`, `km`, `kf`, `ks` and `ka` of the theorem. `redeem_resolved_from_loader` derives all of them, `Tied` through `resolved_orders`, for every accepted instruction of this kind whose input is `Small` |
| `deposit_takes`, `redeem_takes` | program, `requestDeposit`, `requestRedeem` | **A request orders exactly the amount it names** (`Taken`). The accepted run has three parts and nothing else (`InParts`, `Passed`): the checks and the creation of the request (`depositFirst`, `redeemFirst`), one accepted `TransferChecked`, and the writing of the request. The transfer names account 5 as source, account 3 as destination and account 0 as signer, with six decimals and the amount at byte 1 of the instruction data. All accounts keep the keys of the entry up to the transfer. In the trace of the run's calls every earlier call points to the account of the System program, and the last one points to the account of the Token program and asks for this transfer. Accounts 5 and 3 keep their header except the lamports, and their first 4,104 data bytes, from the entry to the transfer and from its return to the exit. With `Exact` the balance of account 5 falls and that of account 3 rises by exactly the amount. The premises are listed below. `deposit_takes_from_loader` and `redeem_takes_from_loader` say it of every accepted instruction of their kind whose input is `Small` |
| `paid_or_owed` | program, the instructions that pay a holder or a user: `collectRequest`, `cancelLpRequest`, `executeLpRequest` for each kind of request, `redeemResolved` | **Who receives a payout**, in one form for the single results `receipt_orders`, `cancel_orders`, `request_orders`, `deposit_orders` and `resolved_orders`, under the premises of each. Entitled is one person, read at the entry: the user that the request records, or in a resolved market account 0, which the burn names as signer. Any run: it orders at most what `Paying.payments` lists, in this sequence: first the orders that are no payout, by name, then the payouts, each with mint, account and amount. A paid account is a token account of this mint, not frozen, with the entitled person as its authority. When this holds differs (`Seen`): at the entry for a collected receipt, a cancellation and a deposit; at the burn before the payout in a resolved market; and for a redemption at the entry, but said of accepted runs only. Accepted run: what the single result says holds for the same amounts, under no further premise. What stays owed is on a receipt for the same person, marked collectible. For a redemption this, and that the paid account was the person's at the entry, also need the premise `Payees` below; the orders and the single result do not. The common form adds no guarantee about balances: those of the single results, about the paid account of a redemption and the accounts of a deposit, stay as they are, each under its own conditions |
| `payees_met` | program, the three instructions | none: the premises of these three statements hold together in a state of bytes. That runs are accepted, one of them a cancellation by somebody else that leaves a receipt, is evaluated by `#guard` in other states, not proved |
| `deposit_orders` | program, `executeLpRequest` for a deposit | any run, from the start of the function: it orders at most these calls, in this sequence: if the request is priced, Core's Refresh, if any, and the calls of `settle_orders`; if shares are minted, Core's deposit of their cost out of the deposit escrow, account 17, and the mint of the shares; then one transfer of the rest of the request's amount from account 17 to account 15, naming the pool as signer. An amount of zero is no transfer. The shares are minted into account 16, or into account 18, the share escrow, if they stay owed. When the transfer or a mint into account 16 is ordered, that account was at the entry a token account of the quote mint or the share mint, by the keys of accounts 10 and 2, not frozen, whose authority is the user that the request records. What is not spent stays owed as a whole or not at all, and so do the shares. Accepted run (`Deposited`): the checks of `request_orders` hold at the entry, and the exit is as in the next row. If the request is priced, the program's steps up to the reading of the values lead from the entry to the state `Plan.values`, the values are read there, and shares and cost are what the program computes from them (`Bought`): the minted shares are those of `depositShares`, and if there are any, their cost is that of `depositCost`. If it is not priced, or it buys no share within its signed terms, nothing is minted and the whole amount goes back or stays owed; at a price this is so only if the caller is the user |
| `Delivered` | program, the same | accepted run: the supply is that of the entry and the minted shares, and the capital that before the cost was added and the cost, both as 64-bit words. The pending deposits fall by the request's amount, the owed quote and the owed shares of the pool rise by what stays owed, as natural numbers. If nothing stays owed, the request is closed. Otherwise it is a receipt that is marked collectible, for the user that the request recorded, over the owed quote and the owed shares, one of them or both. **Under the premise about the Token program below also** (`balances`): supply and accounts 15, 16 and 18 have more by exactly the minted shares, the transferred rest, and the shares that each of the two received, as natural numbers; account 17 has less by the amount without the owed quote, as a 64-bit word |
| `deposited_fair` | program, the same | accepted run: cost, transferred rest and owed quote are together the amount of the request. If shares are minted, they are at least what the request asks for, the cost is above zero and at most the amount, the values and the new total of shares fit 64 bits, and the shares are worth at most their cost: minted shares times equity, pending profit, buffer and the rise up to the look together is at most the cost times the total of shares. **What leaving at once would cost, the exit fee included, is at least one unit, at most the cost and at most the figure that the request signed** (`lossOf`). The figures are those of `Priced`: the supply, which is still that of the entry, capital and locked margin, the pending profit, the buffer, and the rise and the drop up to a look of the same slot (`Look`), all in the state `Plan.values`, behind the fee settlement |
| `deposited_by_user`, `unfilled_refused` | program, the same, and `executeDeposit` | accepted run that prices the request and mints nothing: the caller, account 0, is the user of the request. So **an execution by anybody else at a price takes the deposit within its signed terms**. If the values give no share or leaving at once would lose more than was signed, `executeDeposit` ends with error 1473 for anybody else |
| `deposited_near` | program, the same | accepted priced deposit by anybody but the user of the request: `rise * 10,000 <= (equity + profit + buffer) * 20` in the values that the run read |
| `joined_no_dilution` | program, the same | accepted run that mints: **the equity for each share does not fall.** The equity that the run read behind the fee settlement times the shares afterwards is at most that equity and the cost, times the shares before. The same holds for equity, pending profit, buffer and rise together. The supply grows by the minted shares without a wrap |
| `loss_exact`, `loss_bounds`, `leaving_exact` | program's formulas and model | `exitLoss` computes the model's `lossOf`, which lies between one unit and the cost. If the pool then has the equity and the cost for the old and the minted shares, at the same drop up to the look, and enough of it is free, the formulas of a redemption burn all minted shares and pay the cost less `exitLoss`. This is about the formulas at unchanged values, not about two instructions in sequence |
| `exact_model` | runtime model | none about the program: every runtime that answers the calls to the Token program as the built-in model of `lean-svm` does, whatever its other programs do, meets the premise `Exact` |
| `deposit_met` | program, the same | none: the premises of `deposit_orders` and the one about the Token program hold together in a state of bytes, with the runtime's model of the Token program and a stand-in for Core. That runs are accepted, with the outcome of `Delivered`, is evaluated by `#guard`, not proved: for shares that are minted or owed, a rest that is sent or owed, both owed, and an amount that goes back or stays owed, with a price and without one |

**A pool's history**

| Statement | About | What it says |
| --- | --- | --- |
| `graduate_spares` | program, `graduate` | accepted run under the premises below: the nine accounts that it creates had no data at the entry. Every account that lies beside the twenty-nine keeps its header except lamports and its first 4,104 data bytes, unless it has the key of the payer, of the share mint, vault, reserved market, curve or one of the curve's two escrows, or of one of the nine; if it is one of the twenty-nine, it counts as beside itself. At the entry the reserved market has the length and mark of a market and the curve those of a curve; at the end the first word of the new pool is the mark of a pool |
| `reserve_spares` | program, `reserveMarket` | the same for the ten accounts: the market had no data, and only the payer, the market and the DEX, by key, may change |
| `founding_kept`, `answering_same`, `asserting_same` | program, `graduate`, `reserveMarket`, `runIdentity` and `assertPortfolio` | accepted run under the premises about steps below, while a pool and its release escrow are there: both keep owner, length and data. An accepted `Identity` has no account and an accepted `AssertPortfolio` only reads, so every stored account stays |
| `passing_beside` | program, the nine instructions of `accepted_leaves` | accepted run on another pool under the premises about steps below: the first pool and its release escrow keep owner, length and data |
| `graduated_fresh`, `graduation_checks` | program, checks of the Verifier | what `AssertGraduationV1` has checked of a new pool: it is a pool of the Wrapper, its three reserved words are zero, it names its release escrow for none of its other accounts that an order may write, and that escrow belongs to the Token program and has the length of a token account and the pool as authority (`Fresh`, `Till`). `Till` says no more: not that the account is initialised, nor its mint, delegate or close authority |
| `graduated_on_chain` | program, the Verifier from the loader's state | **The beginning of a pool's history, of the accounts as the chain stores them.** If the Verifier's entry point accepts data that begins with 0, then the pool, account 2, is `Fresh`, with account 11 as its release escrow and the program that the release, account 0, names as the Wrapper. Premises: the input is `Small`, and the share mint that the data names is not account 11, which the Verifier does not check |
| `refresh_spares`, `refresh_calls`, `refreshing_kept` | program, `refreshIfStale` | accepted run with its five accounts beside each other: account 0 belongs to Core and has the length of a market, account 3 is the price adapter, and each of the five whose key is not that of account 0 keeps its header except lamports and its first 4,104 data bytes. Its run is the same if every call is refused except one to account 3 whose data are not empty and begin with 1. So a pool and its release escrow stay as they are |
| `history_quiet`, `fresh_stays` | program, all fourteen instructions of the Wrapper | **After any history the pool is still that pool.** Any number of steps, in any order, each an accepted instruction on this pool or on another, or what other programs do, under the premises about steps below: the pool's account keeps owner, length and mark, the keys that it records and its three reserved words, which stay zero for a new pool, and the balance of its release escrow does not fall. This is about the record, not about money: no statement adds up payments or shares over several instructions |
| `leaving_guarded`, `refreshing_guarded`, `founding_guarded` | program, the instructions of a history | an accepted run calls only the System program, the Token program, Core, the price adapter, the matcher and the Curve: it is accepted as well, with the same end, if every other call is refused |
| `history_met`, `leaving_met`, `founding_met`, `answering_met`, `elsewhere_met` | program | the premises hold together in states of bytes, but for the accepted run itself, which `answering_met` alone includes. Accepted runs of the instructions, and a history of a redemption whose payment stays owed, a payment by someone else and the collection, are evaluated by `#guard`, not proved |

**Their premises.** For an accepted instruction those about layout, lengths, stack and keys follow from the loader's state
(`Wrapper.accepted_ready`, [below](#from-the-loader-to-a-function)); the functions do not check them themselves.

- For `settleFees` and `callRefresh`: the pool block lies above the stack and below the accounts, the ten accounts of it that
  they use are the same account or do not overlap (`Block`), and 3,104 bytes of stack are free, 400 for `callRefresh`. The pool record that
  `settleFees` is given is the data of the block's pool.
- For what an accepted settlement books and keeps also (`Accepted`): the market is not gone, the accounts lie beside each
  other and the state records their lengths, as above. The keys of pool, market and portfolio are none of the keys of market, portfolio, fee escrow and
  vault, other than their own (`Distinct`). An account that is to stay lies beside those of the block, and if the block names
  it, its key is none of those four either. `callRefresh` asks the same with portfolio and market only,
  and the recorded lengths of these two and the DEX account. The
  functions do not check this themselves.
- For `createRecord`: payer and new account lie above the stack, the program id does too, and the stack pointer is at least 480.
  `create_keeps` also asks that the state records the lengths of payer and new account and that these two and the account
  that is to stay lie beside each other. For the owner, `create_within` asks the same with the program id as that account.
- For a redemption (`Entry` of `LpRequested.lean`): the 19 accounts lie above the stack, are the same account or do not overlap
  (`Input`), lie beside each other (`Spaced`), and the state records their lengths (`Lengths`). The program id lies above the stack,
  the stack pointer is at least 9,216, and the request is not a deposit. `Keys` and `Payees` list the keys that differ;
  `apart_keys`: all of them do if no two of the 19 accounts have one key, except payer and owner. The dispatch refuses any other
  repeated account. The statements about `executePriced` have the same premises, for the state in which it starts.
- For a deposit (`Entry` of `LpDepositValue.lean`): the same 19 accounts and stack, and a request to deposit.
- For `receipt_orders`, `cancel_orders` and `resolved_orders`: 10, 10 and 15 accounts with `Input`, and a stack pointer of at least
  4,096, for `resolved_orders` 8,192. For the first two the program id lies above the stack too. For the third also `Spaced`,
  `Lengths`, and different keys of pool, market, portfolio, fee escrow and vault. The instruction data lies beside each of the
  accounts, as the runtime lays it out.
- For the balances in `Delivered` and `Taken`, the premise `Exact` about the Token program: an accepted transfer had the
  ordered amount in its source and moves exactly this amount to its destination, and an accepted mint raises the supply and the
  balance of its destination by exactly the ordered amount. It covers every accepted call with such an order to the account with
  the Token program's key, whoever makes the call, under three conditions. The records of the call's account infos lie below the
  account memory, and each stands for an account of the order (`Listing`). The accounts of the order lie where the runtime puts
  accounts, and are the same or do not overlap (`Placement`). Source and destination, or mint and destination, share no key with
  another account of the order (`Alone`). The proofs use it for the Wrapper's own transfers and mints in the
  execution of a deposit and for the transfer of a request. `exact_model` derives it from the runtime's model of the Token program. That the deployed program
  behaves as this model does is not proved here.
- For `deposit_takes` and `redeem_takes`: `Input`, `Spaced` and `Lengths` for the 11 and the 10 accounts, the program id and the
  instruction data above the stack, and a stack pointer of at least 4,096. The keys differ as `kp`, `k5` and `k3` of the theorem say.
- For `paid_or_owed`: for each instruction the premises of its single result.
- For `accepted_leaves` (`Accepted`): `Input`, `Spaced`, `Lengths`, the program id above the stack and a stack pointer of at least
  8,192. The key of the pool differs from those of the accounts that an order may write, and the cases of `Accepted` name the other
  keys that differ.
- For `graduate_spares` and `reserve_spares`: the layout at the entry as for the statements about the graduation above, that is, the
  list with each account once (`Laid`, `Ten`) and a stack pointer of at least 120,000 for `graduate` and 21,000 for
  `reserveMarket`; the accounts lie beside each other (`Spaced`) and the state records their lengths (`Lengths`).
- For a history (`Step`), each with its source. The Wrapper's id is not the Token program's.
  - From the runtime: an instruction begins with the accounts as they are stored (`Loaded`), and afterwards they are stored as the
    run left them and every other account is as it was (`Stores`). Between the instructions an account of the Wrapper keeps owner
    and data (`Foreign`).
  - From the Token program: between the instructions the release escrow keeps its owner, length and authority, and its balance does
    not fall, because its authority is the pool, for which only the Wrapper can sign.
  - From how the pool and its release escrow were made (`Mute`): no account that signs an instruction is one of the two, and no
    request names the pool as its user. Both are program addresses of the Wrapper, which only the Wrapper can sign for, and it never
    calls itself; a request names the account that signed for it. Once for the whole history (`Distinct`): the owner of the
    treasury's accounts and the vault of Core are not the pool, and the vault and the DEX of Core are not the release escrow.
  - For a `Graduate` in the history (`Founding`): the share mint and the curve's two escrows are not the release escrow. `Graduate`
    compares the share mint with the curve record only, leaves the two escrows to the Curve and reads the authority of none of them.
    The reason is that the share mint is a mint, and that the authority of the curve's escrows is not a pool.
  - For an instruction on another pool (`Elsewhere`): the premises that it has as a step of that pool's own history, `Mute` for the
    pool of the history, and that the other pool's record names neither the pool of the history nor its release escrow. This last
    one is read off the programs, not proved: `LpHistorySteps.lean` gives the reasons with the premise. For the other pool's market it
    rests on two derived addresses not being the same.

**What they leave open**

- That a payment or shares arrive. The statements about payouts are about the orders of the Wrapper and the authority that the paid
  account records. That an accepted transfer moves the ordered amount is the part of the Token program, and for a payment out of
  the pool of Core too. For an executed deposit and for a request it is stated under the premise `Exact`; for an executed redemption
  the program itself compares the balance. A token account can have a delegate or an authority to close it; no statement excludes
  them. Nor do they say that a payment stays owed only when the owner's account cannot take it.
- Sums over a history: that the escrows cover what all requests together are owed is proved for the model, not for the program over
  several instructions.
- That Core accepts every payment that the pool offers it. The harness runs cover it.
- What Core's Refresh changes in the accounts, and that Core's calls in a fee settlement, in the deposit of a cost and in a payment
  leave the pool's margin, position and pending profit alone. It is listed under [What is assumed](#what-is-assumed).
- Where the money of a fee settlement comes from. The Wrapper compares the balance of the fee escrow, the capital and the two pots.
- In `resolved_orders`: the amounts of the fee settlement, and which leg the claim names.
- That an accepted run of the entry point is one of the steps of a history (`Step`), as one theorem. Proved is the part up to the
  function (`Wrapper.accepted_ready`); the other premises of a step stay premises.
- That the figures of a whole history agree with a run of the model. `redemption_model` connects a single step.

The limits of the pool's shares are in [TRUST.md](../../../docs/TRUST.md#its-limits).

### Suites for the wait, the freeze and the deposit

| Suite in `harness/tests/` | What it runs |
| --- | --- |
| `lp/reserve.rs` | The compiled program against the reference model: a pool of 1,000 with positions worth nothing, 33, 66 and 132 at both ends of the trading fee; deposit, open to the limit and redeem; a wind-down with pending requests |
| `lp/signed_loss.rs` | Deposits at their figure and one atom below it, after money was added to the buffer, with a drained buffer and as last holder; the deposit model's vectors against the compiled program |
| `lp/in_full.rs` | A request in full or nothing while not all is free: executions between an opening and a close, its holder's execution, a missed limit and the end of the pricing window |
| `lp/early_deposit.rs` | A deposit executed while fees wait and one executed after `SettleFees` leave the same shares, returned amount, capital and fee counters, also where the fee carry adds an atom to the pool's part |
| `frozen.rs` | Core's vault, the treasury's account or a holder's account frozen by the collateral's issuer, one at a time, for the instructions of the Curve, the Wrapper and Core that move collateral |

What `frozen.rs` finds:

- A frozen **vault** refuses, with the Token program's error 17, the graduation, every payment into or out of Core, and every instruction that has to settle
  fees or take the buffer. The Curve's trades, sweep and recovery, requests, cancellations, the return of a request while
  no fee waits, the collection of what is already in an escrow, and trades in Core go on. A full curve that cannot
  graduate can be reopened after ten minutes and sold.
- A frozen **treasury account** refuses `ClaimFees` (1455) and `SweepV1` (1164) into that account, and nothing else. Both take any other
  usable account of the treasury's owner, which anyone can create. Until one is named, the rent of a graduated curve's two
  escrows also waits, which goes to whoever paid it.
- A frozen **holder account** takes and gives nothing: a purchase, deposit or payment into Core out of it (Token 17), a
  sale into it (1175), a cancellation, collection, resolved redemption (1428) or withdrawal (Token 17) into it is
  refused. Where the holder names the destination, another account of theirs serves (the Curve's `SellV1` takes any
  usable account of the collateral). An execution that cannot deliver to it goes through, and the amount stays owed in
  the deposit escrow.

### Everybody leaves one market, in different orders

`harness/tests/orders.rs` starts from one state: a pool with an open position; holders, one who keeps the
shares, one who has left in full and one with a pending redemption; traders long and short, one of whom owes more than the margin of the position and
one of whom has an unpaid gain, as the pool has; and one portfolio with positions in two markets. Each run sends its steps
one after another, signed and paid by whoever the step is for, and states its refusals and the state it ends in. A refusal
names what it waits for and what the accounts show of it. Every token is accounted for to the smallest unit, each
participant's amount is compared with the one the run worked out from the values before each step, and the vault is
compared with the sum of what Core's market and portfolio records count. The runs show these states and these orders, and
nothing about any other. The amounts due use the pool values read from the accounts before each step.

| What is run | Test |
|---|---|
| The starting state | `the_state_every_run_starts_from_is_accounted_for` |
| Prices arrive: traders first, holders first, in turns | `traders_leave_first`, `holders_leave_first`, `traders_and_holders_leave_in_turns` |
| What the order changes, and who gets the buffer that is left | `the_order_changes_what_each_holder_gets`, `the_buffer_without_holders_is_the_treasurys` |
| Who cannot be paid, and what each waits for | `holders_leave_first`, `a_trader_who_stays_holds_the_reserve_back` |
| The prices have stopped, and only participants send | `everybody_leaves_after_the_prices_stopped` |
| A holder never acts; a trader keeps a position open | `a_holder_who_never_acts_keeps_the_claim`, `a_trader_who_stays_holds_the_reserve_back` |
| The vault or a payout account is frozen, then thawed | `with_the_vault_frozen_nothing_leaves_it`, `what_a_frozen_account_cannot_take_waits_for_its_owner` |
| A changed report fails the check | `one_unit_in_a_balance_fails_the_check`, `one_unit_moved_from_one_holder_to_another_fails_the_check`, `swapped_beneficiaries_fail_the_check`, `a_changed_payout_of_a_step_fails_the_check`, `a_changed_buffer_share_of_a_step_fails_the_check`, `every_changed_field_of_a_result_file_fails_the_check`, `a_changed_reason_fails_the_check`, `a_left_out_portfolio_fails_the_check`, `a_lot_counted_twice_fails_the_check`, `a_left_out_refusal_fails_the_check` |
| A run that fails still writes its file | `a_failing_run_still_writes_its_result` |

The order changes what a participant gets: a holder who redeems while a gain of the pool is unpaid gives up their part of it.
A step records what its shares were not paid of that gain and of the buffer. Both stay in the pool and the market, so the
amounts of several steps do not add up. Each file states the buffer left at the end and whom it goes to.
With `HARNESS_RESULTS` set to a folder, each run writes a file there with the commit, the program fingerprints, the order and
the amounts, and for a run that stops at an assertion what there was up to then. CI keeps these files, also of a failed run.

### The curve's money against its model

`harness/tests/money.rs` runs every case of `client/curve-money-vectors.mjs` on the programs. After each step the record, the
two escrows, the share supply and what the step paid are compared with the reference model, and a refusal has to have the
code of the model's reason and change nothing.

| Test | What it runs |
| --- | --- |
| `the_curve_moves_money_as_its_model_does` | limits met and missed by one, one-unit trades, a stranger's sweep after gifts, sales of everything, an outside burn, a reset, an overtaken curve emptied by a sale and by a reset |
| `a_curve_hands_over_what_its_model_does` | targets of 2, 10,000 and 1,000,000 USDC with curve fees of 80, 81, 100, 1,000 and 9,999 basis points from the first purchase over a reopening to the market and the last sweep; the capital at its limit, and a supply below the target |
| `the_client_and_the_harness_write_the_same_purchase` | the 35 bytes, written by both |

### Every trading fee, and more capital than the reserve

The suites take the trading fee of their offer and of their markets from one parameter: `HARNESS_TRADING_FEE_BPS` at the time
they are compiled, 10 to 1,000, and 10 without it. `harness/tests/graduation/fees.rs` starts markets at 10, 11, 500, 999 and
1,000 basis points in every run, trades in them, and shows that a market with another fee than its curve does not start.
CI compiles and runs all suites with 10 and with 1,000. The runs of `orders.rs` have their expected amounts from
`harness/tests/orders/books.rs`: books that start from what was paid in and from the fee, follow the rules of the Curve, Core, the
matcher and the Wrapper, and read no account. After every step the accounts have to be what the books say, to the unit: portfolios,
positions, both markets, shares, fees and what everybody was paid. The amounts at 10 basis points are written down in the
runs as well.

The Wrapper takes the capital of a market from the paid capital of the curve's record, for the deposit, the matcher's
quantities and the checks, and the Verifier compares it. The Curve pays the reserve with pot and pool part. The purchases of
the harness leave little in these two, so for larger capitals the tests write other amounts into the record of a full curve
and give its fee escrow the money.

| Test | What it runs |
| --- | --- |
| `a_market_starts_and_trades_at_the_fee_of_its_curve`, `a_market_with_another_fee_does_not_start` | five fees from 10 to 1,000 basis points; every other fee in the market, or in the Verifier's data, is refused (1386) |
| `a_market_starts_with_the_capital_that_was_paid`, `a_market_does_not_start_with_another_capital` | up to three times the reserve on top, at both ends of the fee; a curve whose record names one atom more or less than it pays (1401), one atom less deposited (1410) and quantities from the reserve (1581) are refused |
| `a_pool_with_more_capital_lives_and_everybody_gets_out` | deposit, trade, redemption, wind-down and the last share out, at both ends of the fee; nothing is left in the pool |
| `no_round_of_trades_takes_the_fee_out_of_the_pool` | three fixed rounds of two traders at one price, with the fees settled after every step. The pool pays the fee too when it takes over what somebody closes, and gets four fifths of it back: at 1,000 basis points such a step costs it about 1.8 percent of the value taken over, less than it got when the position was opened. After each of the three rounds it has more than before, and the traders less |
| `the_time_of_the_settlement_changes_no_fee_and_can_change_the_distance` | eight trades with SettleFees after each, once on the way or only at the end: the fees and their split are the same. The matcher's distance from the mark follows the money that the pool has at the trade, so it can differ: at 1,000 basis points the third trade costs 33,716 atoms if every fee is settled at once and 33,718 if they wait; at 10 basis points all eight cost the same |
| `waiting_fees_are_not_yet_money_for_the_price_line` | until the fees are settled the price line follows only the money that the pool has: the same buy is priced no better, at 1,000 basis points worse |
| `shares_are_paid_with_the_fees_that_wait`, `fees_that_nobody_settles_are_paid_at_the_end` | a redemption and the last shares of an ended market pay the same whether the fees were settled before or not |
| `a_liquidation_leaves_the_fees_that_wait` | the trader, the buffer and both sides end as with settled fees, at every price on the way |
| `no_order_of_trades_pays_the_traders_at_one_price` | a search: 100 seeds at each end of the fee, up to 60 random steps each. Two or three traders trade with the pool and each other and take over from each other; in two thirds of the runs they also deposit and redeem shares, and in half of the runs the price moves within a factor of four. In some steps the holders from the curve give the traders nearly all their shares, one trader opens against the pool, and each asks for all shares with `--flags 2`, some in two requests in a row; a run of this size fails if none is paid in part. Checked at one price: no step gives the traders a whole atom, their shares included; a trade costs the pool at most a fifth of the fees that it brings; from each time without positions to the next, the pool has not lost, and a share has lost at most the fraction of an atom that a deposit's rounding explains, and nothing without a deposit. The pool's money is compared with what everybody else did not get. At the end every holder's wallet gets the amount calculated for their shares. One run, at 10 basis points, ends by a wind-down instead of its traders' closing. `HARNESS_SEARCH=<first seed>,<seeds>,<steps>,<threads>` searches further |
| `a_rise_between_opening_and_closing_pays_no_trader` | outside the prices of the search: two traders open against each other through the pool at 1,000 basis points and close after the price has risen 8, 10 and 20 times. Each trade costs its trader; of what they pay, the treasury gets a fifth of all fees and the pool the rest |
| `an_earlier_gain_hides_no_loss`, `a_unit_for_a_trader_stops_the_search`, `the_search_sees_a_deposit_that_costs_the_others`, `a_planted_fault_stops_the_search` | the search stops at a loss after an earlier gain, at one atom for a trader, at the two faulty Wrappers whose deposits cost the other holders, at a request that loses the fraction of an atom the pool carries, and at a last payment one atom short |
| `the_fee_is_paid_on_top_of_the_margin` | the least money for a position is margin, distance and fee; the position then closes without a fee, and is taken over at the same price at both ends of the fee |

### Two offers of one coin

`harness/tests/offers.rs` runs two offers of a coin through the programs. Every step on a curve is compared byte for byte with
a model, and what belongs to the other offer has to stay as it was.

| Test | What it runs |
| --- | --- |
| `two_offers_of_a_coin_go_all_the_way_side_by_side` | opening, purchases, a sale, the filling, the start of both markets, a trade opened and closed, a redemption; shares and pool of one offer are refused in the place of the other's |
| `a_newer_release_overtakes_one_offer_and_the_other_stays` | after a new release one offer gets its next curve; the other keeps its slot, takes a purchase under the release it is bound to; the overtaken curve does so too while it has holders, pays them, and takes no purchase once it is empty |
| `epochs_count_for_each_offer` | no offer begins above epoch 0 or skips one, whatever other offers of the coin did; a third offer differs by one basis point |

An opening under an address, a slot or a digest that is not that of its terms is refused, and so is each term one step outside
its range: `harness/tests/signed/opening.rs`.

### Signed limits

`harness/tests/signed.rs` runs the limits in the table below, each met exactly and missed by one step. The expected
amounts come from the formulas of this document and from the client's quote rule, not from the programs. A refusal
changes nothing but the network fee. The most unpaid gain that a redemption gives up is signed too; the suite
`lp/exits.rs` runs it.

| Limit | Missed by one step |
| --- | --- |
| Curve: the terms of an opening | another target, curve fee, trading fee, coin or epoch than those of the given address: refused (1191) before an account is created. Each end of each range opens, one step beyond it is refused (1165) |
| Curve: the price account of an opening | no account, another program's, one byte less or more, not started, another layout, sampling or version, another coin, or another address than the offer names: refused (1183). The same opening is taken once the account is finished |
| Curve: least shares of a purchase | one share atom more: refused (1174) |
| Curve: most USDC of a purchase, with fee and entry, for the smallest one, one in the middle and the one that fills the curve | one atom less: refused (1169) |
| Curve: least payment of a sale, with the part of the pot | one atom more: refused (1178) |
| Pool: a look too far from the mark for the request | anybody else's execution is refused (1473) and the request waits for a nearer look; its holder's execution is priced at that look within the signed limits, and after the pricing window anyone returns it |
| Pool: least shares of a deposit, least payment of a redemption | anybody else's execution is refused (1473) and the request waits; its holder's execution, and anyone's after the pricing window or the running market, returns the whole deposit or all shares, and where the recorded account cannot receive them they stay in escrow to be collected |
| Pool: least payment of a redemption out of an ended market | one atom more: refused (1430) |
| Price limit of a trade through Core and the pool's matcher: opening and closing a part, long and short | one price tick tighter: refused by Core (`InvalidArgument`) |

In the trades the two portfolios and the market are compared with a fill worked out in the test, and the trader has a
position in a second market that the packet names; it stays as it was, also after a refusal. Of the market, the words
that funding keeps are not compared.

### One option tag of a token account at a time

`harness/tests/tags.rs` sets the delegate, the close authority or the native tag alone, to 1 and to a value that only a
read of all four bytes sees. A tag is set when its four bytes are not all zero, as upstream's decoder judges it. The tags
are written into the accounts: the Token program sets the native one only for its native mint, which is neither the
collateral nor a share.

| Account | Delegate, close authority | Native |
| --- | --- | --- |
| Curve: share account that a buy mints into | refused (1175) | not read by the Curve; the Token program refuses the mint |
| Curve: account that a sale pays into | refused (1175) | accepted |
| Curve: share account that a sale burns from | accepted: the holder signs | refused by the Token program |
| Wrapper: share account of a deposit or redemption request | refused (1424) | not read; the request is accepted |
| Verifier: the pool's four escrows at a graduation | refused, each with the escrow's own error | refused |
| Verifier: Core's vault at a graduation and at a release | refused (1527, 1528) | not read |

The Curve's handover also reads the two tags of the receivers. The Wrapper creates those accounts and the call needs its
signature, so no run sets them.

### A wallet that is a program

`harness/tests/wallet.rs` runs released paths with an owner that is an address of a test program, which signs by its own
seeds through CPI (`wallet/program.rs`, built into the simulator), while another key pays the network fee. The account,
funded request and redemption rows also run with a plain key in the same place, and the two end with the same records;
the two unfunded rows run with the program's address only. Before the trade and the withdrawal, the same instruction with
the fee payer's signature in the owner's place is refused. Before each funded request, a request by the fee payer at its
own prefunded request address over the owner's token accounts is refused. The redemption's payment is computed from
the fixture and the pool's formulas.

| Path | Result | Depth |
| --- | --- | --- |
| Trading account with the new account's signature passed on, collateral in, a fill against the pool, withdrawal | accepted | 3 |
| Pool deposit request whose address the payer funded first, and its execution | accepted; the request's rent goes to the owner | 3 |
| Unfunded request, owner address without data | accepted; the owner's address pays the rent | 3 |
| Unfunded request, owner address with data | refused by the System program (`InvalidArgument`) | 3 |
| Redemption after the market ended | accepted | 4 |

These paths do not show the compute or the depth of a compiled wallet. The comparison below runs a compiled one.

#### Closes compared with a plain key

`harness/tests/matcher/wallet.rs` builds one market state, copies it, and sends the same trade from the copy as a plain
key and from a program wallet that is compiled for Solana; the copies differ only in the owner that the trading account
records. The wallet is test code (`sources/testing/PerpUpG0004/Testing/Wallet.lean`), compiled by `build.sh` and never
deployed: on its authority's signature it passes one instruction on through `sol_invoke_signed_c`, signed by the address
derived from that authority. The plain key is the authority. Quote, positions
and the holder's money are compared with values computed in the test. A refusal names its instruction, program and error;
the matcher is called in that instruction, and it succeeds before every refusal of Core. No row is refused by Core before
the quote. **Both get the same in every row**, and the market, the pool, the matcher's account and the trading account end
with the same bytes, the recorded owner aside.

| Close that adds to the pool | Plain key and program wallet |
| --- | --- |
| Pool flat, or with room for the whole close, below, across and above the capacity | filled |
| Room for a part only | filled for that part, as an opening is |
| Limit one tick inside the price | refused (`InvalidArgument`) |
| Pool full, or above its limit | refused (114) |
| Mark of 5, both directions; buy at the highest mark | refused (130), with room too |

Closes without the "only reduce" flag, openings and increases, also above the capacity, get the same from both, and "only reduce" that is not true fills nothing for either.
`harness/tests/matcher/settlement.rs` compares both in further states: a side that a liquidation cut or reset, a position
worth no contract, a market that a debt ended, an old price, a wind-down, and a close of one position among 1 to 8.

#### What the program wallet costs

The 108 compared trades that are filled, in this file and in `settlement.rs`, with the same numbers in both runtime
profiles. Compute is that of the whole transaction, with the refreshes before the trade. The wallet's own share is what
it consumed less what Core consumed under it, the call included. Bytes are the serialized transaction, of at most 1232.

| Filled trade | Rows | Compute, plain key | Compute, wallet | Wallet's own | Call depth, key / wallet | Bytes, plain key / wallet |
| --- | --- | --- | --- | --- | --- | --- |
| Closes and openings, one market | 72 | 12,137 to 14,801 | 14,174 to 16,837 | 2,036 | 2 / 3 | 523 to 570 / 591 to 638 |
| Close, holder in 1 market | 1 | 14,739 | 16,775 | 2,036 | 2 / 3 | 570 / 638 |
| Close, holder in 2 markets | 2 | 17,603 to 17,644 | 19,665 to 19,706 | 2,061 | 2 / 3 | 622 / 690 |
| Close, holder in 3 markets | 3 | 20,529 to 20,610 | 22,615 to 22,696 | 2,086 | 2 / 3 | 674 / 742 |
| Close, holder in 4 markets | 4 | 23,514 to 23,635 | 25,624 to 25,745 | 2,110 | 2 / 3 | 726 / 794 |
| Close, holder in 5 markets | 5 | 26,559 to 26,720 | 28,695 to 28,856 | 2,135 | 2 / 3 | 778 / 846 |
| Close, holder in 6 markets | 6 | 29,665 to 29,866 | 31,825 to 32,026 | 2,160 | 2 / 3 | 830 / 898 |
| Close, holder in 7 markets | 7 | 32,830 to 33,071 | 35,014 to 35,255 | 2,184 | 2 / 3 | 882 / 951 |
| Close, holder in 8 markets | 8 | 36,055 to 36,336 | 38,266 to 38,547 | 2,210 | 2 / 3 | 935 / 1,003 |

No lookup table is needed. The test holds each row to one more level of calls, at most 70 more bytes, at most 2,500 more
compute, and 1232 bytes. The numbers are this small wallet's: one with members, limits or a queue of its own uses more
compute, accounts and bytes. The refused trades have the same result from both; their cost is not recorded.

## Getting out with a key and a public node

`client/exit-cli.mjs` lists a coin's markets, buys curve shares and moves what a wallet holds, using a public or private Solana node.
It reads no service of ours. Listing accounts uses `getProgramAccounts`, which some public nodes restrict. When a listing
fails or gives the client inconsistent answers, the client reports the problem and how to retry. A node can also leave
accounts out without saying so: `status` prints its rows as JSON, `[]` included, and says
on stderr which node listed them. You need a current Node.js (no packages to install), a copy of this repository, and your wallet as a
Solana CLI key file (a JSON array of 64 numbers) with a little SOL for fees and rent. Run everything from
`protocol/generations/g0004/client`.

    node exit-cli.mjs markets --rpc URL --config site.json
    node exit-cli.mjs status --rpc URL --config site.json --wallet YOUR_ADDRESS
    node exit-cli.mjs COMMAND --rpc URL --config site.json --keypair key.json          # shows, signs nothing
    node exit-cli.mjs COMMAND --rpc URL --config site.json --keypair key.json --send   # signs and sends

A dry run also takes `--wallet YOUR_ADDRESS` in place of the key file.

`URL` is a node of the cluster, for Devnet `https://api.devnet.solana.com`. In each rolling ten-second window the client
allows up to 10 `getProgramAccounts` calls, 50 `getMultipleAccounts` calls and 250 total calls. Each
`getMultipleAccounts` call asks for at most 50 accounts. After `HTTP 429`, wait a minute and repeat.

### The configuration

One file per coin. This one is the released generation (the third, on Devnet) with the JUP coin:

```json
{
  "register": "9PQ11TUAEJoPyfbqzMWq4PCWcRHncaQm3BQGLMy8SsC9",
  "curve": "3vr7e4dosDtbgv5cVcjXxpRahiVz9NCeqmnYNZaJJuP5",
  "wrapper": "24uNuMySbzzCcGYgvggMA9GB7MUnYKVdVF6CH4yJbhhb",
  "core": "5K8nJxdXfWCfa7rz5QnwkaZKJv6qzLfDgGp9127M5W18",
  "adapterProgram": "3cu8J1AfYqSwYuLhtZtZaQjZtDVSGhzmKBdWGBAjvbnb",
  "matcherProgram": "BF8KE3S1ZgnLy6L2XuQPZR2WKiYb8KFoXeCNREAfChFs",
  "dex": "HuSs1vKJ9qZG8akSEzydRQTkujNw886ct7c4xH3Qb2Rj",
  "vault": "Gxc77La8pq36TYvaopZvB5UgXoF7UFvruNiUMTTwp6pm",
  "quoteMint": "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU",
  "tokenProgram": "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
  "mint": "JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN",
  "epoch": 0
}
```

| Value | Where it is published | How to check it on the chain |
|---|---|---|
| `register`, `curve`, `wrapper`, `core`, `adapterProgram`, `matcherProgram` | `protocol/devnet/releases/2026-12-24-g0003-devnet.json`, `programs` (there `adapter`, `matcher`) | `solana program show ADDRESS --url URL` shows `Authority: none`: the program cannot be changed. For a started market the client also compares `wrapper`, `core`, `adapterProgram` and `matcherProgram` with the release record that `register` owns. |
| `dex`, `vault` | `protocol/devnet/releases/2026-12-24-g0003-bringup.json`, `accounts.dex` and `accounts.dexVault` | `solana account ADDRESS --url URL`: the DEX is owned by `core`, the vault by the token program. The client compares both with the release record. |
| `quoteMint` | the release file, `quoteMint` (Devnet USDC) | `spl-token display ADDRESS --url URL` shows 6 decimals. |
| `tokenProgram` | the SPL Token program | the same on every cluster |
| `mint` | your coin | Curve and Wrapper records list this coin at byte 16. |
| `epoch`, `terms` | the selected offer and epoch, see below | The client derives the curve and checks its recorded terms. A g0003 configuration uses `epoch` alone. |

The release file also names the cluster (`genesisHash`). Which programs to trust is your choice: the client only checks
that the file fits together with what the chain records.

The client knows the account layout of the released Core. For any other Core the configuration names it in one more field,
`"layout": "g0003"` or `"layout": "g0004"`, the generation whose accounts the deployment has; without it the client names
the field and stops. A command that names the DEX reads it first: `core` owns it, it has that layout, and its quote mint
and vault are those of the file. `buy`, `sell` and `reopen` act on the curve without reading the DEX.

A coin of this line can have several markets. Set `"layout": "g0004"` and give the coin's `mint` for a coin-wide
configuration. `markets` lists the coin's funding curves and graduated pools. Each row gives the curve address,
epoch, target, both fees, leverage and price account, and the pool and Core market addresses once the market has started. The total is the
sum of active Core market ceilings for the configured deployment, each valued at that market's recorded mark and divided
by 1,000,000 to give USDC base units. A curve bound to different release programs or a different DEX has one row with
`marketState: "other release"` and the release and Wrapper addresses. A curve overtaken by a later epoch is marked
`overtaken`. A graduated row gives the depth with which its market was opened, and for its Core market the ceiling of
each side in contracts (`ceilingContracts`) and in USDC base units at the mark (`ceilingUsdcBaseUnits`), and what each side
has open (`openLongContracts`, `openShortContracts`).

In a coin-wide configuration `status` identifies the curve for each holding and shows one `other release` row for each
market that needs a different configuration. A row that names the Core market of its pool carries the same four figures
of that market; `markets` gives them also where the wallet holds nothing. Status for a selected market in another release still shows the wallet's free
money and positions in the configured DEX. For a market command, pass `--market` with its curve, pool or Core market
address. Market selection starts at that account and follows its links using direct reads. If the Core account has
closed, use the curve or pool address. Commands that look up wallet holdings or unnamed requests still list those accounts.

A dry run for a coin with one listed market includes the exact `--market` flag to add. If there are several, it prints
the choices and stops. A market command with `--send` requires `--market` or a configuration with both `epoch` and
`terms`. An explicit `--market` takes precedence. Give the target in base units:

```json
  "epoch": 0,
  "terms": {"target": "500000000", "curveFee": 95, "tradingFee": 25, "leverage": 3,
            "priceAccount": "<the address of the price account>", "kind": 0}
```

`marketsOf(site, node)` in `client/markets.mjs` returns the same report as the CLI. `curvesOf` of `client/curve-accounts.mjs`
lists all curves of a coin with their terms. It asks a node for the records of the Curve with 688 bytes and the coin at byte
16, and refuses a record that does not stand at the address of its terms. The Wrapper listing uses 640-byte records with the
coin at byte 16. A configuration of the released generation has no `terms`: there the coin and epoch select the curve.


For the released generation, to find `mint` and `epoch` from the share token in your wallet, put the token's mint address for `SHARE_MINT`:

    node -e "import('../../../../client/lib/solana.mjs').then(async s => { for (const {account: {data}} of await new s.Connection('https://api.devnet.solana.com').getProgramAccounts('3vr7e4dosDtbgv5cVcjXxpRahiVz9NCeqmnYNZaJJuP5', [{dataSize: 576}, {memcmp: {offset: 48, bytes: 'SHARE_MINT'}}])) console.log('mint', s.encodeBase58(data.subarray(16, 48)), 'epoch', data.readUInt16LE(12)); })"

### Amounts and consent

All amounts are whole numbers of the smallest unit. USDC, shares and contracts have 6 decimals: `--min 2500000` is 2.5
USDC, `--shares 1000000` is one share. `--limit` is a price in the units of `markPrice`, which `status` shows with each
position: the worst price you accept.

- `buy` signs `--net` (the net amount requested), `--max-spend` (the most USDC paid including the fee and entry) and
  `--min-shares` (the least shares received). The preview of an opening, buy or sale shows the coin, curve, epoch,
  target, curve fee and trading fee. The purchase preview reports when the curve is overtaken. An overtaken open curve
  still takes purchases while it has holders.
- `sell` and `redeem` need the least payment (`--min`). Without it the client prints what the present state would give
  and stops.
- `request-redeem` and `request-deposit` sign one setting, the slippage: `--slippage`, in percent, 3 by default and at most 100.
- `request-deposit` takes `--amount` and signs the most that leaving at once may cost: the amount times the slippage,
  or `--max-loss`. It also signs the least number of shares: those of now less the slippage, or `--min`. No request is
  built without a least amount. See [the pool's shares](#the-pools-shares).
- `execute --send` first sends the price steps alone where the market is not at the newest price, and then the look with the
  execution: at most eight transactions in all. Without `--send` it shows the first of them. Every other command sends one
  transaction, `close-all` at most one for each market.
- With `V` the payment for the shares asked plus the unpaid gain they give up, at the values now, `request-redeem` signs
  a least payment of `V` less the slippage, rounded up, and a largest unpaid gain given up of the slippage's part of
  `V`, rounded down. Without `--slippage` the least payment is also at least 99% of the payment shown: that payment is
  already the one at the worse of the mark and the look. Where the pool already takes more gain than that, the client says which slippage it needs.
  `--min` and `--max-forfeit` set exact values.
- A g0004 redemption request uses `--flags 2` by default: it takes what is free and sends the remaining shares back.
  `--flags 0` burns the requested shares only if it can pay in full. `--flags 1` accepts a payment of zero, and
  `--flags 3` combines `1` and `2`. The limits are meant for the whole request and the program applies the same rates to
  the part it burns. Nothing is locked. In g0003, `--flags 4` is the all-or-nothing default, `0` allows locking,
  `1` allows locking and accepts zero, and `5` accepts zero without locking. Lots belong to g0003, and a request to a
  pool of g0003 names `--min` and `--max-forfeit`.
  A sale or a direct redemption of an ended market that pays zero needs `--flags 1`.
- A close is filled against the pool at the pool's price, spread included; `--limit` is the only bound on it. A close
  beyond what the pool holds on the other side is two fills in one transaction: what the pool holds, then the rest. Where
  only the first can be had now, the client names its amount for `--amount`, never more than was asked. Where the named
  limit alone refuses the order, the client says so, offers no price step and leaves the limit as it is.
- A portfolio holds up to eight positions, and a close names all of them. It keeps its two assertions as long as the
  packet of 1,232 bytes holds them. Where it does not, a close that only reduces its pool goes without them, and the
  summary lists what binds it then: at most the signed quantity, no price worse than `--limit`, never past flat, and no
  trading fee, which Core charges to nobody for closing. The pool can then take less than the whole quantity, where it
  holds less when the trade lands.
- The last way is an address lookup table of the market (`lookup-table` with that market's configuration; anybody makes
  one, and `"lookupTable"` in the configuration names it). It only shortens the message: the client takes an entry only
  where it is exactly an address that it built itself. `marketTable` in
  [`exits.mjs`](client/exits.mjs) says whether the configuration's table carries all of a market's accounts and builds the
  instructions that make one where it does not. Its maker pays the rent of 56 bytes and 32 for each address, about
  0.005 SOL at the usual rate, and can take it back by deactivating the table and closing it once its cooldown of some
  minutes has passed; whoever named it has no table from then on. With it every close of every accepted route fits, assertions and
  all, at eight positions ([`price-packets.test.mjs`](client/price-packets.test.mjs)). Without it, with a new look of the
  pool price and a priority fee, the assertions fit up to 6 positions behind one AMM v4 pool and up to 3 behind two CPMM
  pools, 7 and 4 without the crank.
- Where only the price stands in the way of a close, `close` is the price steps alone: it says `closesNothing`, brings the
  price forward, and is sent again with `close` afterwards.
- `close-all --config a.json --also b.json --limits PRICE,PRICE --portfolio ADDRESS` closes the positions in several
  markets: one transaction for those that only reduce their pool, as far as they use the same programs, fit into it and
  pass a simulation together, and one for each other close, sent in the order shown.
  The preview numbers them and says which are simulated: the first one, the others follow it. Where one does not land,
  the same command is sent again: what has landed is done, by the journal, and is not closed again where a position was
  opened anew, without `--again SIGNATURE`.
- A transaction that would not fit the cluster's 1232 bytes is not sent to any node: the client takes fewer price steps,
  or says that it does not fit.
- Your own token accounts that a command names and that do not exist yet are created with it: both requests create those
  that their execution pays into. Where they do not fit beside a command and a priority fee, as beside a withdrawal
  with the price steps of several markets, the transaction creates them alone and says so in `accountsFirst`; send the command again
  after it. Executing for somebody else creates no account: what cannot be paid out stays owed, and its holder collects it.

Before signing, the client prints one `summary` entry for each instruction. The summary identifies the coin and the
curve or pool for a market command, or the portfolio and DEX for a portfolio-wide command. Amounts, limits, accounts
and request numbers come from the instructions and, for `execute`, `cancel` and `collect`, from the request's record.
For a g0004 redemption request or priced execution, the summary gives the coin, pool and market, shares requested, maximum
shares burned, execution mode, limits for all requested shares, and the exit fee rate. `atCurrentMark` estimates the shares
burned and kept, payment, fee, unpaid gain and buffer given up. It shows the limits for the estimated burn, so a request
for 1,000 shares with a minimum of 998 can pay 499 when 500 shares are burned. The buffer given up has no signed limit.
Where burning the last shares would leave unpaid gain or buffer, the estimate has the plain fields `sharesToKeep` and
`sharesToKeepCapped`. The preview gives the reason for an estimated return or an unavailable quote.
The signed limits and `atCurrentMark` come from one reading of the pool, one simulation (`client/pool-snapshot.mjs`): the
portfolio, the market, the price, the pool's record and the share supply. `pricedAt` names the mark and, where the shares are
priced at a look, the look, with the slot of the look or else of the mark. The other figures are computed in the same way from one
simulation or one answer of the node: what a curve or an ended market pays, with the holder's shares where all are named, a
position with its market, the money to withdraw. The payment of a released redemption is simulated into an account that the
simulation opens empty; that needs the rent of a token account in the wallet, which is not spent. While a pool priced from a
pool has a position, that simulation has to take the look itself: a look that is only stored gives no figures.
Execution uses the pool and price at execution time. If the request has expired or the market has ended, the summary
names the reason and the asset returned in full (USDC for deposits, shares for redemptions). Where a request cannot be
filled as signed, `atCurrentMark` names why and the summary says that the holder's execution gives back what went in. A direct redemption of an ended market charges no exit fee.
The preview includes the fee and the rent in lamports for every account it creates, including your token accounts. The rent
terms are read once; a packet whose rent differs from what the node says for that size is not signed. `--max-rent
LAMPORTS` bounds the rent in all, and above 2,575 lamports a byte it has to be named; the message names the figure. An
option that a command does not use is refused.

With one request open, `execute`, `cancel` and `collect` take it. With several, name one with `--nonce` (from `status`).
With `--nonce` they read the request at its address, so this also works where the node lists no accounts.
A command stays with the request that it began with, told by everything that its record says. The reading behind the figures
shows the record again; if it is gone or another one by then, the command stops and says so, and never goes on with another.
An execution names the request's address alone, so a request that its holder files anew under the same number between the
showing and the landing is executed in its place: only the limits signed in that new request bound it then.
`execute` pays the accounts that the request recorded and refuses an option that names others.

### Exit codes and recovery

| Code | Meaning |
|---|---|
| 0 | done, or (without `--send`) the simulation passed |
| 1 | refused, failed on the chain, or not sent; the message says which |
| 3 | sent or recorded, not yet decided: run the same command again |

With `--send` the signed transaction is written to a journal before it is sent: a file beside the configuration, named
for the cluster, your address and the register (`--journal FILE` chooses another; it serves only that cluster, key and
register). While one is undecided, a run first follows it, sending the same bytes again, and signs nothing new. A
command that has landed is not sent again with the same arguments: the run names the earlier signature and stops. If you
mean to do it once more, add `--again SIGNATURE` with that signature. It holds only for the latest landing of that
command, so the same line run twice does not pay twice. Keep the file, and keep one configuration file per coin.

- **The run was killed, the connection lost or the output never arrived:** run the same command again. If it had landed,
  you are told so and nothing is sent.
- **`not found, and its last valid block height has passed`:** the client never calls this expired on its own, because a
  node without the history answers the same for a transaction that has landed. Look the signature up at a second node
  (`--check-rpc URL`, only read) or in an explorer of the cluster. If it is nowhere, `node exit-cli.mjs abandon
  SIGNATURE --rpc URL --config site.json --keypair key.json` asks both conditions once more and ends it; it refuses
  while the transaction could still land.
- **`another sender holds the journal`:** another run is at work. After a crash the message names the lock file, its
  process and its age; if no such process runs, delete that file yourself. The client never takes a lock over.
- **The disk was full:** if the message says nothing was sent, free space and repeat. If it names a signature, the
  transaction was sent; free space and run again, and it is looked up by that signature.

### A current price

Core trades, liquidates and pays out of a market with open positions only at a young mark. No service of ours is needed
for that: every command that needs it sends, ahead of its own instruction, the price program's look at the pool (or its
reading of Pyth's push account), the Adapter's record and the crank, each only where your node takes it
(`client/price-steps.mjs`). Where the node refuses the whole with them, as in a slot in which the market was cranked
already and the source has moved since, the command goes with the source's look alone or without any price step, and so
do the figures that a command reads before it is built. For your other markets it does so when their price is older than 64 slots. A close that
is filled against the pool sends `CheckMark` behind these steps.

A pool price follows the pool in spaced samples. After a silence of more than 150 slots it publishes again with the
fifth look, and takes additions with the ninth: `price` sends one such look, anyone may send it, and it is the one
command that is sent again and again. A Pyth publication older than 120 seconds cannot be used; the client says so and
waits for Pyth's next one.

    node exit-cli.mjs price --rpc URL --config site.json --keypair key.json --send

### What leaves how

| State | What the wallet does | Command | What it waits for, if not at once | Test |
|---|---|---|---|---|
| Curve shares, curve open | sells to the curve | `sell --min` | nothing; shares that would be paid nothing need `--flags 1` | `curve_shares_leave_without_a_market`, `curve_dust_is_sold_only_when_the_holder_accepts_nothing` |
| Shares of a full curve, market not started | reopens, then sells | `reopen`, `sell --min` | 600 s after the curve filled | `curve_shares_leave_without_a_market` |
| Free trading money | withdraws what a refresh leaves free | `withdraw --portfolio` | a refresh of the portfolio that succeeds. With a position in a market whose last price is more than 9000 slots old, a new price or the start of its wind-down. What open positions need as initial margin waits until they are closed | `the_money_of_a_withdrawal_is_that_after_the_refresh` |
| Position, market running (`side` long: `--limit` is the lowest price you sell at; short: the highest you buy at) | closes against the pool; the command puts the price steps and `CheckMark` ahead | `close --portfolio --limit` | such a close needs a current price; until then `close` sends the price steps alone. A refused close waits for another price or for the end of the market, which anyone starts 9001 slots after the last price | `a_close_beyond_what_the_pool_holds_is_two_fills`, `after_a_silence_the_exit_client_brings_the_pool_price_back_itself`, `a_position_on_a_cut_side_is_closed_in_full` |
| Position that cannot bear its loss | is liquidated | `liquidate --portfolio` | nothing | `an_insolvent_position_is_left_by_liquidation` |
| Gain of a closed position | refreshes the losing portfolios, then withdraws | `refresh --portfolio`, `withdraw` | the losers' settled losses; `status` names one losing portfolio at a time and how many follow | `a_gain_that_waits_for_the_loser_is_told_and_paid`, `a_gain_behind_two_losers_is_paid_one_refresh_after_the_other` |
| Position worth no contract after a cut | clears | `clear --portfolio` | nothing | `a_position_that_is_worth_nothing_is_cleared_not_sold` |
| Positions in several markets | closes each | `close --market` for each market, or `close-all` | as above | `closes_in_two_markets_share_a_packet_where_both_only_reduce`, `every_holding_leaves_after_the_price_stopped` |
| Pending request | executes once a usable price was published after it, or cancels | `execute --nonce`, `cancel --nonce` | cancel: 286 slots; with a price for the request only by the owner, from 1500 slots on | `guidance_without_a_later_price`, `guidance_with_a_price_for_the_request` |
| Returned deposit, owed payout or shares | collects | `collect --nonce` | nothing | `every_holding_leaves_after_the_price_stopped` |
| Pool shares | asks to redeem what is free, or with `--flags 0` in full or nothing | `request-redeem`, then `execute` | a price published after the request, within 1500 slots; for the part that is not free, no date | `a_redemption_with_a_position_pays_what_is_free_and_returns_the_rest`, `positions_in_two_markets_are_taken_over_and_the_first_market_closes`, `a_second_request_takes_free_numbers`, `shares_in_another_account_are_found_and_a_cancel_names_a_usable_one` |
| Shares of an ended market | redeems | `settle-fees`, `redeem --min` | the market resolved, which anyone brings about with `wind-down`, the listed blockers and `resolve` | `every_holding_leaves_after_the_price_stopped` |
| Position in an ended market | clears, claims, withdraws | `wind-down`, `clear`, `resolve`, `claim`, `withdraw` | the market resolved | `every_holding_leaves_after_the_price_stopped` |

`status` shows a holding, its next command or what it waits for. For shares of a running pool, `liquidity` shows
the USDC free for redemption, the pool's equity (capital plus locked margin, including settled fees), the value of the
pool's open position and the mark used for the calculation. The amount free can change before a request executes.
When a portfolio's refresh cannot be simulated, status
shows no amount of money and suggests nothing that depends on it. `close`, `clear`, `claim`, `liquidate`, `resolve`
and `wind-down` take the configuration of the coin whose market they act on. A holding that waits for the end of a market
lists under `blockers` what still stands in the way, with the command for each; `clear`, `liquidate` and
`claim --portfolio` need no signature of the portfolio's owner. Shares in any token account of the wallet are told;
`--share-account` and `--quote-account` choose the accounts.

### Run against the public Devnet node

`https://api.devnet.solana.com`, 27 December 2026, released generation (g0003), client at commit `8824262`, `--wallet`
without a key: nothing was signed or sent. The wallets are the holders found on 27 December by listing, at this node, the curves of the Curve program, the portfolios
of the released DEX, the Wrapper's request and locked-share records and the token accounts of each curve's share mint. A request is one JSON-RPC
call, one at a time. A dry run is accepted when the node's simulation passes; it verifies no signature.

| Market | Holding | Command | Slot | Requests | Result |
|---|---|---|---|---|---|
| JUP, started | pool shares | `status` | 537737255 | 14 | listed, next `request-redeem` |
| | | `request-redeem --min --max-forfeit` | 537737769 | 14 | accepted |
| JUP, started | free trading money | `status` | 537737339 | 18 | listed, next `withdraw` |
| | | `withdraw --portfolio` | 537737855 | 14 | accepted |
| SOL, curve open | the same money, this coin's configuration | `status` | 537737423 | 12 | listed, next `withdraw` |
| | | `withdraw --portfolio` | 537737940 | 13 | accepted |
| SOL, curve open | curve shares | `status` | 537737509 | 7 | listed, next `sell` |
| | | `sell --min` | 537738025 | 13 | accepted |
| Fartcoin, curve open | curve shares, first wallet | `status` | 537737595 | 7 | listed, next `sell` |
| | | `sell --min` | 537738111 | 13 | accepted |
| Fartcoin, curve open | curve shares, second wallet | `status` | 537737682 | 7 | listed, next `sell` |
| | | `sell --min` | 537738199 | 13 | accepted |

Without `--min`, `request-redeem` and, for the SOL curve shares, `sell` printed the present payment and stopped before
simulating the redemption or the sale itself. `status` of the five holdings (two of curve shares in Fartcoin, one each of
the others) listed the same amounts in every run from slot 537729669 on. Money in a portfolio belongs to the DEX, not to
a coin: the configuration of a coin without a market lists it too, because the client reads the line from the DEX
(`client/released-line.test.mjs`).

The node answered every request: it refused no listing and no simulation, limited nothing, and no program refused a
command. So the messages for a node's refusal are tested against answers in the form of its server, not recorded from
it (`client/node-errors.test.mjs`).

The listings above gave three curves (SOL and Fartcoin open, JUP with its market running), three portfolios of the DEX
(one with money, one empty, the pool's own, none with a position or a gain), no request record, no locked-share record,
and the holders of the table. So for this release, as far as the node's lists are complete, which the client cannot check,
there was no full curve without a market, no ended market, no position, no gain that waits, no request and no locked
shares, and these commands did not run against the node: `reopen`, `close`, `refresh`, `clear`, `liquidate`, `claim`,
`wind-down`, `resolve`, `execute`, `cancel`, `collect`, `settle-fees`, `settle-locked`, `collect-locked` and `redeem`.

The waits are the programs' rules (see "The pool's shares"). How long locked shares can
wait in a running market is not bounded here. A market without a price for longer than Core's bound refuses trades
until anyone publishes a round again or winds it down (`a_third_party_prices_a_quiet_market_and_trades`).

### The released generation, and moving to a newer one

With the configuration of the released generation this client sells and reopens curve shares. Once the market has
started it also closes your position, withdraws your free trading money, collects your locked shares and moves your pool
shares, with no keeper and no service of ours. `status` lists each holding with its amount, names the command when it is
its turn and says otherwise what it waits for. The released programs set these terms:

| Holding | Command | What it needs | Test |
|---|---|---|---|
| Position | `close --portfolio --limit` | a price published in the last minute: the released pool takes no order at an older one. The command takes the fill that the pool's side allows; `--amount` closes a part, and `status` names how much the pool takes | `a_released_position_and_its_money_leave_with_the_key`, `a_released_close_takes_the_way_that_the_pool_side_allows`, `a_released_close_into_a_flat_pool_has_its_own_size_limit` |
| Position, no new price or a loss above your money | `wind-down`, `clear`, `resolve`, `claim`, as `status` names them, then `withdraw` | the market's last price is more than 9000 slots old; the other portfolios of the market are cleared too, by anyone. `clear` refreshes your positions in other markets in the same transaction | `a_position_in_a_released_market_that_wound_down_leaves`, `a_released_position_under_water_is_named_and_cleared_after_the_end`, `a_released_loss_in_one_of_two_markets_is_cleared_with_the_other_refreshed` |
| Free trading money | `withdraw --portfolio` | nothing, also at an old price; what open positions need as initial margin waits until they are closed | `a_released_position_and_its_money_leave_with_the_key` |
| Gain of a closed position | `refresh --portfolio`, then `withdraw` | the losers' settled losses: anyone may refresh a losing portfolio, and `status` names one at a time and how many follow | `a_released_gain_that_waits_for_the_loser_is_told_and_paid`, `a_released_gain_behind_two_losers_is_paid_one_refresh_after_the_other` |
| Locked shares | `settle-locked`, then `collect-locked --lot` | to settle: free money in the pool (a smaller position of the pool or a deposit into it makes room) and a published price that the market can still take (the command brings it there and refreshes the pool), or the market resolved. A settled lot is collected at any time, also after Core closed the market | `released_locked_shares_are_settled_with_the_refreshes_in_front`, `released_locked_shares_are_told_after_core_has_closed_the_market` |

A position that cannot bear its loss cannot be sold: the released programs refuse the sale. It is liquidated, which this
client does not send in the released line, or cleared once the market has ended.

For the pool shares, `request-redeem`, `execute`, `cancel` and `collect` work while the market runs; after its price
stopped `wind-down`, `clear`, `resolve`, `claim`, `settle-locked` and `redeem`, also after Core has closed the market
(`a_holder_leaves_a_released_market_after_its_end`). `settle-fees` is there to be sent but never named: the Wrapper does
it within the settlement and the redemption.

A move to a newer release is two separate transactions, each signed by you. The newer release's addresses come from its
own file in `protocol/devnet/releases` (put them in `new.json`); none is published yet.

`C="--rpc URL --config old.json"` and `K="--keypair key.json --send"` below; write them out in your shell or set them.

1. `node exit-cli.mjs status $C --wallet YOUR_ADDRESS`: note your pool shares and any open request.
2. `spl-token balance QUOTE_MINT --owner YOUR_ADDRESS --url URL`: note your USDC.
3. `node exit-cli.mjs request-redeem $C --keypair key.json` shows the figures. Then `node exit-cli.mjs request-redeem $C
   --min USDC --max-forfeit USDC $K`; note the `nonce` it prints.
4. When `status` says `execute` for that number: `node exit-cli.mjs execute $C --nonce N $K`. A request that the pool
   cannot pay in full comes back as shares; if no usable price comes, `node exit-cli.mjs cancel $C --nonce N $K` once
   `status` says so.
5. Check the balance again, and that `status` no longer shows the shares. **Continue only if the USDC arrived**, and
   deposit at most the difference: the deposit would otherwise spend USDC that you already had.
6. `node exit-cli.mjs request-deposit --rpc URL --config new.json --amount DIFFERENCE --min SHARES $K`, note its
   `nonce`, then `node exit-cli.mjs execute --rpc URL --config new.json --nonce M $K` when `status` says so. If the
   deposit fails, the USDC stays yours.

## An offer: a coin with its terms

Whoever opens a curve chooses six terms, once: the target, the curve fee, the trading fee, the leverage of the market, its
price account and the kind. Together with the coin they
are the **offer**, and the offer is part of every address of the curve. So a coin can have several markets beside each other,
one for each set of terms, and nobody's key sets or changes terms: the Register has no instruction for them any more.

| Term | Range |
| --- | --- |
| target | 2 to 1,000,000 USDC, whole USDC (in base units a multiple of 1,000,000) |
| curve fee | 80 to 9,999 basis points |
| trading fee | 10 to 1,000 basis points |
| leverage | 2 (margins of 50 and 25 percent) or 3 (33.34 and 16.67 percent) |
| price account | the address of a finished record of the price program that prices the coin |
| kind | 0, a bonding curve: shares are sold along the price path. 1, a fair launch: every share at one price until the start |

    offer = SHA-256("PUOFFER2" | coin, 32 bytes | target, u64 | curve fee, u16 | trading fee, u16 | leverage, u8
                    | price account, 32 bytes | kind, u8)                                     86 bytes, little-endian

| Address | Program | Seeds |
| --- | --- | --- |
| curve | Curve | `"curv"`, offer, epoch as `u16` |
| share mint, escrow, fee escrow | Curve | `"shar"`, curve, `0` as `u16`; `"escr"`, curve; `"fesc"`, curve |
| slot of the offer | Register | `"mnts"`, offer |
| market record | Register | `"mkti"`, offer, epoch as `u16` |
| pool | Wrapper | `"curv"`, curve, epoch as `u16` |
| Core market (reservation) | Wrapper | `"mrkt"`, pool, reservation number as `u64` |
| Adapter state | Wrapper | `"adpt"`, pool, reservation number as `u64` |
| portfolio and matcher context | Wrapper | `"pfl_"`, pool; `"mctx"`, pool, `0` as `u32` |
| coin reference and published price | Feed | `"mfix"`, coin; `"mfed"`, coin, price unit as `i8` |

Use the canonical Solana program-derived address for each row, with the literal tags as ASCII, keys as their raw 32 bytes
and integers in little-endian order. Read the reservation number at byte 488 of the pool record to derive its Core market.

The Curve computes the offer from the terms in the instruction with the runtime's SHA-256 call and derives the address from
it. It takes no digest from outside; an account that is not at that address is refused. Slot, epochs, the curve that a newer
release overtakes and the mark of an emptied market belong to the offer: what happens to one offer of a coin leaves the
others alone. An overtaken curve has no slot any more. While it has holders it keeps its release and still takes purchases
and sales; once it is empty it takes none. Each offer names its price account: markets whose offers name the same
one share its price, and another offer of the coin can name another.

A market trades at the trading fee of its curve. The reservation creates it with this fee and the Verifier lets no market
start with another one. Core takes the fee from both sides on the contracts they open or take over, and none on what they
close or hand over; a fifth of it goes to the treasury and the rest to the pool, at every fee alike. The matcher's quote does
not contain it.

### The curve's money

The reserve escrow holds the reserve. The fee escrow holds five counters. A donation is in no counter.

| Counter | Whose it is, and where it goes |
| --- | --- |
| buffer | the market's. A purchase fills it first, up to 80 basis points of the reserve. The handover pays it out |
| pot | the holders'. A buyer pays an entry into it, a seller takes a part along. At most a fifth of the curve's opening price for each issued share, and nothing in a fair launch |
| pool part | the pool's: what the pot could not hold. The handover pays it out |
| protocol | the protocol's fifth of the fees that the buffer leaves. A sweep pays it out |
| ownerless | nobody's: the reserve and the pot of a curve whose shares were all burned outside. A sweep pays it out |

`S` is the number of shares that the curve has issued and not taken back, `2,000 * target - virtual shares`. Burns outside the
Curve do not change it, so a burned share's part of the pot stays with the rest.

A curve opens with a virtual quote of 9 targets and a virtual supply of 2,000 shares for each base unit of the target, so its
price path sells 200 shares for each of them up to the target, as a fair launch does. This is the figure without rounding: each
purchase is rounded down, so a curve that several purchases filled has issued a little less (two equal purchases at a target of
2 USDC give 399,999,999 shares, not 400,000,000). At purchases of a few base units the rounding can also cost one base unit
(0.000001 USDC) at a sale.

**A fair launch** (kind 1) sells 200 shares for each base unit of the net amount and pays `shares / 200` back for a sale,
so equal money always buys equal shares. The pot stays empty and there is no entry: what a purchase or a sale leaves for
holders goes to the pool part, and a seller takes no part of the collected fees. A holder can leave until the curve is full
for the first time, and gets the money back less the fee. Then nobody sells: the curve is frozen until the start. If the
start does not happen, anyone can reopen the curve after 600 seconds. Sales are possible again from then on, and a curve
that is filled after that does not freeze again: it stays open, also while it is full, until somebody starts the market. At the start the fees add at most the curve fee rate of the target to the capital; the buffer
receiver gets the rest. The limit acts at the start only: until then the part of the pool counts all of it, also what is
above, and the protocol takes its fifth of every fee that the buffer leaves. The points below that speak of the pot and of the price path are about kind 0.

- **Purchase**, opcode 2. The curve takes the signed net amount, cut to what it still needs. The fee is the curve fee on it,
  rounded up. The entry is `pot * shares / S`, rounded up, and zero without holders: new shares do not thin out the part of
  the others. The buyer pays net amount, fee and entry, at most the signed maximum. The fee joins the counters after the
  shares are issued, so the buyer has a part in what the own fee leaves for the pot. Because of the cap an entry is at most
  `ceil(net / 5)` (`th27_entry_bound`): rounded up, so a purchase of one base unit can pay one more as its entry.
- **Sale**, opcode 3. The seller gets the amount less the fee from the reserve, and `pot * shares / S` from the pot with the
  own fee in it. The least payment covers both. The cap applies afterwards to what stays. The last shares in circulation take the
  whole reserve and the whole pot, also after burns outside.
- **After the last share** the opening price path returns, and a purchase binds the curve to the newest release again. Buffer and
  pool part wait for the next holders. An overtaken curve gets no purchase any more, so there they become ownerless.
- **Reset**, opcode 13, for a curve whose shares were all burned: reserve and pot become ownerless, the rest is as after the
  last sale.
- **Sweep**, opcode 12, sent by anyone: the protocol's fifth, ownerless money and donations go to the treasury. Buffer, pot,
  pool part and reserve stay.
- **Handover**, called by the Wrapper: refused with fewer shares in circulation than the target has USDC base units (1122).
  The capital is the reserve with pot and pool part, of a fair launch at most the curve fee rate of the target of
  them, and in all at most the supply: a share's smallest unit starts with at most one base
  unit of USDC in the capital. The market's buffer gets the rest. **This is no promise about the last sale price.** The curve's
  price rises along the way and the pool pays every share the average, so a sale of a few shares just before the start can bring
  more than their redemption after it: 1 percent of the shares of a 1,000 USDC curve with a fee of 80 basis points, filled by
  one purchase and reopened, sells for 11.010698 USDC and redeems for 9.98 USDC (`a_late_sale_can_bring_more_than_a_redemption`).

Rounding favours the curve. `client/curve-money.mjs` is the reference model of these rules, `client/curve-quote.mjs` applies
it to a record of the chain, and a purchase has this data of exactly 35 bytes (1152 otherwise):

| Bytes | Value |
| --- | --- |
| 0 | opcode, 2 |
| 1 to 8 | net amount in USDC base units, `u64` |
| 9 to 16 | the most to pay in all, `u64` |
| 17 to 24 | the least shares, `u64` |
| 25 to 26 | epoch, `u16` |
| 27 to 34 | version of the release: that of the curve, or of the head without holders, `u64` |

`quotePurchase` of `client/curve-quote.mjs` gives amount, most and least, `buy` of `client/instructions/curve.mjs` builds the
instruction, and `client/summary.mjs` names coin, amount, most, least and the market's terms from the built packet. It
refuses a purchase whose curve is not that of the given terms.

The Curve checks a purchase in this order: phase (1172), epoch (1160), an overtaken curve without holders (1198),
release (1157), a reserve without holders (1171), an amount of zero (1173), shares (1174), maximum (1169).

A purchase does not name how often the curve was reset, because epoch, release, maximum and least shares already bound what the
buyer gets: one that was signed before a reset lands after it only within the same limits.

The model of the proofs, `sources/curve/proofs/CurveModel.lean`, has these rules as steps. For every reachable state and every
order of steps it shows, among others:

| Theorem | Statement |
| --- | --- |
| `opens`, `th7_holders_can_empty_the_curve` | From an open curve, and from a full one ten minutes after it froze, at most one step leads to an open curve in which everybody holds what they held. From there the holders of all shares can sell them all, one after the other, if for each there is a signer who may burn them (`MayBurn`); the curve then is as at its opening, and takes purchases unless a later epoch of the coin has overtaken it |
| `th33_fee_escrow_covers_the_counters`, `th33_no_step_makes_or_loses_money` | The fee escrow holds at least its five counters. A purchase, sale, reopening, reset and handover change escrow and counters by the same amount |
| `fair_no_pot_no_entry`, `fair_equal_money_equal_shares`, `fair_issued_within_reserve`, `fair_fees_in_capital_within_rate`, `kind_never_changes` | A fair launch has no pot and no entry; equal net amounts buy equal shares; at most 200 shares are issued for each base unit of the reserve; at the start the fees add at most the curve fee rate of the target to the capital, which bounds what reaches the capital and not the part of the pool before it; no step changes the kind |
| `fair_money_comes_back` | In every reachable open or frozen state of a fair launch with valid terms, 200 `n` shares, as many as the net amount `n` buys, are worth exactly `n` of the reserve, and at least `n` if they are all shares. It says what a sale is worth, not who bought the shares or that one is paid |
| `th33_pot_is_capped`, `th27_entry_bound` | The cap of the pot, and the entry of a purchase of `net` base units: at most `ceil(net / 5)` |
| `th27_round_trip` | A sale of exactly the shares that a purchase has just minted, with no step in between, returns at most what that purchase cost |
| `th13_buffer_follows_the_reserve`, `th13_buffer_leaves_only_at_an_end` | The buffer is at least 80 basis points of the reserve while the curve trades. It leaves by the handover, and for an overtaken curve by the last sale or the reset |
| `th11_sweep_pays_only_what_nobody_waits_for`, `th33_handover_amounts` | What a sweep and a handover pay, as above |

That the program follows the model is not one theorem. `sell_pays`, `buy_pays`, `reset_pays`, `sweep_pays` and
`handover_conserves` ([Proved](#proved)) speak of the program itself.

### The curve record

688 bytes with the mark `PUCURVE9`; every number is a little-endian `u64` unless it says otherwise. The offsets are final for
this line, so that a listing can filter by the coin at byte 16.

| Bytes | Field |
| --- | --- |
| 8 to 11 | phase, bump, reopened, overtaken (one byte each) |
| 12 | epoch (`u16`) |
| 14 | kind: 0 bonding curve, 1 fair launch (one byte) |
| 15 | reserved, zero |
| 16, 48, 80, 112, 144 | coin, share mint, escrow, fee escrow, payer of the opening (keys) |
| 176, 208, 216 | **target, curve fee, trading fee** as signed at the opening |
| 184, 192, 200 | virtual quote, virtual shares, reserve |
| 224, 232, 240 | time of the opening, of the freeze, of the graduation (`i64`) |
| 248, 256 | fees charged, without entries, and money without an owner, over the curve's life (modulo 2^64) |
| 264 | **buffer**: held for the market's start |
| 272 | **ownerless**: held, without an owner |
| 280, 288, 296, 304 | paid out: the protocol's part, money without an owner, gifts, and what the buffer receiver got |
| 312, 344, 376 | reserve receiver, pool, release (keys) |
| 408, 440 | commitments to the evidence and to the state before the start (32 bytes each) |
| 472, 480, 488, 496 | vault before, share supply, escrow after, version of the head |
| 504 | market (key) |
| 536 | reserved, zero |
| 544, 576 | buffer receiver (key), **offer** (32 bytes) |
| 608, 616, 624, 632 | **pot, pool part, protocol, carry** |
| 640 | **paid capital**: what the reserve receiver was paid at the handover |
| 648, 656 | **leverage**, **price account** (key), as signed at the opening |

The fee escrow owes `buffer + pot + pool part + protocol + ownerless`; the carry counts fifths
of a base unit and is no money.

`FinalizeHandover` hands the Verifier's `AssertGraduationV1` the data of the start. It holds the paid capital at byte 1,
taken from byte 640 of the record, the key of the curve at byte 57, from which with the epoch at byte 121 the pool's
address follows, the trading fee at byte 123 as `u16`, the leverage at byte 238 and the price account at byte 239. The
Verifier refuses a fee outside 10 to 1,000 basis points, a leverage other than 2 or 3 and a market with another fee or
other margins (1386), and another price account.

## A new curve after an emptied pool

The Register gives an offer its next curve when its last market is resolved, superseded by a later release, or emptied.
`MarkEmptied`, opcode 13 of the Register, is sent by anyone. It binds release, market, pool and share mint to the market
record, asks the release's Verifier (`AssertEmptiedV1`, opcode 4, read-only) and sets a flag in the record that nothing
clears. It leaves the offer's slot as it is. It fits into one transaction with `Curve.Open`.

While the market runs and something is open in it, the [reserve](#the-pools-shares) keeps shares in only while the pool
has equity: at zero equity an accepted payment of nothing can burn every share, and holders can burn share tokens outside
the program.

The Verifier accepts a pool only with no share at all: the share mint's supply, the shares of pending
redemptions and the owed shares are all zero, and so is the word at 504, which the released line used for locked shares. One share in any of them holds the offer; other offers of the coin are free. What that means
is under [limits](../../../docs/TRUST.md#its-limits). Once all are gone, a deposit into such a pool is never taken: it waits, and comes back whole
(what is proved of this is below). Waiting deposits and owed quote do not count: the
Wrapper still returns and pays them. The old market is not read and not written, so its traders close and withdraw as
before. `client/reopen.mjs` says whether an offer can get a new curve and which instruction anyone can send next.

The released Register's and Curve's theorems are checked for these sources, those about the Curve's trades, reset and
sweep without a premise about what called programs do (above), TH-8 now with the third way to a finished
market. New:

| Theorem | Statement |
| --- | --- |
| `assert_emptied_reads` | A successful `AssertEmptiedV1` writes nothing and has found a release record of the Register that names the program with the given id as its Verifier, and the pool owned by the release's Wrapper, of this release, market and share mint, the mint of Token with supply zero, and no share locked, waiting or owed |
| `mark_after_assertion`, `assert_names`, `mark_asks` | A successful `markEmptied` called the Verifier of the market's release with success, with the release, market, pool and share mint that the record names, and set the flag after it. Nothing else is written after the call, and at the end the flag is 1 |
| `emptied_only_by_assertion`, `emptied_is_permanent`, `emptied_keeps_market` | Of the Register's transition model: the flag is set only by `MarkEmptied` and only if the Verifier asserts the pool of the record empty, is never cleared, and `MarkEmptied` changes nothing but the flag |
| `empty_stays_empty`, `empty_runs_empty` | Of the pool model: from a total of zero no step and no accepted run creates a share |
| `no_share_outside_execution`, `no_share_by_the_others`, `no_share_by_return` | Of the program, for any accounts: fees, claims, collecting, requests, cancelling, `Identity`, `Graduate`, `ReserveMarket`, `AssertPortfolio`, `RefreshIfStale` and the return path of an execution make no call that mints |
| `no_share_by_resolved_redemption`, `no_share_by_recovery` | Of the program, with the accounts laid out as the loader makes them: the redemption after the resolution and the recovery make none either. They withdraw from Core with data that begin with 7, the byte of `MintTo`; the program has checked that the called account has Core's key, and it still has it at the call |
| `no_share_by_deposit`, `no_share_by_priced_redemption` | Of the program: an execution of a deposit that reads a total of zero makes no such call. Nor does a priced execution of a redemption, in the layout of its premises and if the account named as Core has Core's key; the whole of `executeLpRequest`, in the next row, checks that key itself |
| `no_share_by_whole_deposit`, `no_share_by_whole_redemption` | Of the program, the whole of `executeLpRequest`: for a redemption it makes no call that mints. Nor does it for a deposit if at its entry the share mint counts no share. The refresh and the fee settlement, which come before the total is read, do not change that |
| `no_share_from_loader` | **Of every accepted instruction of the Wrapper, from the loader's state:** the function that the entry point calls, in the state in which it is called, makes no call that mints. For `ExecuteLpRequest` the premise is that the chain stores the pool and the share mint that it is given with their lengths, and a supply of zero (`Shareless`); for the other instructions there is none |
| `no_share_after_assertion` | The two programs joined: if the Verifier accepted `AssertEmptiedV1`, and the chain stores that pool and share mint as it did then, no accepted instruction of the Wrapper makes a call that mints, in the same sense. An `ExecuteLpRequest` must name that pool. That it then names that share mint too follows from its checks (`execution_names`) |
| `nothing_deposited`, `empty_deposit_returns` | A pool without a share mints none for a deposit: its execution is the return |
| `emptied_on_chain` | What `assert_emptied_reads` says, of a whole instruction and of the accounts as the chain stores them: if the Verifier's entry point accepts data that begins with 4, from the state that the loader makes, the instruction names four different accounts, none writable or signing; release, pool and share mint are stored with their lengths and as said above; the pool names the key given for the market, and the release names the program that ran. The account of the market is not checked: nothing is said of its owner, length or data, nor that there is one |

**Not proved.**

- That an emptied pool stays without shares over any number of transactions. `no_share_after_assertion` speaks of one
  instruction and assumes pool and share mint as the Verifier saw them; in between, the pool's other words may have changed.
  That only the Wrapper can sign for the authority of the share mint is a rule of the runtime.
- That the entry point's own steps before the function make no call. They read the accounts and the data; that is read off
  the program.
- That no other order of the Token program raises a supply. A minting call here is any call to the Token program whose data
  begin with 7 or 14, its two orders to mint, or with 255, under which later versions of it take several orders in one call,
  whatever the number of accounts (`NotMint`). That its other orders raise none is a fact about that program and is assumed.
  The statements speak of the calls that the Wrapper makes, not of those that a called program makes in turn.
- What the Verifier's assertion means in the Register's model: it takes the answer as given. No refinement connects
  the model's `MarkEmptied` to the handler, whose call `mark_asks` states.

`MarkEmptied` and `Curve.Open` in one transaction, and the sizes, are measured by `harness/tests/reopen.rs`.

### What an opening signs

`Curve.Open`, opcode 0, carries the six terms that its sender chose.

| Bytes | Value |
| --- | --- |
| 0 | opcode, 0 |
| 1 to 32 | mint of the coin |
| 33 to 34 | epoch, `u16` |
| 35 to 42 | rent base, `u64` |
| 43 to 50 | rent per byte, `u64` |
| 51 to 58 | funding of the offer's slot, `u64` |
| 59 to 66 | target in USDC base units, `u64` |
| 67 to 68 | curve fee in basis points, `u16` |
| 69 to 70 | trading fee in basis points, `u16` |
| 71 | leverage of the market, 2 or 3 |
| 72 to 103 | price account of the market |
| 104 | kind, 0 or 1 |

Numbers are little-endian. The data have exactly 105 bytes, any other length is refused (1152). The fourteen accounts are
the thirteen of Generation 3 and, read-only at index 13, the price account; the slot is that of the offer. The Curve checks the ranges (1165), computes the offer and compares
the curve's address with it (1191), and only then creates accounts. `open` of `client/instructions/curve.mjs` takes the coin
and the terms and derives every address from them. For the review before signing, `client/summary.mjs` reads the terms out
of the built packet and derives the addresses again: it refuses a packet whose curve, slot or coin is not that of its terms,
and, if the caller names the chosen terms, one with others. It does so also when `MarkEmptied` or `MarkResolved` stands in
front of the opening in the same transaction.

No other instruction of the Curve takes a value of the config on behalf of a signer:

| Instruction | Why nothing changes |
| --- | --- |
| `Buy` | names epoch and head version; target and fee come from the curve's record |
| `SellV1` | reads no config; the fee comes from the curve's record and the least payment is signed |
| `Reopen`, `RecoveryReset`, the restart after the last sale | read no config; the curve keeps the target and fee of its opening |
| `Sweep` | reads no config; the treasury is compiled in |
| `HandoverV1`, `FinalizeHandover` | called by the Wrapper; no value of the config becomes a term |

### Retired numbers

The Register of this line names no market of a coin as recommended and sets no terms of curves. Anyone can rank markets off
chain. These numbers had a meaning in Generation 3, or in this line before its release (1199, 1279). They are not used and are not given to anything else:

| Program | Opcodes | Error codes |
| --- | --- | --- |
| Register | 1, 11, 12 | 1223, 1227, 1253, 1264, 1274, 1279 |
| Curve | 1 | 1158, 1161, 1170, 1199 |
| Verifier | 2 | 1343, 1345, 1395 |

A retired opcode is refused like an unknown one (`InvalidInstructionData`), so a purchase signed for the layout of Generation 3
is read with no new meaning. The offer's slot keeps its 160 bytes. The 32
bytes at offset 112, which named the recommended market, are reserved: zero from the creation of the slot on, and no
instruction reads or writes them. The same holds for the bytes 168 to 191 of the config, which held the terms version, the
target and the fee of new curves.

`Initialize`, opcode 0 of the Register, has 49 bytes of data: the operator at byte 1, the notice at 33 and the funding of the
config at 41. The notice between the proposal and the activation of a release is 0 to 86,400 seconds (1263 beyond that).

## From the loader to a function

The statements about functions ask for a state in which the accounts lie apart, a list of them stands on the stack, and so on.
These theorems lead there from the state that the runtime model's loader makes of an instruction (`serializeTxWithCpi`), for the
stored accounts, any list of accounts and signers, any data and any answers of called programs. They speak of the runtime model,
not of the validator. The one premise is the size of the input (`Small`): at most 255 accounts, no length that wraps, and an end
below 2^62.

| Theorem | Statement |
| --- | --- |
| `small_of_limits` | `Small` holds for at most 255 accounts of at most 10 MiB each and at most 10 KiB of instruction data |
| `Handed.shows` | For a list of `n` accounts as an entry point makes it (`Handed`): at position `i` the function finds the key that the instruction names there, with the owner, lamports, length and data that the chain stores, and the marks for signing and writing as the instruction asks |
| `Handed.input`, `Handed.spaced`, `Handed.recorded`, `Handed.keys_apart` | For such a list the premises `Input`, `Spaced` and `Recorded` hold, and, if no account is repeated, the keys at different positions differ |
| `Handed.before_data`, `data_place`, `Keeps.data_byte`, `Keeps.program_key` | The instruction data and the program's id lie above every account of the list, and hold the bytes and the id of the instruction |
| `opened`, `Wrapper.dispatched`, `Verifier.dispatched` | A run of the entry point of the Wrapper or the Verifier is refused, or it is the run of the function that belongs to the first byte of the data. Before that nothing has changed but the stack pointer and the bytes between it and the top of the stack (`Keeps`) |
| `Wrapper.collected` | An accepted walk of the Wrapper over `count` accounts (`collect`) leaves such a list, writes nothing else, and no account is repeated. Premises: `count` is above zero, the instruction has at least so many accounts, the place for the list lies in the stack in use, below its top, nothing outside the stack has changed before, and the walk begins at the first account |
| `Wrapper.collected_paired` | The same, with the same premises, for the walk that is given a mask of permitted pairs (`collectPaired`), for any mask: an account is repeated only at a position for which the mask names a pair, and only from the other position of that pair. Which mask an instruction gives is not part of it |
| `Wrapper.from_loader` | **The Wrapper whole.** A run of its entry point is refused, or it is the run of the function of one of its fourteen instructions, with exactly the accounts and the length of data of that instruction, the list as above, and the instruction's data and the program's id at the places given to the function. No account is repeated, but for the pairs that three instructions permit: the owner may be the payer in `ExecuteLpRequest` and the caller in `CancelLpRequest`, and in `CollectLpRequest` account 7 may be account 5 and account 8 account 6. |
| `Wrapper.retired_refused` | An instruction whose data begin with 13 or 14, the opcodes of the released line for locked shares, is refused, whatever its accounts are |
| `Wrapper.accepted_ready` | For an accepted instruction of the Wrapper, whichever of the fourteen, the premises of the statements about its function that concern the accounts, the data and the stack (`Ready`): `Input`, `Spaced`, `Lengths`, a stack pointer of at least 120,000, data and program id beside every account, the accounts as they are stored (`Loaded`), and every two keys different that the instruction does not permit to be one. `Identity` is given no account, and its data name the commitment. Each case keeps the successful run, the counts of accounts and bytes, and that the data in memory are the instruction's (`Keeps`). |
| `identity_from_loader`, `graduate_from_loader`, `reserve_market_from_loader`, `leaving_from_loader`, `redeem_resolved_from_loader`, `request_deposit_from_loader`, `request_redeem_from_loader`, `cancel_from_loader`, `collect_request_from_loader`, `assert_from_loader`, `refresh_from_loader`, `execute_from_loader` | For an accepted instruction of each of the fourteen from the loader's state on a part of what the statements in the sections above say of its function; `SettleFees`, `ClaimFees` and `RecoverOrphan` have `leaving_from_loader`, which holds for eight instructions and ties the first byte to the positions of the accounts (`layouts`), among which are all that an order may write. For `RequestDeposit` and `RequestRedeem` the new request holds what the instruction's own data and keys say (`Filed`), but its bump, slot and time are not named. |
| `Wrapper.cancel_goes_through`, `Wrapper.request_goes_through` | From the loader's state on the Wrapper **accepts** the owner's cancellation of a waiting redemption, after which the request's account is `Closed`, and a holder's request for a redemption, which then stands in account 4 as the instruction says it (`Filed`). The instruction has the opcode, length and accounts of its kind (`Cancels`, `Asks`), and its accounts meet the premises of `cancel_accepts` and `request_accepts`. The written accounts of the Token program, and for a request the holder and the new account, hold no program; for a cancellation no key exists for the pool's address. The called programs answer as the runtime model's do |
| `Loader.Wrapper.Example.asking_met`, `Loader.Wrapper.Example.cancelling_met`, `request_accepted`, `cancellation_accepted` | **These premises can hold together**, in two separate examples: a request for 10 of 40 shares, and the cancellation of a request that has waited for 1,500 slots. Each is written out with all its accounts, every premise is proved of it, and the Wrapper accepts it, with nothing left to assume. The second does not begin with the state that the first leaves. The accounts hold the fields that the two instructions read and zeros elsewhere, so the examples show that the premises do not contradict each other, not that a pool comes into such a state. The called programs are those of the runtime model |
| `Register.from_loader`, `Register.accepted_given` | **The Register whole**, in the same way, for its eleven operations. Account 1 of `ProposeRelease` may be account 0, and account 5 of `ReserveCurve` account 4. An accepted instruction is the successful run of the function of its first byte (`functionOf`), with the accounts and bytes of that operation (`operations`), and meets the premises that the statements about the functions share (`Given`) |
| `reserve_from_loader`, `commit_from_loader` | What an accepted `ReserveCurve` and `CommitGraduation` have checked and written, as the Register's statements say it, from the loader's state on, with the offer, the epoch and, for the commit, the other values that the instruction's own data name. The premise about the System program (`SystemLeaves`) stays, for `ReserveCurve` only when the slot address is System-owned and has zero data length |
| `emptied_from_loader` | In an accepted `MarkEmptied` the market record names release, market, pool and share mint by the keys of the instruction, and account 2 has the key that the release names as its Verifier. The call of that program succeeded, and in the state of the call the accounts that it names carry the keys of the instruction. The flag was written behind it, nothing else was written after the call, and in the final state the flag is 1. That the keys in that state are still those before the call is not stated. The call in the statement is not tied to the call that the runtime records |
| `Curve.from_loader` | **The Curve whole**, for its eight operations. Account 12 of `openCurve` may be account 7. A finalization has 19 to 33 accounts, and 18 bytes of data and as many more as byte 17 says. Its first seventeen accounts are different, those behind may repeat any earlier one, and a second list has account 0 in the place of each repeated one |
| `Curve.accepted_ready`, `buy_from_loader`, `sell_from_loader`, `reopen_from_loader`, `sweep_from_loader`, `reset_from_loader`, `handover_from_loader` | For an accepted instruction of the Curve the premises of the statements about its function, as for the Wrapper. For the six functions that a statement speaks of also what it says of the recorded reserve, and for a handover of the amounts, from the loader's state on. The amount and the minimum of a purchase and of a sale are the words of the instruction's own data. For a sweep the premise is that the curve has not graduated. What `openCurve` and `finalize` do is in `open_from_loader` and `accepted_turn` ([above](#proved)) |
| `Curve.sell_goes_through`, `Curve.reopen_goes_through` | From the loader's state on the Curve **accepts** a holder's sale while the curve is open, and anybody's `Reopen` of a curve that has been frozen for 600 seconds, which is open afterwards; both for a bonding curve and for a fair launch. For a sale (`Selling`) the seller signed, the record is a curve's at its own address, mints, token accounts and escrows are what they stand for, usable and with room in their lengths, the account that is paid has no delegate and no close authority, and its owner is neither the curve, the Curve's program, the System program, the incinerator nor the account itself (that somebody can sign for that owner is not part of it); the seller holds the shares, the curve issued at least as many, and both escrows hold what the record says; the record's carry is below five, the balances of the two escrows and of the paid account are together below 2^63, and the other sums fit in a word. The payment reaches the minimum, and if it is zero, byte 17 accepts that. The last shares can be sold this way too. For a reopening (`Reopening`) the record is a curve's at its own address and writable, the clock's time is not negative, and the time of the freeze plus 600 seconds fits and has passed. The Token program answers as the runtime model's does (`TokenAnswers`, `BurnAnswers`) |
| `Loader.Curve.Example.selling_met`, `Loader.Curve.Example.reopening_met`, `sale_accepted`, `reopening_accepted` | **These premises can hold together**, for a bonding curve and for a fair launch. For each kind one sale and one reopening are written out with all their accounts, every premise is proved of them, and the Curve accepts them, with nothing left to assume. The sale is of a curve after its first purchase, the reopening of one that a single purchase filled. This is evaluated, not proved: the `#guard` lines evaluate whether the opening leaves the curve, mint and escrows used by the purchases, whether the smaller purchase leaves those accounts and the buyer's shares as the sale finds them, and whether the full purchase leaves the frozen curve as the reopening finds it, with the mint, shares and escrows checked against separate fixtures. The other accounts are chosen. The called programs are those of the runtime model; two calls of the opening that it does not know, the Token program's `InitializeMint2` and the Register's reservation, are answered by stand-ins |
| `fair_purchase`, `fair_sale` | **One price for everybody in a fair launch**, for accepted instructions from the loader's state on, with the orders to the Token program and no other calls. A purchase orders `n` base units out of the buyer's account into the reserve escrow, fee and entry into the fee escrow, and the mint of 200 `n` shares, also the purchase that fills the curve. A sale of 200 `n` shares that are not all shares orders their burn with the seller's signature, the payment of `n` less the fee to the account given, and the fee; nothing comes out of a pot. The recorded reserve rises and falls by `n`, and the signed minimum is met. Condition: 200 `n` fits in 64 bits. The run is accepted only if every order returns success; that the Token program then moves, mints and burns these amounts is its own part. The last shares take the whole reserve instead, which the model covers |
| `Verifier.from_loader` | **The Verifier whole.** A run of its entry point is refused, or it is the run of the function of one of the four operations, with exactly the accounts and the length of data of that operation, no account repeated, none writable or signing, the list as above, and the instruction's data and the program's id at the places given to the function |
| `small_met` | The premise holds of an `AssertEmptiedV1` built from bytes. That the entry point accepts it, and refuses it with an account repeated, writable or signing, with another count or length, or with a locked share, is evaluated by `#guard` in `LoaderChecks.lean`, not proved |

A refused run ends with an error, and the runtime keeps nothing of it. The matcher's statements about accepted calls speak of its
entry point already, by upstream's reasoning about handlers. `LoaderWalkChecks.lean` evaluates some walks and an `Identity`:
tests, not proofs.

## What is assumed

What the statements about calls rest on and no theorem here shows. It is not the list of all premises: those stand with
the statements, in the sections above.

- **An accepted call runs the called program.** When a call is accepted, the program whose key the caller names has run, as
  its Lean function describes it, once and to a successful end. It found the instruction data and the accounts of the call as
  they stood in the caller's memory, and the caller finds the accounts that the program may write as the program left them. The
  runtime does this, together with the loader and the entry point of the called program, if the bytes at that address do what the
  Lean source says. Theorems take it as a premise for two calls, each only what it needs of it:
  - `Ran`, in `graduate_joined`: the Wrapper's call of the Curve's `handover`, with data, accounts and what comes back.
  - `Called`, with `Handed`, in `reserved_closes`: the Wrapper's call of Core that creates a market, with program, data and
    the keys of its four accounts. `terms_asked` and `handed_closes` use only the part about the data (`Handed`).
    That Core accepted the call is a condition of its own in `handed_closes` and `reserved_closes`.

  A third use is no premise of a theorem. Whoever reads the statements about the pool's shares as statements about the
  accounts that the refresh left, or that the instruction leaves, needs it: **Core's calls in the fee settlement, in the deposit
  of a cost and in the withdrawal of a payment leave the pool's margin, initial margin, position and unpaid gain as they
  were.** Upstream proves this for accepted calls of Core's program, in `Percolator.Core`:
  - `Audit.PotPayout.onlyThisPotPays` and `Audit.PotPayout.nothingElseChanges`: paying out the reward or the buffer changes
    this one pot of the market, and no account but the market, the paid account and the vault, so no portfolio.
  - `Audit.PayIn.goalGetsIt` and `Audit.PayIn.nothingElseChanges`: a deposit into a portfolio raises its capital by the amount,
    changes no other field and no position, and no account but the portfolio, the paying account and the vault.
  - `Proofs.Withdraw.yourFreeMoneyPays` and `Proofs.Withdraw.nothingElseChanges`: a withdrawal lowers the capital by the amount,
    changes no other field and no position, and no account but the portfolio, the paid account and the vault.

  That the Wrapper's calls are such calls is what is assumed. `sources/proofs/CoreCalls.lean` restates these six statements
  and proves each from upstream's theorem at the pinned commit. `build.sh` stops if a proof no longer compiles or depends on
  an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The amounts and the changes to the decoded records are
  written out here. The calls, their acceptance, the account and position readers, `OnlyDataChanges`, `IsRecord`, `Takes`,
  `OnlyChanges`, `PaysIn` and `PaysOut` retain upstream's definitions. This check does not establish that any such call
  succeeds.

  For every call but the first two the statements say what the caller asks for and what it checks afterwards, not that the called
  program did it. Where they need more of the Token program or the System program, their premises name it (`Exact`,
  `Till`). If the assumption were wrong for the `handover`, `graduate_vault_delta` would still hold, and what left the curve's
  escrows would be open.
- **The entry point gives each function what its premises ask for.** For each opcode it runs the function that the statements
  name, with the accounts of the transaction in their order, the instruction data and the program's id, laid out as the
  premises about layout, recorded lengths and stack ask. This is proved for every instruction of Wrapper, Verifier, Register and
  Curve, from the state that the runtime model's loader makes ([From the loader to a function](#from-the-loader-to-a-function)).
  Assumed is that the validator's loader makes this state, and that the input is `Small`.
- **The upgradeable loader keeps its rules.** A program whose code account names no upgrade authority is never changed; the code
  account that the program's account names holds the code that runs; only a program that passed the loader's verification is
  marked as executable, and that mark reaches the Register's input as it is. `Successor` says what an accepted proposal found in
  the two accounts; that this fixes the code is the loader's part. The model of the loader's input does not carry the mark, so
  it is in the statement about the function (`RegisterProposed.Frozen`) only.
- **The runtime writes the instructions sysvar.** The account at the sysvar's address holds the instructions of the running
  transaction in their order, each with its program, its accounts and its data, their number, and the place of the one that
  runs now, and no program can write it. The Curve reads there that a `handover` is followed by the `finalize` of the same curve
  and that this is the last instruction of the transaction. The programs check the address. A statement that speaks of the
  next or the last instruction speaks of what this account says; that it says what the transaction holds is the runtime's part.
- **The Token program leaves the length of an account as it is** when it moves tokens or changes the authority of a mint. This
  is the last part of `Ran`, for the five accounts that the Token program may write in the `handover`. It is a property of that
  program, not of calls.
- **The Token program and the System program answer as the runtime model says**, in the statements that an instruction is accepted
  (`request_goes_through`, `cancel_goes_through`, `sell_goes_through`).
  The model is lean-svm's classic Token program. `TokenAnswers` names what is used of it for a transfer, with data of ten bytes, and `BurnAnswers` for a burn, with data of nine.
  A request also creates its account and takes the model's rule for called programs as a whole (`CpiPolicyNested`). That the deployed Token program answers the same is not proved. Nor do these statements say that the
  network takes the transaction or that its computing limit suffices.
- **Accounts have ordinary sizes.** `Small` bounds the accounts and the data of an instruction; every input within the runtime's
  limits is below it: at most 255 accounts of at most 10 MiB and at most 10 KiB of data.
- **A price is the number in the price account.** The statements that use a price, a mark or a look speak of what the accounts hold.
  That this is what the coin is worth is proved nowhere.

`HandoverJoinedChecks.lean` evaluates `Ran` in an accepted run with stand-ins for the other programs, `called_met` proves that
`Called` can hold. Neither shows that the runtime meets them. The harness runs both instructions with the compiled programs.

## What is checked, and how

**On the real price program** (`harness/tests/lp/real.rs`, `exits/real.rs`, `wallet/cases.rs`) the price account is
opened by the price program on a pool, or read by it from a push account, every price is one of its looks or readings,
and the matcher's check is its own instruction. Raydium itself is not run: the pool's accounts are written by the test,
and a swap moves the two vaults by the constant product and fee. Pyth's push account is written by the test, and the
Pyth price account is not opened by `Init`, which takes SOL and JUP only. A market start on Pyth is not shown through
the real reader: it takes a written price record.

| Path | Compute units | Bytes |
| --- | --- | --- |
| Market start on a pool price, the account looked at from its first look on | 136,906 | 1,008 |
| Market start on a Pyth price | 139,906 | 1,008 |
| Opening fill: look, record, crank, `CheckMark`, trade | 18,469 | 885 |
| Reducing fill: look, record, crank, `CheckMark`, refresh, trade | 20,552 | 892 |
| Adding close through the exit client, pool price | 24,286 | 915 |
| Adding close through the exit client, Pyth price | 23,203 | 815 |
| `price` after a silence: look, or look, record and crank | 2,887 and 7,506 | 448 and 588 |
| Liquidation through the exit client, the market's price young | 2,956 | 314 |
| Program wallet: opens, closes adding, is paid out | 20,652, 23,292, 2,619 | 863, 870, 398 |

**The other suites write the price record and, where they build their own trades, the matcher's check** (`graduation/publisher.rs`,
`lp/world.rs`, `matcher/world.rs`, `graduation/trader.rs`). They show what Core, the Wrapper and the matcher do with a
record. They do not show that the price program publishes such a record, that a pool or Pyth leads to it, the order
of instructions in a client's transaction, or what a price that falls behind costs the pool.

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
  set or all empty here, so that one read at the place of another would go unnoticed. `harness/tests/tags.rs` sets one at
  a time against the programs.

Covered runs: an adapter with two Pyth feeds, trades with and without a named price and "only reduce", a matcher fill, a takeover and a
liquidation in one market. What is not run is listed in [TRUST.md](../../../docs/TRUST.md#what-is-only-tested).
The suite `exits` runs a takeover across several markets and a close of the first market;
`coexistence` moves pool shares from the released pool into this line's and checks the shares minted, a failed deposit, and that
locked shares and a receipt in the released pool stay byte for byte. Op 0, 1 and 2 of the OracleAdapter are literals in upstream's dispatch, and the
decimals of a mint have no upstream accessor: only the harness checks these. The matcher fill of these runs is answered by the harness's
own small matcher, not by the pool's.

`PERPUP_RECORD=1 harness/run.sh --test agreement` rewrites `client/fixtures/accounts.json` after a deliberate change; `build.sh` then
writes the new `decoded.json` into its work directory and stops until it is committed. `client/fixtures/keys.json` holds the public keys
of the harness's fixed test seeds, which Lean writes into instruction data.

## Not here yet

- The released line's capacity refresh has no counterpart: the matcher reads the market itself.
- The statements listed above as left open.
- A release build.
- The keeper and the other off-chain tools of the client.
