<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Wrapper

Turns a full curve into a market with a pool, and runs the pool for its liquidity providers until the last share is paid. Every
instruction of section 15.5 is built. The rules are in `../../spec/INTERFACE.md`, sections 5.4, 10, 11 to 11.10,
12.3 and 15.5.

**Can someone else take my money?** When you take out, collect or cancel, direct payment orders name a destination whose
token owner field matches your recorded wallet or signing holder. Some amounts can stay owed for later collection. This assumes that Solana and
its Token program carry out the instructions as specified, and that you have not given someone else a spending right over
that account. The Token program's execution of an order is part of that trusted base, like the rest of Solana: it is
assumed once, here, and not proved. What is proved, and under which further conditions, is set out below.

| Path | Content |
| --- | --- |
| `PerpUpG0003/Wrapper/Layout.lean` | Error codes, offsets, address tags |
| `PerpUpG0003/Wrapper/Support.lean` | Account list, seeds, funding rule |
| `PerpUpG0003/Wrapper/Create.lean` | Addresses and creation of the ten accounts of a graduation |
| `PerpUpG0003/Wrapper/Calls.lean` | Calls to Curve, Core, Adapter, Matcher and Token |
| `PerpUpG0003/Wrapper/Graduate.lean` | `GraduateV1` |
| `PerpUpG0003/Wrapper/LpLayout.lean` | Offsets of request, lot and epoch end, further pool fields, error codes of the LP lifecycle |
| `PerpUpG0003/Wrapper/LpMath.lean` | Deposit, redemption, locked cohort and fee split as pure functions |
| `PerpUpG0003/Wrapper/LpRules.lean` | Decisions that depend on market state and time: execution, cancellation, settlement |
| `PerpUpG0003/Wrapper/LpSupport.lean` | Permitted aliases, pool, token accounts, counters, payments from escrows, closures |
| `PerpUpG0003/Wrapper/LpRecords.lean` | Requests, lots and epoch ends: addresses, creation, validation |
| `PerpUpG0003/Wrapper/LpRequest.lean` | `RequestDeposit` (12), `RequestRedeem` (16) |
| `PerpUpG0003/Wrapper/LpCollect.lean` | `CollectRequest` (23), `CollectLocked` (14) |
| `PerpUpG0003/Wrapper/LpCalls.lean` | Calls to Core and Token, signed by the pool |
| `PerpUpG0003/Wrapper/LpMarket.lean` | Evidence, valuation precondition, terminal markets, pool values |
| `PerpUpG0003/Wrapper/LpFees.lean` | Fee settlement F1 to F6, `SettleFees` (9), `ClaimFees` (10) |
| `PerpUpG0003/Wrapper/LpExecute.lean` | `ExecuteLpRequest` (21), `CancelLpRequest` (22) and the delivery step both share |
| `PerpUpG0003/Wrapper/LpSettle.lean` | `SettleLocked` (13), `RedeemResolved` (7), `RecoverOrphan` (15) |
| `PerpUpG0003/Wrapper/LpCapacity.lean` | `RefreshCapacity` (19) |
| `PerpUpG0003/Wrapper/LpAssert.lean` | `AssertPortfolio` (17) |
| `PerpUpG0003/Wrapper/Program.lean` | Entry point. A new instruction adds a runner here and leaves the others alone |
| `generate.mjs` | Writes the compiled identities and the `Identity` commitment |
| `proofs/` | `LpModel.lean`: the arithmetic and a model of the LP lifecycle. `LpDecision.lean`: the execution decision of the program itself. `decisions.json` is the decision table of section 11.3; `table.mjs` writes it as Lean for the proofs, and the LP suite of the harness takes its expected results from the same file |
| `testing/` | Test identities, a program that does nothing, a program around the LP arithmetic, and faulty Wrappers, two of them for the LP suite and one for the exits suite |

## Build and check

Needs the Lean toolchain and a built lean-svm checkout at the pins named in `build.sh`, and Node 20 or later.

```bash
./build.sh <lean-svm checkout> <output dir> draft                     # with test identities and test programs
./build.sh <lean-svm checkout> <output dir> release identities.json <Curve build dir>   # refuses test identities and another treasury owner than the Curve's
node --test
proofs/check.sh <lean-svm checkout>
../../harness/run.sh --config ../../harness/candidates/graduation.json
../../harness/run.sh --config ../../harness/candidates/lp.json
```

A build fails unless the compiler certifies the Wrapper. The faulty Wrappers are production sources with the lines of
`testing/faults.mjs` replaced; they are not certified and exist only for the harness.

## What the Wrapper does not decide

- **Bumps.** It uses the bumps it is given. Canonical addresses are the Verifier's judgement at the end of the transaction. A wrong
  bump for the reward recipient, whose account is not passed, therefore fails there (1313).
- **Evidence.** It needs a price account of the FEED that yields a capacity (1433). Whether that evidence may be used is decided by
  the Curve (age) and the Verifier.
- **Config and release accounts.** It compares them with each other and with itself (1409). That the Register owns them is checked by
  the Curve inside the handover, before anything is paid.

## Checks no case reaches

With the real Curve, Core and FEED some checks cannot fail and stay as a second line: the owner and size of the price account and
the ceiling in 1433, the buffer in 1401, and all parts of 1410 except the matcher binding. In the LP instructions this holds
for the comparisons after a call to Core or Token (1447). It also holds for the funding target of the reserved lot in `RequestRedeem`
(1448): the request's target, `base + 208 x perByte`, is computed first and is never below the lot's, `base + 104 x perByte`, so a lot
target that does not fit is never reached.

## How an LP instruction is built

- **Order.** Each instruction checks in the order of section 11.10 and calls another program only when every check of its own has
  passed. In particular every check of a counter (1448) comes before the first call that moves a token, and closures come after the last
  one, the lot before the request. Between them the order of counters and transfers is free: a failed transfer undoes everything. A
  comparison of balances (1447) stands directly after the call it judges.
- **State of the market.** `marketStatus` knows the three states of a market, a market that is gone (another owner than Core, or Core's
  closed marker) and data of Core that is none of these. The last is never read as gone: it is 1406 where an Active market is needed and
  1407 elsewhere (`knownMarket`).
- **Fees.** `settleFees` computes the reward, the returned buffer and the treasury's part before it claims anything, so a full
  `treasuryHeld` refuses before a token moves. A settlement inside another instruction is a unit of its own: the counters of
  the enclosing instruction are judged after it and before that instruction's own first transfer. A refusal then undoes the settlement
  too. `ClaimFees` pays the smaller of `treasuryHeld` and the escrow's balance.
- **Time.** The clock is read once in an instruction. Times are compared as signed numbers, slots as unsigned ones.
- **Delivery.** `owedTo`, `recordEnd` and `closeEnded` in `LpExecute.lean` are the only way a request ends. A destination that cannot
  receive leaves a receipt. An escrow frozen by the issuer fails the transfer, and with it the whole instruction.
- **Rules of time.** Outage, expiry and the age of the last update at a settlement stand in `outage`, `executesPriced`,
  `cancelCode` and `settleCode`. Nothing else decides about them.
- **Repeated accounts.** Three instructions permit a named pair of positions to hold the same account (`executeAliases`,
  `cancelAliases`, `collectAliases`). Every other repetition is refused.
- **Traced pointers.** The certifier follows an account pointer only through constant positions that every path fills.
  `collectPairedLoop` is written the way it is for that reason, and a request without a lot stands in the lot's place too.

## What is proved about the LP lifecycle

Each statement is one of four kinds, and the table says which.

- **Program**: about a function that the compiled program calls, on 64-bit words. It holds for the program as far as that function goes.
- **Words**: arithmetic on 64-bit words that names no function of the program.
- **Formula**: about the formula on natural numbers that a "Program" theorem ties to its function.
- **Model**: about the transition model of one pool in `LpModel.lean`, on natural numbers. Nothing shows that the instructions implement the
  model. For them the cases of the LP suite are the evidence.

| Theorem | Kind | Statement | Names |
| --- | --- | --- | --- |
| TH-20 | Program | The multiword quotient of a redemption is `min(x, floor(x Q T / (A E)))`, and `x` without equity | `payable_exact` |
| TH-21 | Program | Settlement in an Active market is refused while the wind-down could start and when the last update is more than 286 slots old; always in wind-down | `settle_active`, `settle_permitted` |
| TH-22 | Program | The split is the formula of 11.6; `raise` lets a counter such as `treasuryHeld` rise exactly when the sum fits 64 bits | `fee_split_exact`, `held_exact` |
| TH-22 | Words | `accrued = paid + held` survives an addition and a payment modulo 2^64, also when a total wraps | `totals_identity` |
| TH-23 | Program | Deposits: exact shares and cost, whole return when 64 bits do not suffice, the sum `E + R` included | `minted_exact`, `deposit_exact`, `cost_exact` |
| TH-23 | Program | What `redemptionReturns` lets pass keeps the limits stored in the request (`minOut`, `maxForfeit`, flags) | `executed_redemption` |
| TH-23 | Model | Changing only the lock epoch does not change the model's redemption decision. A settlement can still change the calculated payment and cause the shares to be returned | `redemption_ignores_epoch` |
| TH-23 | Program | The payment of a lot | `lot_exact` |
| TH-23 | Program | The check of a cancellation equals rows C1 to C7 of `decisions.json`; "can be shown" is the condition of `Publish` | `cancel_is_table`, `cancel_permitted`, `qualified_is_final`, `outage_exact`, `showable_as_published` |
| TH-23 | Program | `priceOrReturn`, which `ExecuteLpRequest` calls after its account checks, takes rows E1 to E5 in their order, given what the market, the clock and the evidence were read as | `decision_is_table` |
| TH-23 | Program | In an outage every round the price account can show is older than usable evidence may be | `outage_has_no_evidence` |
| TH-21 | Formula | A payment never exceeds `Q`; without `Q` nothing is paid | `payment_le_available`, `no_quote_no_payment` |
| TH-22 | Formula | The LP part does not depend on how income is partitioned | `partition_invariant` |
| TH-23 | Formula | Minting never costs more than the amount and never dilutes; the lots of a cohort share its payment to the atom | `minted_bounds`, `cost_bounds`, `lots_sum` |
| TH-23 | Formula | No state permits a cancellation and an execution at a price. That a qualified execution is a qualified cancellation, and that an outage has no usable evidence, are assumptions | `never_both` |
| TH-21 | Model | Settlement pays `floor(L E / T)` after the fees, and is refused before the sweep | `settlement_payment`, `settle_refused` |
| TH-21 | Model | A cohort outstanding when wind-down begins waits until the sweep, and then receives the same amount in every order, **as long as nobody burns shares or deposits quote into the pool's portfolio from outside** | `cohort_waits`, `cohort_payment_fixed`, `outside_steps_matter` |
| TH-21 | Model | Without `Q` an executed redemption takes nothing from the pool | `dry_redemption` |
| TH-22 | Model | `ClaimFees` pays everything held | `claim_pays_held` |
| TH-23 | Model | Counters, escrows, lots and reservations agree in every reachable state, outside steps included | `step_inv`, `run_inv`, `escrows_cover`, `reserved_iff_pending` |
| TH-23 | Model | A request ends once; its result is delivered or owed in full; a receipt can be collected in every state | `ended_once`, `delivery_complete`, `receipt_collectible` |
| TH-23 | Model | An executed redemption gives up at most `maxForfeit` | `forfeit_bounded` |

### What is proved about the instructions themselves

These theorems are about the functions that the program calls, reads and writes of accounts included. The
theorems stated with `Runs` list every call the function makes: for them, what is not listed does not happen.
`graduate_success` and `pool_address` are not of this kind.

| Theorem | Function | What it guarantees to a user |
| --- | --- | --- |
| `cancel_request` | `cancelLpRequest` | A cancelled request returns the whole asset to an account of its user, or records all of it as owed to that user. At the order, the destination's token owner is the user stored in the request |
| `cancel_eligible` | `cancelLpRequest` | A successful cancellation was signed, names the pool's own market, price account and mint reference, and passed a row of the table of 11.3 (`Permitted`) on what the accounts held and what the clock showed before the instruction |
| `cancel_whole`, `cancel_books` | `cancelLpRequest` | At most one payment, of the whole recorded amount of the request's asset (`pay` is the amount or 0). The request is finished; the pending counter of its kind falls by exactly that amount, the other one does not move, the owed counters rise by what was not paid. A redemption's lot records no shares and is closed |
| `cancel_listed` | `cancelLpRequest`, after `collectPaired` | The destination is the ninth account of the input, and at the order its token owner is the user stored in the request |
| `cancel_then_collect` | `cancelLpRequest`, then `collectRequest` | What a cancellation could not pay, the user's collection orders: one payment, the exact amount, the same asset (the quote mint, or the share mint of the cancellation), to an account of the user's |
| `cancel_once` | `cancelLpRequest` | A second cancellation fails in the resulting state |
| `collect_request` | `collectRequest` | What a finished request still owes is paid in full, only to its user, and only once. At each order the destination's token owner is the user stored in the request; for the share payment on a condition (below) |
| `settle_locked` | `settleLocked` | A successful settlement finds shares locked and no record for the current epoch, orders at most one payment of exactly `floor(L x E / T)` into the release escrow, adds it to `settledUnpaid`, unlocks the shares and moves to the next epoch. The record of the epoch is written with that amount before the payment |
| `collect_locked` | `collectLocked` | The only order is the transfer of the lot's part of the recorded payment towards the holder, never more than the pool has settled and not yet paid, and the lot's account is left without data. At the order, the destination's token owner is the holder stored in the lot |
| `collect_drawn`, `collected_once`, `closed_refused`, `reserved_refused` | `collectLocked` | The part is `floor(Q (start + lock) / T) - floor(Q start / T)` in whole numbers, from a record at this pool's address for that epoch, the unpaid counter falls by exactly it, and a collected lot, a lot without data and a lot that records no locked share are refused. A reservation is meant to record none; no theorem says that `RequestRedeem` leaves a new one so |
| `claim_fees` | `claimFees` | Fees go only to the treasury named in the program, and never more than was booked for it. At the order, the destination's token owner is the treasury's |
| `back_runs` | `giveAssetBack` | A request that cannot be executed gives the whole asset back; cancellation and execution share this function. At the payment order the destination's token owner is the key of the account passed as the user; that this is the user stored in the request is established by the two callers, `cancel_request` and the executions, not here |
| `withdraw_runs` | `withdraw` | Capital leaves a pool by at most one order, for the stated amount, never more than its capital, into the stated account |
| `move_runs`, `positioned_runs`, `reward_runs`, `shares_runs` | `moveCollateral`, `withdrawPositioned`, `claimReward`, `changeShares` | Each makes exactly one call, with exactly these accounts and this amount |
| `redeem_resolved` | `redeemResolved` | From a resolved pool the program orders, after the pool's claim and fee settlement, one burn of the shares named in the holder's instruction data out of the holder's own share account, then at most one payment, `floor(shares x E / T)` of the pool's capital, into a quote account of the signer. At the order its token owner is still the signer if account 15 differs from accounts 0, 2 and 14. It gives no other order. Under `Shields`, the data of no other account of this program that lies apart from every account of the instruction changes |
| `recover_orphan` | `recoverOrphan` | Only for a pool whose counters show no share, no locked share and no request claim when the instruction begins: the program orders, after the pool's claim and fee settlement, at most one payment of the free capital into the pool's own fee escrow, and books exactly that amount to the treasury. Anyone may call it; nobody signs |
| `through` | `executeLpRequest` | The program is its steps up to the checks of the valuation, followed by fee settlement, the reading of the pool's values and the deposit or redemption. With it, `Settles` says that the run reaches the state in which fees are settled |
| `execute_redemption` | `executeLpRequest`, for a redemption | A successful execution either orders the shares of the request back (whole) or records them as owed on the request, or, after fee settlement, orders the burn of all of them and then at most one payment: exactly `floor(x E / T)` for the part `x` of the shares that the program calculates as payable, never more than the part of all of them, never more than the capital of the pool's portfolio, to the account fixed in the request, or into the pool's deposit escrow with the request recording it as owed. At the order of a payment that goes elsewhere than that escrow, the destination's token owner is the user stored in the request, on conditions (below). If shares stay locked, the reserved lot records exactly their number and where they start, and the pool's count of locked shares rises by exactly that (conditions below). Anyone may trigger it |
| `execute_deposit` | `executeLpRequest`, for a deposit | A successful execution either orders the money of the request back (whole), at the order the destination's token owner being the user stored in the request, or records it as owed on the request, or, after fee settlement, orders `cost` of it into the pool's capital, then orders the mint of the shares, then orders the rest `n - cost` back or records it as owed. The shares are `floor(n T / (E + R))`, never fewer than the request's `minOut`, at the values the program reads in this run after fee settlement; no credit to any account is proved. Anyone may trigger it |
| `deposit_no_dilution` | `executeLpRequest`, for a deposit | A successful execution either gives no order to move the deposited money into the pool's capital and none to mint, or the value behind each share that already exists does not fall by what it orders, and it orders `floor(n S / (V + R))` shares to be minted (below). The values are those the program reads in this run after fee settlement, in the state `w` of `Settles`. A change of the market between two transactions is not covered |
| `settle_runs`, `settle_kept` | `settleFees` | Fee settlement makes at most two calls, in order: Core pays the accrued reward into the pool's fee escrow, then moves the LP part and the returned buffer from there into the pool's capital. It calls nothing else, and nothing when the market is gone. The treasury is booked exactly its part. Under `Shields`, the data of no request, lot or other account of this program that lies apart from the accounts of the orders changes |
| `graduate_success`, `pool_address` | `graduate` | In a successful graduation account 1 has the key of the pool's address. One run leads from the start to the end: after the Curve's handover the two source accounts hold exactly the curve's reserve and buffer; the seven orders of the market opening follow, each in the state the one before it left; then both accounts are empty, the portfolio's capital is the reserve, the market's buffer is the buffer and the portfolio's owner is the key of account 1 (below) |
| `create_runs` | `createRecord` | Creating a record account makes at most one transfer to it, of the lamports missing to the funding target and from the named payer, then allocates the stated size, then assigns the account to the program whose id stands where the instruction reads it, and calls nothing else. It assumes that no called program changes that id (`AddressesKept`, on the 32 bytes of it, which lie where accounts lie, apart from the accounts of the orders) and that the id of the system program differs from this program's |
| `request_deposit` | `requestDeposit` | A successful deposit request orders the request account and one transfer of exactly the named amount from the signer's side into the escrow, and records what was signed |
| `request_redeem_unlocked`, `request_redeem_locked` | `requestRedeem` | A successful redemption request orders the request account, with a lot also the lot account, and one transfer of exactly the named shares into the share escrow, and records what was signed; a lot records the pool, the signer and the epoch, which the lock writes again |

Assumed: the runtime's memory layout (`Input`: the accounts lie above the stack and do not overlap), where the program reads its own
address or, in `redeem_resolved`, its instruction data (`Near`: where accounts lie), free stack for an instruction (at most 4096
bytes), and that a failed transaction changes nothing. `Shields`, where a theorem names it, is assumed as well; the program's checks of
the owner of the pool, the request and the lot are what make it apply to them. That the entrypoint hands the
instructions such a layout is not proved. Which account `withdraw` is given is not part of its theorem: it has to be shown for each
instruction that calls it.

Fee settlement also assumes two runtime rules about the called programs (`Shields`, `AddressesKept`). They are hypotheses of
the theorems, and the System and classic Token programs of the pinned lean-svm are proved to obey them
([below](#the-runtime-rules-and-the-default-handler)).

### The runtime rules and the default handler

The rules about called programs are stated about a **passed** call only: one that passes the runtime's own checks of signer
seeds, privileges and places of the account infos, and whose account infos stand for accounts that are the one at `x` or lie
at least 10328 bytes from it (`Passed`, `Aside`, `tools/proofs/Steps.lean`). Of any other call nothing is assumed. Each rule
is proved for the default handler of the pinned lean-svm, which models the System and the classic Token program:

| Rule | What it says | Proved by |
| --- | --- | --- |
| `Shields` | a program other than this one changes no owner, key, length or byte in the first 4,104 bytes of data of an account that this program owns | `shields_builtin` |
| `AddressesKept` | no called program changes the key of the named accounts (also inside `DataKept`) | `addressesKept_builtin` |
| `LeftAlone` | a call of the listed orders that is not handed the account changes nothing in its header, lamports included, and in its first 4,104 bytes of data | `leftAlone_builtin` |
| `KeepsOwner` | the named calls change no token owner of the account | `keepsOwner_builtin`, `keepsOwner_placed`, `deposit_owner_builtin`, for calls that are not handed the account |
| `BurnSupply` | a `Burn` order does not raise the supply of its mint | `burnSupply_builtin` |
| `BurnOthers` | a `Burn` order changes no owner, key, length or byte in the first 4,104 bytes of data of an account that it is not handed | `burnOthers_builtin` |

Because a rule says nothing about an account that half overlaps one of a call, a conclusion about **any other account** `x`
now asks that `x` is one of the instruction's accounts or lies apart from all of them (`Beside`, `Clear`): `Redeemed.others`,
`Recovered.others`, `CohortSettled.others`, `Settled.others`, `Settled.named`, `settlement_leaves_requests`, `back_counts` and the `Spares` of the
record orders. Accounts that the runtime itself lays out meet this. The programs make no such call, and their sources are
unchanged.

That default handler does not run Core: it refuses a Core order, so no run that gives one succeeds under it. The proofs
above show that the rules can be met and that the System and Token programs meet them. For Core they stay assumptions, and stronger ones than the runtime
guarantees: they also restrict what a refused call proposes, and an account with more than 10,240 bytes of data reaches further than
the distance they use ([#27](https://github.com/ganjathang/perpup-protocol/issues/27)).

No rule covers lamports except `LeftAlone`, and `AddressesKept` says nothing about the owner or data of an account. The same
theorems take Core to be a program other than this one, and Core's account to be the pool account or one that does not overlap
it (`Apart`).

**A caller of `settleFees`** carries facts about another account of this program (request, lot) across it with `settle_kept`,
then `Kept.word`, `Kept.byte`, `Kept.name` and `Kept.owner`; facts about the pool with `Settled.held`, `Settled.carry` and
`Settled.rest`; words of the pool block with `Block.same` and `Settled.ran`; the called programs with the first part of the
postcondition of `settle_runs`, which `Shields.of` and `AddressesKept.of` take.

### Every order that moves money out

Every place in the source where the program orders tokens or capital out of a pool, one of its escrows or a receipt. The
lamports of a closed request or lot go back to its owner (`closeRequest`, `closeLot`) and are not listed; orders that only
bring money in (the transfer of a request's asset into an escrow, the claim of Core's fee reward into the fee escrow) are
not listed either.

| Instruction (source) | From, to | Who may send it | Who receives | Shown by |
| --- | --- | --- | --- | --- |
| `Graduate` (`callDeposit` 6) | the reserve receiver, created in the same instruction, to the pool's capital in Core | anyone | the pool | `graduate_success`: its place in the run and the balances around it; **open**: the order's accounts are not described (below) |
| `Graduate` (`callDeposit` 24) | the fee escrow, created in the same instruction, to the market's buffer in Core | anyone | the market's buffer | the same, **open** in the same way |
| `CollectRequest` (`payComponent`, twice) | quote and share escrow to the user's accounts | the user | the user | `collect_request` |
| `CollectLocked` (`payFromEscrow`) | release escrow to the holder's account | the holder | the holder | `collect_locked` |
| `CancelLpRequest` (`giveAssetBack`) | deposit or share escrow to the user's account | the user; anyone under the rules of the cancellation table | the user, or nobody and it stays owed | `cancel_whole`, `cancel_eligible` |
| `ExecuteLpRequest`, request given back (`giveAssetBack`) | the same | anyone | the user, or nobody and it stays owed | `execute_deposit`, `execute_redemption` |
| `ExecuteLpRequest`, deposit (`moveCollateral` 6) | deposit escrow to the pool's capital | anyone | the pool | `execute_deposit` |
| `ExecuteLpRequest`, deposit, the rest (`payAsset`) | deposit escrow to the user's account | anyone | the user, or nobody and it stays owed | `execute_deposit`: owner at the order on conditions (below) |
| `ExecuteLpRequest`, redemption (`withdraw`) | pool capital to the user's quote account or the deposit escrow | anyone | the user, or the escrow and it stays owed | `execute_redemption` |
| `RedeemResolved` (`withdraw`) | pool capital to the holder's quote account | the holder | the holder | `redeem_resolved`: owner at the order (below) |
| `SettleLocked` (`withdraw`) | pool capital to the release escrow | anyone | the pool's release escrow | `settle_locked` |
| `RecoverOrphan` (`withdraw`) | pool capital to the fee escrow | anyone | the pool's fee escrow, booked to the treasury | `recover_orphan` |
| Fee settlement (`splitReward`, `moveCollateral` 6), in `SettleFees` and before other instructions | fee escrow to the pool's capital | anyone | the pool | `settle_runs` |
| `ClaimFees` (`transferSigned`) | fee escrow to the treasury's account | anyone | the treasury | `claim_fees`, with the treasury as owner at the order |

**Graduation** (`graduate_success`, `LpGraduate.lean`). The payer, account 0, must sign and be writable, and the source asks
for no particular key. Every successful run is one chain of states: `handedOver` (the instruction up to the Curve's
handover; `graduate_split` shows that the instruction is it followed by the rest), `checkReceived`, `readEvidence`, the
seven orders of `openMarket` (`Ordered`), `checkDeposited`, `closeReceiver`, `writePool`. Where `checkReceived` passes,
the reserve receiver (8) and the fee escrow (19) hold exactly the reserve and the paid buffer of the curve record. The
second order calls `callDeposit` with the buffer, from 19 to the market, and the fifth with the reserve, from 8 to the
portfolio. After the seventh
both accounts are empty, the capital of the portfolio (15) is the reserve, the market's buffer (12) is the paid buffer,
the portfolio's owner is the key of account 1 and its matcher is account 16.

**Account 1 is the pool's address** (`pool_address`): its key, as the input has it, is the SHA-256 digest of "curv", the
curve's mint and epoch, the pool bump named in the instruction data, this program's id and "ProgramDerivedAddress".
That the bump is the canonical one is not part of this theorem and is read in the source: the Curve's handover requires
finalization in the same transaction and records the pool (`Curve/Handover.lean`, lines 153 to 180), `Finalize.lean`
(lines 71 to 87 and 382 to 388) binds and calls the Verifier, and `Verifier/Graduation.lean` (lines 25 to 78 and 128 to
155) checks the canonical addresses and the stored bumps, so a failed check reverts the transaction. Requests and lots
search their canonical bumps themselves (`LpRequest.lean`, lines 45 and 168). The
theorem assumes that the instruction data and the program's id lie where the runtime puts its input.

What this does not say: which accounts and amounts the two orders of `callDeposit` carry, since no theorem describes
them; that the program's list of accounts and the curve record are the same from one state to the next, since the calls in
between are not proved to leave them alone; and that Core carries any of the orders out.

"The user" and "the holder" are the keys stored in the request or lot. The orders are orders to Core and the Token program:
no theorem says that they are carried out. An owner key at the order says who owns the account then, not that nobody else
may spend from it: a delegate the owner approved is outside these theorems. `SettleFees` as an instruction around `settleFees` is open (below).

**What the theorems about exits say, and what they do not.** They are about the orders the program gives, on success. That the
Token program and Core carry them out, and that a failed transaction is rolled back, comes from those programs and the runtime;
no balance of a token account is proved.

`redeem_resolved` also states that the market is gone or swept, that the market and the portfolio are the pool's, that `E` is the
portfolio's capital and locked margin, and that `T` is the supply of the share mint, no share being locked. The program does not
compare the shares with `T` before the burn; it compares the supply after the burn with the supply before. With `BurnSupply`
(below) that gives `0 < T`, `shares <= T` and the exact quotient.

The holder chooses account 15. It is checked before the burn, and it is still a quote account of the signer at the payment if it
is neither account 14, the share account that is burned from, nor account 2, the share mint, nor account 0. The source does not compare these
positions; the entrypoint refuses a repeated account (`collect_distinct`, `collect_apart`).

Its assumptions, besides `Input` and the free stack:

- `Shields` for the pool account.
- `BurnSupply`: a successful `Burn` order does not raise the supply of the mint it names. `BurnOthers`: the same order
  changes no data of an account that lies apart from every account it is handed. Both are about that one call and hold for
  the built-in programs (`burnSupply_builtin`, `burnOthers_builtin`, `burn_rules_builtin`). The quote account stays the
  signer's if it is also not account 0, the signer's own record. `execute_redemption` needs the first only.
- `AddressesKept` for the holder, the share mint, the share account, the quote mint, the Token program and Core.
- `DataKept`: a called program does not change the caller's instruction data (the runtime never writes it back). The data lies
  where accounts lie, apart from every account of the instruction. The statement covers 32 bytes, of which the instruction
  uses 17; the rule about the called program in it is `AddressesKept`.
- `DistinctIds`: the deployed id of this program differs from those of the Core program and the Token program. The source
  checks which Core and Token program it calls; that neither is this program is a fact of the deployment.

`recover_orphan` assumes `Input` and the free stack, the program's own address in memory, `Shields` for the pool account,
`AddressesKept` for Core's account, and that the id of this program differs from Core's. It reads no instruction data. "No share and
no claim" means the counters that the program reads when the instruction begins: the supply of the share mint and the pool's
counters of locked shares and claims. That these counters equal the rights that are really outstanding is an invariant of the
other instructions and no part of this theorem. "Free capital" is what
`availableQuote` computes from the portfolio's capital, locked margin and margin after fee settlement (`freeCapital`). The
claims of holders that already have their own account, such as settled payments in the release escrow, are not touched: the
instruction names no release escrow.

`execute_redemption` also states that account 0 signed, which need not be the owner of the request: anyone may trigger the
redemption. That the owner signed the request, with its `minOut`, `maxForfeit`, flags and accounts, is a matter of
`RequestRedeem`, which is not part of this theorem. It states that the pool, the request and the accounts fixed in it are
the right ones and that the request was pending.

- **The run.** The instruction runs from its start into the state `q`, in which it calls `settleFees`, by the program's own
  steps (`Settles`): `executeThrough` is the program with everything after the checks of the valuation left open, `through`
  shows that it is the program, and `reached` that whatever stands for that rest is run in `q`. What is left to run there is
  the settlement, the reading of the pool's values and the redemption. `q` has the runtime of the start, has made no call
  and differs from the start below the stack in use only. So the values are the ones this run reads.
- **The values.** `T` is the supply of the share mint and the pool's locked shares, `E` the portfolio's capital and locked
  margin, `Q` what `availableQuote` computes from capital, `E` and margin, and `R` the pending profit of the eight legs
  (`profitOf`), all as read after fee settlement.
- **The shares.** `x` is what `payableShares` computes: `min(n, floor(n Q T / (A E)))` for `n` shares of the request and a
  supply `A`, and `n` when `E` is zero. It is at most `n`, also when `n` is zero, which `RequestRedeem` refuses. The other
  `n - x` shares are the locked ones. Shares are locked only if the request's flags allow it. Changing only the lock epoch
  does not change the model's redemption decision. A settlement can still change the calculated payment and cause the shares
  to be returned (`redemption_ignores_epoch`, about the model). `floor(x R / T)`, the pending profit given up, is at most
  `maxForfeit`.
- **The money.** `pay = floor(x E / T)` is at least `minOut` and at most the capital of the portfolio. That bounds the capital
  alone; that it is free capital is not stated. If it is owed, the debt stands on the request (state, owed quote), and the
  request still has its owner program and still names the same user. So does a request whose shares are recorded as owed.
  Whose account the payment order names is under "Can someone else take my money?".
  Who can collect it later, and that he can, is a matter of `CollectRequest` (`collect_request`).
- **The locked lot** (`Creates`). When `n - x` is not zero, the reserved lot at position 20 holds, after the run, `lock =
  n - x` and `start =` the pool's locked shares as read after fee settlement (the number that is part of `T`), and the pool's
  locked shares are exactly that number plus `n - x`, without wrap. `Creates` states this on the conditions that the lot is
  neither the pool nor the request, that the lot and the pool are accounts of this program and that `Shields` holds for both
  ([above](#the-runtime-rules-and-the-default-handler)).
  The other conditions on the lot follow from the program's own checks, and `execute_redemption` proves them when shares are
  locked: `reservedLot` accepts only an account of this program with the size of a lot (104 bytes), and the pool (640) and the
  request (208) have other sizes, so the three are different accounts. The entrypoint also refuses a repeated account at
  these positions (`collectPaired`, `paired_distinct`); `Creates` does not use that. That the pool is an account of this program is the
  check of `lpPool`. It is about this one run: **no theorem sums the locked lots of all runs** against the pool's counter, and that the lot's holder
  is the request's user is a matter of `RequestRedeem`.
- **Other accounts.** Nothing is said about other accounts beyond what `Shields` and separation give for the pool and the
  request.

Its assumptions are `Input`, the free stack, `Near` for the program's address, `Shields` for the pool and the request,
`AddressesKept` for the share mint, the share account of position 19, the quote mint, the Token program, Core and the
request's owner, `DistinctIds` and
`BurnSupply`, and for the locked lot the `Shields` of the lot and the pool named above. It does not state which of the two
branches is taken (`decision_is_table` is about that).

**The deposit** (`execute_deposit`). Account 0 signed, the pool and the fixed accounts are the right ones and the request
was pending. In the executed branch the instruction runs from its start into the state `q` in which it calls `settleFees`
(`Settles`, as for the redemption), and the values are read after that settlement (`Reading`).

- **The order.** Core's order to move `cost` from the pool's deposit escrow into the pool's capital, then the Token
  program's order to mint, then the order to pay the rest. A successful run has made all of them (`deposit_all_made`).
- **The shares.** `minted = floor(n T / (E + R))` with `R` the pending profit, so a depositor pays for pending profit too.
  It is not zero and at least `minOut`; `T` is positive, `T + minted` and `E + R` fit 64 bits, and `20 R <= E + R`. The
  mint order names the request's share account, which the request's user owned as usable when the program looked, or the
  pool's share escrow with all of them recorded as owed on the request.
- **Rounding.** `cost = ceil(minted (E + R) / T)`, with `0 < cost <= n`. Both roundings are against the depositor and both
  are small: `minted` is less than one share below `n T / (E + R)`, and `cost` less than one quote atom above
  `minted (E + R) / T`. For the rest `n - cost` the program orders a payment to the request's quote account if the user
  owned it as usable, or it orders none for it and records it as owed.
- **The comparisons** (1447, `Moved`), made in the states that the two calls left: the escrow's balance fell by `cost`, the
  capital rose by `cost`, the share supply rose by `minted`, all in 64-bit arithmetic. For the supply this is the integer
  sum. The program does not compare the order of the two balances: the escrow's difference is an integer difference if it
  held at least `cost` before, the capital's if the old capital plus `cost` fits 64 bits. Neither condition is proved.
- **A request that is not executed**: the program orders `n` back or records it as owed. When the program orders the payment, the request's
  user owned the named quote account as usable when the program looked.
- **The end.** On success the request account has length zero or its state is no longer pending (`Spent`).
- **Assumed, not proved.** That Core and the Token program carry out the orders, so that the depositor really holds the
  shares and the rest; that the runtime takes back a failed run; and that the destination of the rest
  and of the shares is still the user's usable account at the order, the program having looked before its first order. The comparisons read the escrow, the portfolio
  and the mint, not the destination.

Its assumptions are those of `execute_redemption` without `BurnSupply`: `Input`, the free stack, `Near`, `Shields` for the
pool and the request, `AddressesKept` and `DistinctIds`. No fact about the mint or transfer order of the Token program is used.
The proof finds enough of the 4096 bytes of stack only because a deposit has no lot to check.

**Can new deposits shrink my share?** (`deposit_no_dilution`, predicate `Undiluted`). Four numbers, all read in the
state `w` that `Settles` names after fee settlement: `V`, what Core's portfolio account of the pool reports, capital plus locked margin; `R`, the pending
profit of its eight legs; `S`, the supply of the share mint plus the pool's locked shares (there are no other shares, and
none are virtual); `n`, the money of the request. A successful execution that moves money into the pool mints
`minted = floor(n S / (V + R))` shares and moves `cost` with `B (S + minted) <= (B + cost) S` for every `B` up to `V + R`,
in whole numbers: the value per existing share does not fall, with the pending profit counted or not. On the accounts
themselves: with `V' = ` the capital read after Core's move plus the locked margin read before, and `S' = ` the supply read
after the mint plus the locked shares read before, `V S' <= V' S`, on the condition that the capital plus `cost` fits 64 bits,
which the program does not check. The program does not read the locked margin or the locked shares a second time.

**What this does not say.** The
minted shares are an order to the Token program and may go into the lock escrow instead of the depositor's account. The
share of the pool that an existing holder owns in percent does fall when others put money in. `V` is what Core reported; that it is what the position is worth is Core's matter. A
market move between two transactions, between the request and its execution included, is not covered and can raise or lower
a share. Fee settlement before the values are read is not part of the comparison, nor is
fee income that a payment back may still move into the capital. `R` is what `profitOf` computes. A redemption
is a different statement. The assumptions are those of `execute_deposit`; they say nothing about
Core and the Token program carrying out their orders. `stored` rests on the comparisons the program makes afterwards (`Moved`).

**Can someone else take my money?** (predicates `paidTo`, `PaysUser`). The program compares the token owner of a
destination with a stored key before its first order. The theorems below carry that to the order of the payment itself:
the order is given with a memory in which the 32 bytes of the destination's owner field (`ownerIn`) are that key.

| Payment | The destination must be owned by | Shown at the order by | Condition |
| --- | --- | --- | --- |
| The quote of a finished request | the user stored in the request (`Req.user`), who signed | `collect_request` | none |
| The shares of a finished request | the same | `collect_request` | if quote is paid first: `KeepsOwner` of the quote transfer, in calls that name their accounts by the input's keys; `collect_request_owner` asks instead `KeepsOwner` of calls that are not handed account 6, and that accounts 1, 3, 5 and 7 are not account 6 |
| The part of a locked lot | the holder stored in the lot (`Lot.holder`), who signed | `collect_locked` | none |
| The asset of a request that is cancelled | the user stored in the request | `cancel_request` | none |
| The asset of a request that an execution gives back | the same | `execute_redemption`, `execute_deposit` | none |
| The rest of an executed deposit | the same | `execute_deposit` | `KeepsOwner` of the move and of the mint (assumed, below) |
| The minted shares, where the request's share account receives them | the same, at the mint order | `execute_deposit` | `KeepsOwner` of the move (assumed, below) |
| The payment of a resolved pool | the holder who signed | `redeem_resolved` | account 15 is neither 14 nor 2 (`redeem_resolved_apart`); account 15 is not account 0; `BurnOthers` |
| The fees of the treasury | the treasury named in the program | `claim_fees` | none |
| The payment of a redemption to the quote account | the user stored in the request | `execute_redemption_owner` | `UniqueKeys`, `Upward`, `KeepsOwner` of calls that are not handed account 16; where shares stay locked, `Shields` for the reserved lot |

A redemption whose quote account the user did not own as usable is paid into the pool's deposit escrow, with the request
recording it as owed; the last row is about every other destination. A deposit whose share account the user did not own as
usable has the shares minted into the pool's share escrow instead (account 19, the escrow named in the pool), with all of
them recorded on the request as owed to the user (`Minted`).

`KeepsOwner` is a **hypothesis about the called program**, never an axiom: a passed call of the order named changes none of
the 32 bytes of the owner field of the account named. The built-in programs obey it for every call that is not handed the
account:

- `collect_request_owner` and `execute_redemption_owner` ask it only of such calls (`Unhanded`), so
  `keepsOwner_builtin` discharges it outright.
- The deposit asks it of its move and of its mint. `deposit_owner_builtin` discharges both when the move names neither the
  user's share account nor the account that gets the rest, and the mint does not name the latter: plain facts about the
  instruction's accounts.
- `placed_unhanded` and `asks_unhanded` show that a call is not handed the account, and `keeps_shares` applies this to the
  orders that move shares. `keys_distinct` gives from `UniqueKeys`, that two entries of the input that are not marked
  as repeats have different keys, that accounts which `collectPaired` keeps in different places have different keys.

An account that a call names as writable gets no preservation from these rules. That its token owner stays the same there
rests on the Token program's rule that only the owner, or the authority it names, changes it; no theorem here states or
uses that rule.

`CollectRequest`: the user's share account (position 6) is neither the quote escrow (3) nor the user's quote account (5)
(`collect_request_apart`); the only account it may be is the share mint (8), which the source accepts only when no share
is owed, and then no share payment is ordered. Otherwise `collect_request` requires it to hold the user as token owner.
`collect_request_owner` states both orders with the user as owner at the order, under `KeepsOwner` of calls that are not
handed account 6 and four inequalities of account positions. `ExecuteLpRequest`: the only pair let through
is 15 and 0 (`execute_apart`), so the destination of a payment (16) is neither the share escrow (19) nor the share mint
(2). For redemption, `execute_redemption_owner` joins successful account collection to the payment order. They assume `Upward`: the walk over the serialized accounts goes upwards and
stays where the runtime puts accounts. `keepsOwner_builtin`, `uniqueKeys_of_repeats` and `upward_of_repeats` show that the
assumptions can be met.

What this does not say. That the Token program carries out the transfer; that the destination is at the order still a token
account of the expected mint, or initialised (only the owner field is stated); and nothing about an order that is not in the
table.

**Who may cancel, and when.** The request stays the user's to take back, but not at every moment. `cancel_eligible` states
that a successful `cancelLpRequest` passed one of these rows (rows C1 to C7 of INTERFACE.md 11.3; `Permitted`,
`cancel_permitted`). "Nobody" means that the instruction fails.

| Market and request | Who may cancel |
| --- | --- |
| Market in wind-down or resolved, or closed | the owner |
| Active, no qualifying round, age below 286 slots | nobody |
| Active, no qualifying round, age 286 to 3,428 | the owner, unless the price limit is armed |
| Active, no qualifying round, age 3,429 or more | anyone |
| Active, a qualifying round | the owner only, after a publication outage (age 3,429 or more) or from age 411,429 |

The market, the qualifying round, the outage, the armed limit and the age are those of the accounts and the clock of the
transaction (`statusOf`, `qCancel`, `outageAt`, `armedAt`, `ageNow`), written from the state before the instruction. The
theorem says that a success satisfies a row, not that every request satisfying one succeeds.

Where the money goes is `cancel_whole`: the user picks any usable account of their own; anyone else can only name the
account recorded in the request; what that account cannot take stays owed to the user.

**When can you not cancel?**

- **A price qualifies (the normal case).** While the market is active and a price qualifies, only you can cancel, after
  3,429 slots without an accepted, adopted or candidate round (earliest request age 3,430), or from age 411,429, about
  24.8 hours on Mainnet or 27.3 on Devnet. 3,429 slots are about 12.4 minutes on Mainnet and 13.7 on Devnet. This
  bounds when you may cancel, not when you are paid.
- **No newer price yet.** For the first 286 slots (about one minute) nobody can cancel. Up to age 3,428 the owner cannot
  either while the price limit is armed.
- **Someone else executed it first.** Execution is open to anyone. An executed request is no longer pending.
- **Accounts.** The owner has to name a usable token account of their own. A frozen escrow blocks the payment out of it.

The owner is not held back in a market that is winding down, resolved or closed. The slot times are those of INTERFACE.md
section 0; they are not proved.

**What the cancellation theorems assume.** The entry conditions `Input`, `Near` for the program id and 2048 bytes of
free stack; `Entry`, that with 11 accounts the request is named again in the lot's place, as `runCancelLpRequest` does;
`Shields` for the pool and `DistinctIds`, for the counters. `cancel_listed` assumes `Upward`. `cancel_then_collect`
assumes that in the later state the request named has the same key, the same user and the same owed amounts, and that
the pool still names the same share mint; address and lamports are free. That Solana and its Token program carry out the
orders is trusted. `cancel_eligible` and `cancel_once` need no runtime rule about called programs.

`assumptions_met` shows that the entry conditions and the runtime rule can hold together. It has no witness for `Upward`
together with the collection of the accounts, and no successful run is constructed in Lean.

**The deposit request** (`request_deposit`). On success account 0 signed, the pool is one of this program, the market,
the deposit escrow and the share mint are the pool's, the mints and the programs are the named ones, the market is Core's
and active, the user's quote and share accounts are token accounts of the two mints that the user owns (the share account
undelegated, with no close authority), the address of the request was empty, and the pool's pending deposits rise by the
amount without overflow. The orders are those that create the request account and then one transfer of exactly the amount
from the account at position 5 to the deposit escrow on the signature of account 0. The record holds the nonce, the pool,
account 0, the two token accounts, the amount and `minOut` as signed or named. It does not state the request's state,
owed amounts, slot or time.

Its assumptions are `Input`, the free stack, `Near` for the instruction data, `DataKept` for the data and for the program
id, `Shields` for the pool, `AddressesKept` for the accounts it names again, `DistinctIds`, and that the program id is not the
system program's. The orders are assumed to be given, not carried out. 

**The redemption request without a lot** (`request_redeem_unlocked`, flag `NoLock` in byte 17 of the data). On success
account 0 signed, the pool is one of this program, the market, the share escrow and the share mint are the pool's, the
programs are the named ones, the market is Core's and active, the number of shares is not zero, the share account is the
user's token account of the share mint (undelegated, no close authority), the quote account is the user's token account of
the quote mint, the address of the request was empty, and the pool's pending redeem shares rise by that number without
overflow. The orders are those that create the request account, with the funding target `rentBase + rentPerByte * 208`,
and then one transfer of exactly the shares from the account at position 5 to the share escrow on the signature of account
0. The record holds the kind, the flags, the nonce, the lot number, the pool, account 0, the two token accounts, the
shares, `minOut` and `maxForfeit`. It does not state the request's state, owed amounts, slot or time. The assumptions are
those of the deposit request.

**The redemption request with a lot** (`request_redeem_locked`, flag `NoLock` clear). On success the checks and the
request record are those of the request without a lot; the account at position 10 held nothing before; the orders create
the request account, then that account, then move the shares; and that account carries the record of the pool, the signer,
the current lock epoch (provisional: the lock writes it again), the lot number and the request's nonce. The share count of the lot (`lock`) is not written here:
the theorem does not state that it is zero. That rests on the allocation by the system program, which is
a called program here, so `reserved_refused` applies to a new reservation only if the account was zero when it was
allocated. The funding target of the lot is
`base + 104 x perByte`, from the lamports the account at position 10 held.

The lot is written **before** the transfer of the shares, so what is said about it needs one more assumption,
`LeftAlone`: the passed calls of the listed orders that are not handed the account change none of its bytes, lamports
included. The built-in programs obey it (`leftAlone_builtin`). The theorem asks that positions 0, 3 and 7 are not position
10, stated on the account addresses. `LeftAlone` is assumed for the account at
position 10 and only for the orders that create the request account and for the transfer; none of them names it (the
transfer names the share account, the share mint, the escrow and the signer). That the lot's address differs from those
accounts is not proved from the hashes: the theorem also assumes that position 10 is not the request account
(`two`; the two addresses are derived with different seeds), and that the instruction data does not overlap position 10.
Its other assumptions are those of the request without a lot.

**Settling the locked shares** (`settle_locked`; what follows is about one successful run). Any signer may call `SettleLocked`; it pays the rent of the record and
nothing about it is compared with the pool or a request. The pool, its bindings, the release escrow that the pool records
and the system program are checked. On success shares were locked and the address of the current epoch's record held
nothing; the only orders are the claim of the pool, fee settlement, those that create the record, and at most one payment
of pool capital into the release escrow, of `floor(L x E / T)` in whole numbers: `L` the locked shares, `E` the capital
and the locked margin of the pool's portfolio and `T` the supply of the share mint and `L`, all as read after fee
settlement; neither sum wraps and `T` is positive. That amount is at most the portfolio's capital and at most what
`availableQuote` calls free, and `floor(L x R / T)` for the pending profit `R` is zero. The record holds the
epoch, the locked shares and that payment; the pool's `settledUnpaid` rises by exactly it, `lockedShares` becomes zero and
`lockEpoch` rises by one. No account of a holder is paid: that is `CollectLocked` (`collect_locked`), where the holder
signs and names any quote account that the holder controls, not one recorded earlier. A run succeeds only while shares are
locked and the address of the current epoch's record holds nothing, and it leaves no share locked and the next epoch
current. That an epoch is never settled a second time later on is not proved: it needs that no later instruction sets
`lockEpoch` back. The states of the run are fixed (`SettleRun`): each is the one the step before it ends in, the values
are read in `w`, and the payment is ordered in `q`, right after the record is written. The record is stated in `q`. It
is also the same after the payment if this program owns the record account when the payment is ordered and `Shields`
holds for it; that the system program carried out the order to assign it is not proved, so neither is that condition. That the
record can be created at all uses `system`, the key of the system program being all zero and not this program's.
Its other assumptions are those of the redemption request, with `AddressesKept` for positions 0 to 4, 10 to 12 and 14 to 16.

**Collecting a locked lot** (`collect_drawn`). On success the signer is the holder named in the lot, the pool, the lot and
the record at account 3 belong to this program, the lot names the pool and the signer, the record holds the lot's epoch and
stands at this pool's address for that epoch (`AtEpochAddress`: the canonical program address of the record's seed mark, the
key of the pool and the epoch number), the release escrow is the one the pool records,
the destination is a quote account of the signer, `0 < lock` and `start + lock <= T`. The only order is the transfer of
`due = floor(Q (start + lock) / T) - floor(Q start / T)` out of the release escrow, `Q` and `T` being the payment and the
locked shares that the record holds; no order when `due` is zero. At the end `settledUnpaid` has fallen by exactly `due`,
and the lot's account has no data and its first word, the mark of a lot, is zero. It assumes `Input`, the free stack,
`Near` for the program's address, `Shields` for the pool and `DistinctIds` (the program is not the Token program).

`closed_refused`: no `collectLocked` succeeds while the account at position 2 has another size than a lot's.
`collected_once` puts the two together: after a successful collection, none succeeds for this lot in any state in which
its account still has the size that the collection left, whoever signs and whatever is passed. **Not proved:** that no
later instruction gives the same address data again, and that the Token program carries out the transfer. Nothing here
says that `T` or `Q` in the record are right. That `settle_locked` wrote the record is **not proved**: the theorem says where
the record stands and what it holds, not which instruction put it there (`settle_locked` says what that one writes). How the lots' `start` and
`lock` divide `T` is a matter of the redemptions that write them: each successful one writes a range that begins at the
pool's count and raises the count by the range's length (`execute_redemption`, under its conditions). That these ranges do
not overlap over a history of one pool is proved only under the assumptions of "One pool over a history" below; no theorem
states it for executions without them (`lots_sum` is about the formula).

**Not proved yet. The sum of all locked lots over successive runs, without the assumptions of "One pool over a history"; the instruction `SettleFees` around `settleFees`; the entrypoint; and that the handlers implement the model below in every field. `Reads` in `LpDecision.lean` assumes the results of account
decoding.

What the model leaves out:

- That the instructions use these functions with the right account fields. The LP suite of the harness tests it.
- Every account check, address, bump, signature, call, clock and lamport.
- Evidence, valuation (1417, 1418), freshness of a deposit (1419), an outage and the age of the last update: they are given to a step as
  flags. The rules about them are proved apart, on words.
- Trading, funding and losses: one step sets the pool's values freely until the sweep.
- How the returned buffer is found (11.6). It enters as a number at the sweep.
- `RefreshCapacity`, `AssertPortfolio`, `minOut` of a terminal redemption, and the limit of 64 bits for `treasuryHeld` (1448), for which only
  the check itself is proved (`held_exact`).
- That a request with a qualifying round is ever executed. Section 19 of the specification says it may wait without a bound.

### Paid twice, and everybody paid at closure

**A closed request or lot.** `lot_wiped` and `request_wiped`: after the program closes one, all of its data bytes are zero,
it has no data and it belongs to the system program. So its address is free, and the program's creation path accepts it
again: the same user can sign a new request with the same nonce, or reserve a lot with the same number, in any epoch. What the new record holds is a claim of its own. The program writes the signed fields and, in the same
instruction, orders the named money or shares into the escrow (`request_deposit`, `request_redeem_locked`). It does **not**
write the state byte, the owed amounts or a lot's share count (`new_request_blank`, `new_lot_blank`): they are what the
allocation left. A pending request cannot be collected (`pending_uncollectable`) and a lot without a locked share cannot
either (`reserved_refused`). The one condition that is **not proved** is that the system program hands out an account
filled with zeros. That is its rule; to the proofs it is a called program.

**Where the settlement record comes from.** `collectLocked` accepts an account as the record of epoch `n` when this program
owns it, it has the size and mark of a record, holds `n` and stands at the canonical address of (record mark, pool, `n`).
`settlement_address` proves that the check before a settlement allows exactly one account for the record: the canonical
address of (record mark, pool, current lock epoch). `same_address` compares the two: a record that stands at its address
for the same program, pool and epoch number has the same **address** as the account that check allows. It does not say
that a settlement happened, or that `T` and `Q` are what a settlement wrote. `record_is_no_other`: the program does
not take an account of that size for a pool, a request or a lot, so none of its closing steps reaches a record.
`resettle_refused`: while the record exists, no settlement that names it succeeds. `settle_locked` also shows that a
settlement raises the lock epoch by one.

What writes these words, **read in the source and not proved as a statement about every instruction**:

| Words | Written by | Proved about that writer |
| --- | --- | --- |
| A record (epoch, `T`, `Q`) | `writeEpochEnd`, called by `settleLocked` alone, after the check that the address is empty | `settle_locked`, `resettle_refused` |
| Pool `lockEpoch` | `settleLocked` alone, plus one, refused at the largest value; zero at graduation | `settle_locked` |
| Pool `lockedShares` | `settleLocked` (to zero) and `lockShares` in a redemption (up by `lock`) | `settle_locked`, `redemption_cases` |

`redemption_cases`: For a priced redemption, if the calculated paid share count is below the requested amount, the reserved
lot records the difference in the execution epoch.

That the record was written by this program at all rests on the owner check and on the runtime's rule that only the owner
of an account changes its data. No theorem runs over every instruction of the entrypoint.

**All locked lots together.** `lock_step`: a lock writes a range that starts at the pool's count of locked shares, raises
the count by exactly its length, without wrap, and leaves the lock epoch. `lock_epoch_written`: the lot takes that epoch and
starts at that count. `settlement_leaves_requests`: a settlement changes no word of a request or a reserved lot, which are
other accounts of this program than the pool and the record, apart from the instruction's accounts, for which `Shields` is assumed. `reserved_empty`: a lot that holds shares is
never taken for a reservation again. `counted_tiles`: after any chain of such locks the ranges are adjacent and make up
the count, which the settlement records as `T`. `cohort_orders`: the amounts that the program orders for different lots
of that tiling add up, in whole numbers, to at most the recorded payment `Q`, in any order and whether or not all are
collected. `unpaid_total`: over a run of successful collections between which the counter does not change, `settledUnpaid`
falls by exactly the sum of the ordered amounts. The chains (`Counted`, `Collections`) hold for **restricted histories
only**. Each link assumes the counter equations of the step (`LockedLot`, `Collected`), not an execution of the
instruction, and assumes that nothing else changes the count or the unpaid counter between two links, so no settlement
falls between two collections. That each amount belongs to a different range is assumed (`Among`); no theorem ties a
range to a lot account or to its epoch. "One pool over a history" ties them, under the assumptions listed there.

**One pool over a history** (`proofs/LpReach.lean`, `LpStart.lean`). A `Chain` is what one pool holds: the three words
of its pool account, and its lot and record accounts by public key. A `Step` takes one `Chain` to the next, and
`Reached` chains any number of them for the same pool key, in any order and across epochs. A step is a successful
`settleLocked`, `collectLocked` or redemption by `executeLpRequest`, under the conditions of its handler theorem, or a
step that satisfies `Frame`. `reached_follows` shows that the invariant of an abstract ledger holds after every such
history, with the ledger agreeing with the accounts (`Follows`). The history is one of these accounts, **not of the
entrypoint**, and it rests on the assumptions below.

Assumed, not proved:

- **`Frame`**: every other instruction leaves the pool's three words and every record, and neither changes, removes nor
  adds a lot that holds shares. The same is assumed of a redemption that locks nothing. `unlocking_redemption` shows
  that such a redemption is a return, or that the calculated paid share count is the whole request. The list below says what this was checked against.
- **An execution is given what the pool holds** (`PoolIn`, `LotIn`, `RecordIn`): the pool account, the collected or
  reserved lot and the record account have, when the instruction begins, what the `Chain` has under their keys.
- **An execution's effect is what the step takes from it**: the pool's words, the lot and, for a settlement, the record.
  `record_of_settlement` proves that the settlement writes these record words; that the account still holds them when
  the instruction ends needs two more conditions, stated there. That no execution writes another lot or record of the
  pool is assumed.
- **A settlement's record address is not one under which the pool already holds a record that is empty**
  (`RecordTaken`): a key with a record has data.
- **The start** (`Started`): the graduation verifier's check of the pool record passed on the pool account, and the pool
  has no record and no lot with shares yet. `checked_words` proves that this check accepts only zero locked shares, lock
  epoch zero and nothing unpaid. That graduation runs the check on this account is not proved here.
- What the handler theorems assume of the runtime, of Token and of Core.

The instructions covered by `Frame` alone, **checked by reading the source, with no theorem that they keep it**
(`Program.lean:154`). Only `LpSettle.lean:55-98`, `LpExecute.lean:121-124` and `LpCollect.lean:128` write the three
words; only `writeEpochEnd` writes a record.

| Instruction | Source | Lots |
| --- | --- | --- |
| `Identity`, `AssertPortfolio`, `RefreshCapacity` | `Program.lean:28`, `LpAssert.lean:62`, `LpCapacity.lean:113` | none written |
| `RequestDeposit` | `LpRequest.lean:122` | none written |
| `RequestRedeem` | `LpRequest.lean:218`, `:184` | creates a reservation, without shares |
| `ExecuteLpRequest`: deposit, return, redemption without a lock | `LpExecute.lean:196` | closes only a reservation, without shares (`:58-63`, `LpRecords.lean:96-100`) |
| `CancelLpRequest` | `LpExecute.lean:292` | the same |
| `CollectRequest` | `LpCollect.lean:43` | closes a request only |
| `RedeemResolved`, `RecoverOrphan` | `LpSettle.lean:126`, `:153` | none written |
| `SettleFees`, `ClaimFees` | `LpFees.lean:87`, `:122` | none written; fee fields only |

`Graduate` creates a new pool and leaves the three words as allocated (`Graduate.lean:98`).

What follows for every `Reached` history from a `Started` pool, under these assumptions:

- `accepted_written`: every record that the pool holds comes from a settlement of its epoch in this history, with
  exactly `T` locked, setting aside `Q`. `record_unchanged`: it never changes.
- `lots_apart`: the ranges of one epoch do not overlap. `Inv.once`: no two lots, open or collected, have the same epoch
  and start, so each creation of a lot is collected at most once.
- `collected_le`: the collections of an epoch order at most its `Q`. `unpaid_is`: `settledUnpaid` is what the settled
  epochs have not yet ordered out. `holders_covered`: it covers all the uncollected lots of settled epochs together.

**Can the same share be paid out twice?** For a locked lot: not while its account stays closed (`collected_once`); a
record created again at a freed address is a new request or reservation with its own money or shares, on the condition
of a zeroed allocation; a lot that holds shares is not taken for a reservation; a settlement that names an existing
record fails. Over a history of one pool, **under the assumptions above**, no range is collected twice and an epoch
orders at most what was set aside for it. Without them this is **not proved**: no theorem covers every instruction of
the program, and that the Token program carries out the orders is assumed.

**Does everybody get paid when a market closes?** As far as this is proved:

- Locked shares come first. `redeemResolved` requires that none is locked, so their epoch has to be settled, which anyone
  may ask for (`settle_locked`; in a closed market the market has to be swept). The money then lies in the release escrow.
- Every uncollected lot of a settled epoch stays covered by the pool's unpaid counter after any history, all of them
  together (`holders_covered`, under the assumptions of "One pool over a history"). The holder has to sign and name a usable account.
- `last_holder`: if the burned shares are all the pool's shares, the amount **calculated** for the payment is the whole
  of `E`, and the supply of the share mint right after the burn is zero. It says nothing about what the holder receives or
  about the supply later.
- A finished request that still owes something is collected with `collect_request`.

Conditions, none of them removed by a proof: no theorem says that a settlement or a redemption **succeeds**; Core has to
pay and release the capital, and the Token program has to carry out the transfers and the burn; somebody may burn shares
or deposit quote into the pool's portfolio from outside, which changes what the others are paid; a settlement waits while
pending profit does not round to zero or the payment is not free; and the holder has to act. Nothing here says that a
market with no more activity pays anyone by itself.
