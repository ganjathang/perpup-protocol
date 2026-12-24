<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Register

The Register keeps the configuration, the releases, the mint slots and the market records of Generation 3. The rules are in
`../../spec/INTERFACE.md`, sections 0, 5.1, 6, 6.1, 6.2, 14 and 15.3. This page says where things are and how to check them.

| Path | Content |
| --- | --- |
| `PerpUpG0003/Register/Layout.lean` | Sizes, offsets, magics, limits, error codes |
| `PerpUpG0003/Register/Support.lean` | Account list, clock, addresses, account creation, read-only calls |
| `PerpUpG0003/Register/Governance.lean` | `Initialize`, `SetParams` and the operator handover |
| `PerpUpG0003/Register/Release.lean` | `ProposeRelease` with the program digests and the manifest, `ActivateRelease`, `CancelRelease` |
| `PerpUpG0003/Register/Market.lean` | `ReserveCurve`, `CommitGraduation`, `MarkResolved` and the recommendation |
| `PerpUpG0003/Register/Program.lean` | Entry point |
| `generate.mjs` | Writes the identities compiled into the program |
| `testing/` | Test programs in place of the Curve, the Verifier and the Wrapper, and an independent manifest vector |
| `proofs/` | Transition model, its theorems, the theorems about `reserveCurve` and `commitGraduation`, and their check |

## Build and check

Needs the Lean toolchain and a built lean-svm checkout at the pins named in `build.sh`, and Node 20 or later. Build output stays
outside the repository.

```bash
./build.sh <lean-svm checkout> <output dir> draft                     # with test identities and test programs
./build.sh <lean-svm checkout> <output dir> release identities.json   # refuses test identities
proofs/check.sh <lean-svm checkout>                                   # Lean only
node --test
python3 -m unittest discover -s ../tools                              # tests of the proof check
```

`identities.json` for a release names `genesisHash`, `bootstrapKey`, `curveProgram`, `quoteMint` and `noticeMinSeconds`, the smallest
notice the platform can be initialised with. On Mainnet it is above zero.

A build fails unless the compiler certifies every program. The executed cases are in `../../harness`:

```bash
../../harness/run.sh --config ../../harness/candidates/register.json
```

## Theorems

`proofs/RegisterModel.lean` states them about a model of the instructions. For `ReserveCurve` and `CommitGraduation` the model
is connected to the program's functions (next section); for every other instruction no theorem connects the two, and nothing is
proved about the compiled binary. The model accepts more than the program does. Its header lists every condition it leaves out,
per instruction: above all funding, account validation, the program and manifest checks of a proposal, `SetParams`, the answers
of Verifier and Wrapper, and the limits of 64-bit time.

| Obligation | Theorems | In plain words |
| --- | --- | --- |
| TH-1 | `th1_slot_names_funding_curve`, `th1_one_curve_holds_the_slot` | The slot of a mint names at most one curve; any other curve that still funds has an earlier epoch and was overtaken |
| TH-2 | `th2_epochs_in_order`, `th2_only_reservations_open`, `th2_no_wraparound` | Epochs start at 0, go up by one, are never reused and end at 65,535 |
| TH-3 | `th3_consumed_only_by_graduation`, `th3_one_record`, `th3_records_only_by_graduation`, `th3_overtaken_graduation_keeps_the_slot` | A reservation ends only with the graduation of that curve, which creates exactly one market record. The graduation of an overtaken curve leaves the slot, its curve and its last market alone; `overtaken_curve_is_reachable` shows that the case exists |
| TH-6 | `th6_bindings_never_change` | Curve, release, keys, unit and graduation slot of a market record never change |
| TH-8 | `th8_previous_market_done` | A later curve needs a resolved previous market, a head newer than that market's release, or a funding curve bound to an older release |
| TH-9, Register part | `th9_activation_touches_no_market` | An activation changes no slot, market record or reservation |
| TH-10 | `th10_head_changes_only_by_activation`, `th10_destination_was_activated`, `th10_notice`, `th10_eligibility_is_fixed` | The head changes only by an activation after the notice. A graduation names a release that was activated, never a pending or cancelled one; that it is the one the curve is bound to is TH-32 of the Curve |
| TH-12 | `th12_operator_changes_only_by_acceptance`, `th12_acceptance_cancels_the_pending_release` | Only the proposed key can take over, before the expiry; the head stays, and the record of a pending release becomes cancelled |

## Theorems about `reserveCurve` and `commitGraduation`

These theorems concern the program's `Market.lean` handlers instantiated with draft identities, for successful runs satisfying
the assumptions below. Failed runs, release-specific instantiations and compiled binaries are outside their scope. A bump is
canonical if it is the one the address search of the Lean runtime semantics (`tryFindPda`) returns for the seeds.

| Theorem | File in `proofs/` | What a successful run does |
| --- | --- | --- |
| `reserveCurve_writes` | `RegisterHandlers.lean` | Lists what was checked. The slot receives the signing curve's key, the supplied epoch and the canonical bump of the market record. A new slot also receives its magic, its mint and its own canonical bump. A creation may change the headers of the new account and its payer, without guarantees about the values, and may zero data of the new account. All other memory at or above the initial stack pointer is unchanged |
| `commitGraduation_writes` | `RegisterCommit.lean` | Lists what was checked. Account 5 initially has zero data length and System ownership. It receives the fields specified by `Written`; a resolved flag that was zero stays zero. The slot counter increases by one. A holder graduation clears funding, records the market and release sequence, and copies the stored bump to the record. An overtaken graduation gives the record the canonical bump and preserves the remaining slot data. The values of the creation headers are unspecified |
| `reserveCurve_refines`, `commitGraduation_refines` | `RegisterRefines.lean` | The run is a step of the model: `slotOf` and `marketOf` read the model's slot and market record out of the accounts, and the accounts afterwards hold what the step produces |
| `th123_reserveCurve`, `th13_commitGraduation` | `RegisterRefines.lean` | TH-1, TH-2 and TH-3 for those runs: the signing curve funds and the slot names it, epochs below it are used up and none is reopened, a graduation consumes that one reservation and creates that one record, and no other curve stops funding |
| `th2_reserveCurve_next_epoch` | `RegisterRefines.lean` | From the accounts alone, without the model: the epoch is 0 for a new slot and otherwise one more than before, at most 65,535 |

### What is assumed

- **The system program.** `SystemLeaves` speaks of the calls these handlers make: Transfer, Allocate and Assign, with the
  accounts laid out as `SystemCall` says. Such a call changes only the owner, lamports and data length of the new account, the
  lamports of the payer and the lengths in the call's account list, and may zero data of the new account.
  `systemLeaves_builtin` proves this for the built-in system program of the Lean runtime semantics (`defaultCpiHandler`). That
  the system program of a cluster behaves the same is assumed.
- **The input.** `Given`: at least 6 (`reserveCurve`) or 7 accounts in the account region, each two the same or apart, the
  instruction data and the program id outside them, the account list below them. The entry point is not proved to call the
  handlers this way. The numerical stack pointer is at least 8,192, preventing underflow in the stack calculations used by
  these proofs. In `reserveCurve` the signing curve and the slot are two accounts.
- **The model state.** `ReserveAgrees` and `CommitAgrees`: there is a reachable state of the model that says of the head, the
  slot, the release and the market records involved what the accounts say. No theorem shows that the other instructions keep
  program and model in step, so TH-1 to TH-3 hold for a run only under this.
- **Addresses.** `Names`: the address of a curve stands for one mint and epoch, the address of a market for one epoch. The
  program checks addresses with a hash; nothing about the hash is used. Keys of curves and markets are not zero.
- **Config and new accounts.** A config with a head key has a head version above 0, and the data of an account that does not
  exist reads as zero.

No theorem establishes successful execution, the correctness of account-creation arguments or resulting headers, or the
identity and separation of unrelated logical accounts. Memory preservation holds outside the specified write ranges at or
above the initial stack pointer.

`proofs/RegisterChecks.lean` proves that the assumptions about input, system program and model state can be met together, for
a first reservation and for the graduation of the curve that holds a slot. Its `#guard` lines run the two handlers on those
states, with draft identities and the built-in system program, and both succeed: tests by evaluation, not proofs. The simulator
cases in `../../harness/tests/register` (`reservation.rs`, `graduation.rs`, `overtaken.rs`, `funding.rs`) execute successful
runs of the built program.

## Traps

- **An account left with 0 lamports disappears and is not refused for rent.** `fundAddress` therefore refuses a creation that would
  leave none (1277). Without this check a slot could vanish and its mint could start a second curve at epoch 0.
- **The rent-exempt minimum differs between clusters.** The program reads no rent sysvar; clients ask the cluster for `fund`.
