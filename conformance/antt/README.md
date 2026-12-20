<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Launch AnTT fixture pilots

## Curve-first-1 Reopen

These modules passed the pinned AnTT checker on 19 December 2026; see the result and scope below. The Node tests verify the generated literals against the original JSON fixtures. They do not typecheck the AnTT terms or evaluate the proofs.

From the repository root:

```sh
node conformance/tools/export-antt.mjs
node conformance/tools/export-antt.mjs \
  conformance/fixtures/curve-first-1/launch.reopen.success-at-600-seconds.json
```

The default command writes [ReopenSuccess.antt](ReopenSuccess.antt) and [ReopenRefusal.antt](ReopenRefusal.antt). A single input writes to stdout or to the optional output path. Each module defines the concrete pre-state database, one instruction, an explicit Clock Unix timestamp, the expected curve and fee payer records, and `refl` checks of the result and both final records. In the refusal case the expected result is `err 909` and the curve record is the original pre-state. All account bytes, owners and lamports come from the JSON rather than the model. The key encoding is the same 32-byte little-endian natural used by svm-antt.

[ReopenModel.antt](ReopenModel.antt) computes the result for this fixture subset. The exporter admits a single legacy Reopen instruction against a valid writable curve, a distinct funded System fee payer, a representable deadline and exact post-state assertions. The model evaluates the frozen-phase and 600-second checks and writes the three Reopen fields. It charges one signature fee on both paths and uses svm-antt's outcome function for writable commit or rollback. The separate Unix timestamp argument is needed because `svm.Account.Ix` contains only the Clock slot. This subset leaves dispatch and account-validation errors, other instructions, and other runtime behavior to a broader model.

To check the modules with the upstream toolchain, put all three files in the source directory of an AnTT project named `perpup`. Configure its native `nat` extension, mount the checker library as `std` and `native`, and mount svm-antt at the revision in [UPSTREAM-FIXTURES.md](../UPSTREAM-FIXTURES.md) as `svm`. Run `antt check --no-cache src` from that project. This checks the concrete model results. Executable replay is covered by the Rust runner.

## Generation 1 B2 collection

[CollectModel.antt](CollectModel.antt) models the final step of locked
redemption. It reads the lot and the settled epoch, accepts one holder
collection and computes the exact quote due from the two interval endpoints.
The transfer reuses svm-antt's classic SPL Token `TransferChecked` model.
The transaction uses the existing fee and rollback model.

[CollectFixtures.antt](CollectFixtures.antt) contains eight generated cases.
The four success cases pay 0, 2, 1 and 3 atoms. The four refusals cover a
collected lot (930), the wrong recorded holder (901), the wrong epoch (929)
and an interval outside its settled share supply (904). Every case asserts
the result and all seven post-state data accounts, including the fee payer,
the lot's consumption byte and both token balances. The largest case uses
u64 fields whose endpoint products exceed 64 bits.

The exporter admits a single legacy `CollectLocked` with its exact account
order, one holder fee payer, canonical fixture PDAs, typed layouts and
initialized classic SPL Token accounts. It checks full expected account
records against a byte-based calculation that splits the settlement price
into a per-share quotient and remainder. The AnTT model handles the varying
holder, collected flag, epoch and interval. The checked scope begins after
the exporter's account and PDA admission and assumes distinct keys, a fixed
one-signature fee, and the fixture's account privileges. It ends at
collection, after the epoch has already settled; positioned redemption,
epoch creation, PDA syscall execution and cross-instruction conditions
remain separate evidence.

Generate the module from the existing draft vector suite and test the byte
projection from the repository root.

```sh
node conformance/tools/g0001-collect.mjs \
  5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV \
  4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU \
  /path/to/launch.so /path/to/collect-suite
node conformance/tools/export-collect-antt.mjs \
  /path/to/collect-suite conformance/antt/CollectFixtures.antt
node --test conformance/tools/export-collect-antt.test.mjs
```

## Checker result (19 December 2026)

The local source check used Rattle checker
`3237c1496bb7566637d2bacf51c67d8c984d4e56`, its pinned Rust
`nightly-2026-08-15`, and svm-antt
`c2e6cc17554550dbc2bcf3d65459b849867623d9`.
The checker was built from unmodified public source with
`cargo build --locked --release -p antt -p antt-core` on Apple Silicon
macOS; upstream release overflow checks remained enabled. The build
took 9 minutes 52 seconds. No system installation was needed.

`antt check --no-cache src` accepted all **173 declarations**, with **zero
rejections and zero holes**, in 0.64 seconds, elaborating 51 dependency
modules. This includes both Reopen outcomes and all eight CollectLocked
cases: their `refl` equalities reduced the model result and expected account
records. Native `nat` was enabled; no project axioms were configured.
Warnings concern unused imports and redundant unfoldings. This is the
normal checker kernel, not an independent slow-kernel replay, and does not
establish equivalence with executable sBPF. The LiteSVM runner provides
separate executable evidence. This result applies to these sources and
these pinned toolchain revisions only.

The first real check exposed an exporter error: `empty` is an Account,
not a Db. All eight generated pre-states now start from the constant
function `λ k. empty` before account updates. The model, account bytes,
expected payouts and refusal codes are unchanged. The exporter regression
requires this function-valued base in every case.

To reproduce in one command (also run in CI by the `antt-check` job):

```sh
bash conformance/antt/check.sh
```

The script fetches the pinned `anthropics/rattle` (`3237c1496bb7566637d2bacf51c67d8c984d4e56`) and `aeyakovenko/svm-antt` (`c2e6cc17554550dbc2bcf3d65459b849867623d9`) commits into the exact relative layout `svm-antt`'s unmodified `antt-project.json` expects, builds `antt` when `ANTT_BIN` is not already executable, and runs `antt check --no-cache src` in a disposable project directory. Pass `RATTLE_DIR`, `SVM_ANTT_DIR`, `ANTT_BIN`, or `ANTT_WORK_DIR` to reuse local checkouts or a prebuilt checker binary.

Manual setup: build the checker at the exact revision above. Create a
project directory with the five `.antt` modules here copied into `src/`
and this `src/Lib.antt`:

```text
pub mod ReopenModel
pub mod ReopenSuccess
pub mod ReopenRefusal
pub mod CollectModel
pub mod CollectFixtures
```

Configure its `antt-project.json` (replace paths with your checkouts):

```json
{
  "name": "perpup",
  "mounts": {
    "std": "/path/to/rattle/antt/lib",
    "native": "/path/to/rattle/antt/lib/native",
    "svm": "/path/to/svm-antt"
  },
  "native-extensions": ["nat"]
}
```

The svm-antt project's own `std` and `native` mounts must also resolve to
that same checker library. Its pinned source configuration uses relative
paths; arrange those paths or adjust only its local project configuration,
keeping all `.antt` source files unchanged. Run from the new project:

```sh
/path/to/rattle/antt/target/release/antt check --no-cache src
```

## Generation 2 models

Four self-contained AnTT reference models mirror the core Generation 2 (`g0002`)
invariants and constants from `protocol/generations/g0002/spec/terms.json`:

- [G2SettlePositionedModel.antt](G2SettlePositionedModel.antt) — positioned
  `SettleLocked` (`availableQuote = min(capital, equity - 5 * I)`, zero-rounded
  pending residual check `912`, solvency gate `929`).
- [G2ForwardPricingModel.antt](G2ForwardPricingModel.antt) — forward-priced LP
  execution (`feedReady`, `932`) and anti-free-option cancellation floor
  (`150` / `1800` slots, armed circuit-breaker hold, immediate resolved cancel).
- [G2TwoHopAggregateModel.antt](G2TwoHopAggregateModel.antt) — two-hop WSOL
  conversion, `pairDigest` agreement, and the time-scaled 5% circuit breaker
  (`300` s cooldown, `900` s confirm window, `1021`).
- [G2UnderfundedResetModel.antt](G2UnderfundedResetModel.antt) — permissionless
  underfunded curve reset (`phase == 0`, `3600` s grace `909`, `< 5%` target
  `934`) and exact 0-fee holder refund conservation.

Offline structural checks run in `conformance/tools/g0002-antt-models.test.mjs`, and
pinned checker verification runs via `conformance/antt/check.sh` (covered by
`conformance/antt/check.test.mjs` and the `antt-check` CI job).

On 20 December 2026, running the pinned Rattle/AnTT checker
(`3237c1496bb7566637d2bacf51c67d8c984d4e56`, Rust `nightly-2026-08-15`,
`svm-antt` `c2e6cc17554550dbc2bcf3d65459b849867623d9`) on all nine modules
(plus generated `Lib`, 51 dependency modules elaborated, 1,181 admitted items
whose checks used trusted native computation)
admitted all **279 declarations** with **zero rejections, zero holes, zero
project axioms, and zero warnings** in the four Generation 2 modules in
**0.66 s median** across three `antt check --no-cache src` runs
(`0.66 s`, `0.66 s`, `0.71 s`). The four Generation 2 modules contain
**35 concrete `refl` checks** and **31 universally quantified theorems**
(7 + 9 + 8 + 7).

For the side-by-side empirical comparison against Lean 4.36.0, see
[DUAL-PROVER-COMPARISON.md](../../docs/DUAL-PROVER-COMPARISON.md).

```sh
bash conformance/antt/check.sh
```
