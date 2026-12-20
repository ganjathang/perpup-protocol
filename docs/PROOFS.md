<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Proofs

## Generation 1

The [offline replay](../tools/verify/replay-g1.py) checks 26 named Lean statements in [G1](../protocol/generations/g0001/) and 19 from the pinned upstream checkout.

| Source | Count | Scope |
| --- | ---: | --- |
| FeeCarry | 3 | Carry bounds, partition and conservation |
| Settlement | 9 | Settlement and redemption arithmetic assuming complete lot coverage and one collection per lot |
| PoolMathProofs | 2 | Reserve complement and payable floor |
| FeedProofs | 12 | Mean, confidence, tags and record layout |
| Upstream Core, Matcher and Adapter | 9 + 5 + 5 | Typed certified statements for the pinned upstream programs |

Use Python 3.11, Node 24, Git and Lean 4.36.0 (611c117b). Set UPSTREAM to a clean built percolator-lean checkout at the [manifest revisions](../protocol/devnet/releases/2026-12-19-g0001-devnet.json) with lean-svm in its Lake packages. Run from the repository root.

```sh
set -eu
export LEAN_SVM_DIR="$UPSTREAM/.lake/packages/lean-svm"
src=protocol/generations/g0001/sources
OUT="$(mktemp -d)"
cp protocol/devnet/releases/2026-12-19-g0001-devnet.json "$OUT/build.json"
cp "$UPSTREAM/build/percolator.so" "$OUT/core.so"
cp "$UPSTREAM/build/oracle_adapter.so" "$OUT/adapter.so"
cp "$UPSTREAM/build/oracle_amm_matcher.so" "$OUT/matcher.so"
bash "$src/launch/build-launch.sh" "$OUT/build.json" "$OUT/launch.so"
bash "$src/feed/build-feed.sh" "$UPSTREAM" "$OUT" release "$OUT/build.json"
python3.11 tools/verify/replay-g1.py "$UPSTREAM" "$OUT" --upstream
```

Replay compares all five executable digests and checks each named statement for unexpected axioms. The allowed axioms are propext, Classical.choice and Quot.sound. It trusts the compiler and cached upstream objects. These statements do not establish end-to-end execution, price integrity, exit availability or a security audit. The digest check establishes file equality only.

### Rattle / AnTT model and fixture check

Separate from the Lean 4 replay above, [`conformance/antt/`](../conformance/antt/README.md) checks nine standalone AnTT modules with Anthropic's Rattle AnTT checker (`3237c1496bb7566637d2bacf51c67d8c984d4e56`) and [`svm-antt`](https://github.com/aeyakovenko/svm-antt) (`c2e6cc17554550dbc2bcf3d65459b849867623d9`). On 20 December 2026 `antt check --no-cache src` admitted all **279 declarations** (10 modules including generated `Lib`, 51 dependency modules elaborated, 1,181 admitted items whose checks used trusted native computation) with **0 rejections, 0 holes, 0 project axioms, and 0 warnings** in the four Generation 2 models in **0.66 s median** (`0.66 s`, `0.66 s`, `0.71 s`). This covers `CollectModel.antt` + 8 Generation 1 `CollectLocked` fixtures (reusing `svm-antt`'s classic SPL Token `TransferChecked` model), `ReopenModel.antt` + 2 `Reopen` fixtures (`curve-first-1`), and four Generation 2 reference models with **35 concrete `refl` checks** and **31 universally quantified theorems** mirroring core invariants of `FeedProofs.lean`, `LaunchProofs.lean`, `Feed.lean`, `Launch.lean`, and `Pre.lean`. Reproduce with `bash conformance/antt/check.sh` (also run in CI by the `antt-check` job).

This checks standalone AnTT models over unbounded `ℕ` under the normal checker kernel — not an independent slow-kernel replay, `UInt64` overflow safety, full handler refinement, or equivalence with compiled sBPF binaries. Executable checks run separately in LiteSVM. For the side-by-side empirical comparison against Lean 4.36.0, see [DUAL-PROVER-COMPARISON.md](DUAL-PROVER-COMPARISON.md).

## Historical scope · curve-first-1

The three PerpUp programs are written in Lean 4 and carry machine-checked proofs. The four Percolator programs carry upstream's proofs, which the release build replays. This page lists what is proved, at which level, and what is not.

## Levels

| Level | A statement about | Example |
| --- | --- | --- |
| Model | A function defined in a proof file. It constrains the program only through a theorem that links it to the source | Solvency invariant over buy and sell steps |
| Source definition | A pure Lean definition in the program source, the compiler's input | The 80/20 fee split |
| Source semantics | The program's `SolanaM` code under lean-svm's semantics, for every state and every CPI handler | `handleReopen_spec` |
| Compiled | The executable | **Nothing is proved at this level** |

The lean-svm compiler is not verified. Its `--certify` mode is upstream's lowering certification, not a proof about a given executable. That the source compiles to the deployed bytes ([VERIFY.md](VERIFY.md)) and that the theorems below check are separate facts; neither implies that the deployed programs are safe.

## What the build checks

[`build.sh`](../protocol/generations/curve-first-1/build.sh) checks every proof file of the generation and fails on:

- any error or `sorry`, and any warning in the fee splitter;
- an axiom other than `propext`, `Classical.choice` and `Quot.sound`;
- a statement of the shape `∃ x, P x → Q x`;
- a proof file that is not checked and not listed as an exclusion ([`proof-coverage.mjs`](../protocol/generations/curve-first-1/proof-coverage.mjs)).

With `--verify-upstream`, which `--profile release` always sets, it replays upstream's own check at the pin: `check_orphans.py`, `check_certified_artifacts.py`, `lake build --wfail` of every Percolator module and `Percolator.Verify`, and the lean-svm regression and hygiene targets that lean-svm's default build leaves out.

| Scope | Checked |
| --- | --- |
| Percolator `Percolator.Verify` | 94 of 94 modules |
| lean-svm | 310 of 311 modules |
| PerpUp proof files | 15 of 16 |
| Launch | 555 theorems in 11 modules, generated helper lemmas included |
| Fee splitter | 55 theorems |
| FEED | 10 theorems |

Theorem counts are counts, not a coverage measure.

## Launch

Files: [`sources/launch/proofs/`](../protocol/generations/curve-first-1/sources/launch/proofs/README.md), which lists every statement with its level and witness.

**Source semantics**

- A successful Buy or Sell moves the curve's tracked fields exactly as the arithmetic model (`buyCore_spec`, `handleSell_spec`, `buy_link`, `sell_link`).
- Reopen succeeds only from Frozen with `frozenAt + 600 ≤ clock`. It sets the phase to Open, `reopened` to 1 and `frozenAt` to 0 and leaves the other fields unchanged (`handleReopen_spec`, with a kernel-checked successful run).
- Open, Graduate and Claim require their signer and phase gates. Graduate leaves the curve Graduated and cannot succeed twice.
- The entry point accepts only the listed opcode and account-count pairs.
- Claim's burn guards. The settlement theorem establishes the binding to the stored market and the conditional existence of a successful settlement computation; it does not prove the order or the effects of the settlement.

**Model**

- Fee rounding, sale outputs within the reserve, a solvency invariant over buy and sell steps, the last-holder sweep, and rounding against the claimant.

**Not proved**

- Successful runs other than Reopen; the freeze exactly at the target; that Open refuses an existing curve.
- Graduate's CPI chain, price-evidence authenticity, vault redemption value.
- Exit liveness under contention; permissionlessness as a universal statement.

A documented boundary case: if every share is burned directly through the Token program while reserve remains, the next buyer can sell the whole reserve (`roundTrip_profit_counterexample`).

## FEED

File: [`FeedProofs.lean`](../protocol/generations/curve-first-1/sources/feed/FeedProofs.lean). All ten theorems are at the source-definition level:

- the market price is the floored mean of the two venue prices and lies between them;
- the widened confidence covers both prices without overflow under the bounds Observe checks;
- record and market-feed seed tags never collide;
- the Ed25519 header words and the record and feed layouts are as Launch reads them;
- a concrete witness shows the premises are satisfiable.

**Not proved:** any property of Observe or Aggregate as executed (signer binding, monotonicity, freshness, distinct pools, canonical addresses). These are covered by the LiteSVM tests in [`feed_tests.rs`](../protocol/generations/curve-first-1/sources/feed/feed_tests.rs). The Ed25519 precompile and the Instructions sysvar are trusted. The correctness of the observed price is the publisher's responsibility ([TRUST.md](TRUST.md)).

## Fee splitter

Files in [`sources/fee-splitter/`](../protocol/generations/curve-first-1/sources/fee-splitter/): `FeeSplitterProofs`, `FeeSplitterSource`, `FeeSplitterSanity`, `FeeSplitterAudit`, and the optional `FeeSplitterRunWitness`.

| Statement | Level |
| --- | --- |
| For every `u64` fee the treasury part is `floor(fee × 2000 / 10000)` without wrap, at most the fee, and the two parts add up to the fee | Source definition |
| Floor bounds of the split; a positive fee gives a positive LP part | Model |
| Conservation, payout, idempotence and capital monotonicity of a five-number crank model | Model |
| `payOut_spec`: a successful `payOut` made the treasury claim CPI with the treasury part if that part is positive, the escrow claim CPI with the rest, then the deposit of the whole escrow; afterwards escrow and accrued reward read 0 | Source semantics |
| `crank_clears_reward`: after any successful `crank` the market's accrued reward reads 0 | Source semantics |

Every specification has a kernel-checked witness and a negative control in `FeeSplitterSanity`, except `payOut_spec` and `crank_clears_reward`. Their witnesses run the real `crank` and `payOut` in the kernel and are too expensive to check in the build: a run was stopped after 36 CPU minutes. Non-vacuity of these two theorems rests on the LiteSVM tests and the rehearsal, which observe the split on token balances.

**Not proved:** that the 11 accounts are the ones the market binds (checked at run time and tested); the composition of the account checks with `payOut_spec`; that the CPI bytes are what Core decodes; that the deposit leaves the treasury unchanged; PDA binding beyond the program's SHA-256 comparison; any property of Core or the Vault; concurrent cranks.

## Exclusions

Listed with reasons in [`proof-coverage-exclusions.json`](../protocol/generations/curve-first-1/proof-coverage-exclusions.json) and reported in every build receipt.

| Module | Reason |
| --- | --- |
| `sources/fee-splitter/FeeSplitterRunWitness.lean` | The two kernel run witnesses above. Run them with `build.sh --run-witness` |
| `LeanSVM.Compiler.LowerTraceRegression` | Fails to build at the pinned lean-svm commit (`sharedJoin_fewer_attempts`), and lean-svm's own build skips it. It is a compiler regression suite, not a proof about these programs |

One lean-svm limitation affects the source: the compiler cannot certify the `sysGetRent` syscall at the pin, so Launch reads the Rent sysvar account instead. Reproduction: [`certify-repro/`](../protocol/generations/curve-first-1/sources/launch/certify-repro/RentSysvar.lean), upstream issue lean-svm #112.

## Replay

```sh
protocol/generations/curve-first-1/build.sh --profile release    # every check above, then the executables
protocol/generations/curve-first-1/build.sh --run-witness        # additionally the two fee splitter run witnesses
bash conformance/antt/check.sh                                   # all nine standalone AnTT modules (279 declarations)
```

A warm build reuses proof outputs from its cache. For a cold replay, delete `protocol/.build/generations/curve-first-1` first. Requirements and timing: [VERIFY.md](VERIFY.md).
