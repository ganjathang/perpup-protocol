<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Proofs

## Generation 3

[Ten questions](../protocol/generations/g0003/proofs/README.md) a trader or liquidity provider asks, each with a plain answer, its limits and the names of its theorems. [ProofTab](https://prooftab.perpup.fun/) checks them in a browser.

| Program | What the theorems describe |
| --- | --- |
| [Register](../protocol/generations/g0003/sources/register/README.md) | Which releases and markets it records, and when |
| [Curve](../protocol/generations/g0003/sources/curve/README.md) | What a purchase, a sale, a reopening and a sweep may move, and where to |
| [FEED](../protocol/generations/g0003/sources/feed/README.md) | Which price reports it accepts and what it publishes |
| [Verifier](../protocol/generations/g0003/sources/verifier/README.md) | That a market opens only on a recent price |
| [Wrapper](../protocol/generations/g0003/sources/wrapper/README.md) | Deposits, withdrawals, cancellations, fees and the closing of a pool |
| [Percolator Lean](../protocol/generations/g0003/sources/policy/proofs/trader/README.md) | Losses, liquidation and claims of a trader, from upstream theorems |

**Open gap.** Several Wrapper theorems assume runtime rules about called programs that lean-svm's built-in System and Token programs do not satisfy, so with those programs they say nothing. See [what is affected](../protocol/generations/g0003/sources/wrapper/README.md#the-runtime-rules-and-the-default-handler).

Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The statements are about the Lean functions the programs are compiled from, or about a model where the README says so. They do not cover the compiled programs, and they do not say that a payment always succeeds. [Replay the checks](TOOLCHAINS.md#replay-generation-3). We compare the compiled programs with the deployed bytes. See the [deployment record](DEPLOYMENTS.md#generation-3).

[Known gap](../protocol/generations/g0003/proofs/README.md#known-gap): part of the Curve and Wrapper results rests on assumptions that are too broad.

## Generation 2

The [Devnet manifest](../protocol/devnet/releases/2026-12-20-g0002-devnet.json) records 28 Lean 4 theorems in two files. Each statement gives its inputs and assumptions.

| Source | Theorems | Example |
| --- | ---: | --- |
| [FEED](../protocol/generations/g0002/sources/feed/FeedProofs.lean) | 16 | `circuitAllowedBps_bounded` puts the circuit breaker allowance between 500 and 3,500 basis points for every elapsed time represented by a UInt64. |
| [Launch](../protocol/generations/g0002/sources/launch/LaunchProofs.lean) | 12 | `resetRefund_bounded` shows that when claimed shares fit within the remaining supply, the refund fits within the remaining reserve. Claiming the full supply leaves zero reserve. |

FEED also covers price aggregation, two-hop intervals and record layout. Launch covers settlement, deposit rounding and fee carry. For example, `deposit_cost_le_amount` bounds the rounded cost by the amount offered when total supply is positive.

These results apply to the stated formulas and source definitions. They do not prove execution of the compiled programs. [Replay the checks](TOOLCHAINS.md) and compare the resulting hashes with the [deployment record](DEPLOYMENTS.md#generation-2).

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

Replay compares all five executable digests and checks the named statements against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. It trusts the compiler and cached upstream objects. Price integrity and exit availability depend on runtime conditions.

## Historical scope · curve-first-1

The remaining sections cover the seven programs in this historical release. The build checks the three PerpUp programs’ Lean proofs and replays upstream proofs for the four Percolator programs.

## Levels

| Level | A statement about | Example |
| --- | --- | --- |
| Model | A function defined in a proof file. It constrains the program only through a theorem that links it to the source | Solvency invariant over buy and sell steps |
| Source definition | A pure Lean definition in the program source, the compiler's input | The 80/20 fee split |
| Source semantics | The program's `SolanaM` code under lean-svm's semantics, for every state and every CPI handler | `handleReopen_spec` |
| Compiled | The executable | **Nothing is proved at this level** |

The compiler’s `--certify` flag checks a lowering step. [VERIFY.md](VERIFY.md) describes the separate comparison with deployed bytes.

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

These totals include helper lemmas.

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
protocol/generations/curve-first-1/build.sh --profile release    # historical release build
protocol/generations/curve-first-1/build.sh --run-witness        # additionally the two fee splitter run witnesses
```

For a cold replay, use a clean checkout without cached build outputs. See [requirements and timing](VERIFY.md).
