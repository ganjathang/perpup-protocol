<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Conformance suite

A tool-neutral way to decide whether a set of Solana programs behaves like the PerpUp programs of a generation. The programs are written in Lean today and compiled with lean-svm. A future implementation (another compiler, another language, a different proof toolchain) qualifies by passing an **unchanged, frozen suite of fixtures**: it is never compared with the Lean source, only with what a transaction does to accounts.

| Part | What it is |
| --- | --- |
| [FORMAT.md](FORMAT.md) | The fixture format: one transaction, a complete pre-state, the complete expected post-state or the exact error |
| [format/fixture.schema.json](format/fixture.schema.json) | The structure as JSON Schema |
| [runner/](runner/) | The runner (Rust, LiteSVM, the same pinned nightly and crate versions as the LiteSVM tests of the generations). It knows only the fixture format and imports no PerpUp code |
| [fixtures/curve-first-1/](fixtures/curve-first-1/) | The first frozen suite: 68 fixtures of the curve-first-1 programs |
| [fixtures/upstream-core/](fixtures/upstream-core/) | Four Core RefreshLeg vectors imported from percolator-rattle |
| [UPSTREAM-FIXTURES.md](UPSTREAM-FIXTURES.md), [antt/](antt/) | Upstream field mapping, import and replay commands, and generated AnTT checks for Launch Reopen |
| [ADAPTERS.md](ADAPTERS.md), [adapters/node/](adapters/node/) | Checking a model that is not an executable, and a reference adapter in Node |
| [record/curve-first-1/](record/curve-first-1/) | How the suite was produced: the recording harness for the existing LiteSVM tests, the selection of transactions, and the generator of the specification-derived fixtures |
| [../tools/conformance/](../tools/conformance/) | The reference validator of the format (Node, no Rust needed) and its tests |

## Run the suite

The curve-first-1 suite is bound to the draft identity set of the build (see [FORMAT.md](FORMAT.md), "What the suite is bound to"). Build the draft executables as in [VERIFY.md](../docs/VERIFY.md) (`build.sh --profile draft`), then:

```sh
conformance/run.sh                       # builds the runner, replays every fixture twice, requires the reference hashes
conformance/run.sh --elf-dir DIR         # executables somewhere else
```

`run.sh` is `conformance-runner run conformance/fixtures/curve-first-1 --elf-dir … --repeat 2 --require-reference-hashes --report …`. Exit status 0 only if every fixture passes in both runs, the executables are the reference ones and at least one fixture ran. The output lists `PASS` or `FAIL` per fixture; a failure prints the account, the field, the byte offset and the expected and actual bytes:

```
FAIL    launch.open.success (1 ms)
        outcome status: expected Success, actual Failure
        5emranGi…  lamports: expected 995331480, actual 1000000000
        5iR9e2p9…  exists: expected true, actual false
```

`--report FILE` writes the machine-readable report: the SHA-256 of every executable that ran, and per fixture the status, the differences, how many accounts and data bytes were asserted, and the compute units consumed.

Without Rust, the format of every fixture is checked by `node tools/run-tests.mjs` (the test `tools/conformance/format.test.mjs`).

### Replay the upstream Core fixtures

The upstream vectors have no reference executable hashes. `conformance/run.sh --suite upstream-core` exits with an explanation because the wrapper enforces reference hashes. Use the runner directly with a local Core executable:

```sh
(cd conformance/runner && cargo build --release --locked)
conformance/runner/target/release/conformance-runner run conformance/fixtures/upstream-core \
  --elf core=DIR/percolator.so --repeat 2 --require-all
```

`node tools/run-tests.mjs` also replays all four vectors and checks that flipping one expected byte fails at that byte offset. It uses `protocol/.build/generations/curve-first-1/elf/percolator.so` when available and reports an explicit skip if the draft executable is missing. To use a different local executable, set `CONFORMANCE_CORE_ELF=DIR/percolator.so` when running the tests. The replay tests use Cargo and the runner's pinned Rust toolchain.

### Runner options

```
conformance-runner run <fixtures-dir> [--elf-dir DIR] [--roles FILE] [--elf ROLE=PATH]... [--filter TEXT] [--repeat N]
                       [--report FILE] [--require-reference-hashes] [--require-all] [--adapter CMD [ARGS...]]
conformance-runner validate <fixtures-dir>
conformance-runner record --selection FILE --out DIR --elf-dir DIR --roles FILE [--scenarios FILE --index] -- DRIVER [ARGS...]
```

`--repeat N` runs every fixture N times in fresh runtimes and fails on any difference between the runs.

## Qualify another implementation

1. Build the candidate programs for the **same identity set** (the same compiled-in addresses) as the reference. The roles of `suite.json` name them: `core`, `oracleAdapter`, `vault`, `matcher`, `launch`, `feeSplitter`, `feed`.
2. Put the executables in a directory under the file names of `suite.json`, or map roles to files with `--elf ROLE=PATH`.
3. Run the runner **without** `--require-reference-hashes` (the candidate's hashes differ by design) and with `--require-all`:
   ```sh
   conformance/runner/target/release/conformance-runner run conformance/fixtures/curve-first-1 \
     --elf-dir CANDIDATE_DIR --repeat 2 --require-all --report candidate-report.json
   ```
4. The candidate qualifies for the covered behaviour when the exit status is 0. The fixtures stay unchanged: a suite that is edited to fit a candidate qualifies nothing, and a fixture that turns out to be wrong is fixed by a new version of the suite, with the reason, never in place for one candidate.

A run does not show more than the fixtures contain. Read "What the suite covers" below before relying on it.

## Record fixtures from a scenario

`conformance-runner record` runs a **scenario driver** and keeps the transactions a selection file names. A driver is any program that sends its transactions through `conformance_runner::record::send` (a drop-in for `LiteSVM::send_transaction`); the runner tells it the scenario and the output directory through the `CONFORMANCE_*` variables documented in `runner/src/record.rs`. For each selected transaction the recorder captures the complete pre-state of every account the transaction can touch, the transaction, and the complete post-state, derives the `unchanged` list, checks that the transaction is the one the selection describes (the guard: its instructions as `role:opcode` and its status), validates the result and writes the fixture. With `--index` it writes nothing but a summary of every transaction, which is how the selection is made.

For the first suite the drivers are the existing LiteSVM tests of Launch, FEED and the fee splitter; [record/curve-first-1/record.sh](record/curve-first-1/record.sh) copies the test harness of the draft build, routes its transactions through the recorder and makes its keypairs deterministic (so recording twice gives byte-identical files; this is checked), and `scenarios.json` selects the transactions. Nothing in the generation directory is modified. To record again: `conformance/record/curve-first-1/record.sh` after a draft build, then `node conformance/record/curve-first-1/spec-fixtures.mjs`.

## What the suite covers

68 fixtures, 63 recorded from the existing LiteSVM tests and 5 derived from the specification.

| Program | Instruction | Success | Refusals |
| --- | --- | --- | --- |
| Launch | Open | 1 | 2 (curve exists, non-canonical address) |
| Launch | Buy | 6 (first purchase, reaches the target and freezes, no refreeze without evidence, refreeze with evidence, the target cap with fee rounding, minimum shares met exactly) | 3 (frozen, evidence without filling, one above the minimum shares) |
| Launch | Sell | 4 (half, last share, output of one atom, dust opt-in) | 2 (frozen, dust) |
| Launch | Reopen | 2 (600 s after the harness freeze, exactly 600 s after another freeze) | 2 (too early, open curve) |
| Launch | Graduate | 2 (by a stranger with a lookup table, aggregate and graduate atomically) | 9 (stale by slot, stale by time, single venue, record of another mint, disagreeing venues, feed not aggregated from the records, second graduate, atomic repeat, atomic with disagreeing records) |
| Launch | Claim | 2 (flat vault, open position with fees) | 6 (stale feed, vault margin cap, spot diverged, dust, below minimum, invalid treasury) |
| FEED | Observe | 2 (create, update) | 10 |
| FEED | Aggregate | 2 (write, repeat) | 5 |
| Fee splitter | Crank | 3 (80/20 split, second crank, nothing accrued) | 5 |

The exact list is the directory listing; each fixture's `rule` says which sentence of the specification it checks. 44 of the 68 fixtures are refusals, on purpose: they matter most. Each refusal fixture deviates in exactly one input (see "One deviation per refusal fixture" in [FORMAT.md](FORMAT.md)).

**Two kinds.** A `recorded` fixture is what the reference executable did; if the executable has a bug that no test noticed, the fixture freezes it. A `specification` fixture's expected values are computed in [record/curve-first-1/spec-fixtures.mjs](record/curve-first-1/spec-fixtures.mjs) from the rules of [the specification](../docs/SPECIFICATION.md) with BigInt arithmetic and never from an executable, so it can fail on the executable. The five: the buy that reaches the target (spend capped at the remaining amount, fee 9.5095 rounded up to 10, freeze), the minimum-shares boundary (exactly the formula's shares succeeds, one more is refused with 903), a sale whose output is one atom (no fee), and Reopen at exactly 600 seconds. They all agree with the reference executable. The specification does not say what Reopen does to `frozenAt`; that fixture leaves those eight bytes unasserted, with the reason in the file.

**Not covered.** Refusals made by the runtime itself, a transaction-level error or a failing Ed25519 precompile check, are not fixtures: a fixture must fail inside a program under test, otherwise any loadable candidate passes it (the validator enforces this). Instructions of the four upstream programs are only exercised as callees of Launch and the splitter. Graduate with evidence accounts missing altogether is not in the suite (the nearest recorded case is evidence the market feed was not aggregated from). The two splitter fixtures for a substituted token program or Core program are missing because they need a helper program (a no-op) that is not one of the roles. Limits of the format itself are in [FORMAT.md](FORMAT.md), "Limits of version 1".

## Generation 1 draft cases

Generate each suite into a fresh directory. Supply the program addresses for
the test bank and the exact Core address compiled into Launch. The generators
derive expected data from the specification and read executables only to
identify the build. Pin these vectors separately before comparing other builds.

```sh
node conformance/tools/g0001-aggregate.mjs "$FEED_ID" "$FEED_ELF" "$OUT/feed"
node conformance/tools/g0001-position.mjs "$LAUNCH_ID" "$CORE_ID" "$LAUNCH_ELF" "$OUT/launch"
conformance-runner run "$OUT/feed" --elf "feed=$FEED_ELF" --repeat 2 --require-all --require-reference-hashes
conformance-runner run "$OUT/launch" --elf "launch=$LAUNCH_ELF" --repeat 2 --require-all --require-reference-hashes
```

The eight Aggregate cases exercise price, confidence, freshness, source ordering
and retry behavior. The fourteen AssertPosition cases check flat, long and short
outcomes and exact refusals on synthetic Core accounts. A single-instruction
pass does not establish atomic behavior with upstream trading instructions.

For the eight CollectLocked cases supply the quote mint bound to Launch.
These exercise SPL Token transfers, including collection of the last remaining
balance, a zero allocation, full-width products and four precise refusals.
The starting escrow and settlement records are synthetic.

```sh
node conformance/tools/g0001-collect.mjs "$LAUNCH_ID" "$QUOTE_MINT" "$LAUNCH_ELF" "$OUT/collect"
conformance-runner run "$OUT/collect" --elf "launch=$LAUNCH_ELF" --repeat 2 --require-all --require-reference-hashes
```
