<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Upstream qualification

A new generation pins the newest *qualified* commit of [Percolator Lean](https://github.com/aeyakovenko/percolator-lean). A commit is qualified when the build, upstream's own proofs, PerpUp's tests and a cost comparison against the previous generation all pass on it. Otherwise the earlier pin stays. Upstream moves by dozens of commits a day, so this is a tool, not a checklist.

```sh
node tools/qualify/qualify-upstream.mjs --lean-bin <dir with lean and lake 4.36.0>
```

Without `--commit` it resolves the head of `main` at that moment and prints the commit it uses. Exit status: `0` qualified, `1` not qualified, `2` the run could not be completed (usage, network, a previous pin that does not build).

| Option | Meaning |
| --- | --- |
| `--commit <sha or ref>` | Upstream commit to qualify (default `main`) |
| `--baseline <path>` | Dotted path of the previous pin in `protocol/upstream-pins.json` (default `next`) |
| `--work <dir>` | Work directory, outside the repository or below the git-ignored `protocol/.build/` (default `protocol/.build/qualify`) |
| `--lean-bin <dir>` | Directory with the pinned `lean` and `lake`, put first on `PATH` (otherwise `build.sh` downloads the pinned archive) |
| `--upstream-url <url>` | Repository to fetch from (a local mirror works) |
| `--cost-tolerance-pct <n>` | Tolerated compute-unit increase in percent (default `1`) |
| `--allow-upstream-test-loss-pct <n>` | Share of upstream's passing tests that may disappear against the previous pin (default `0`: any loss fails) |
| `--seed-baseline <dir>` | Clone an existing build directory of the previous pin instead of building it cold |
| `--accept-reviewed <digest>` | Acknowledge changed code reachable from the handlers PerpUp calls (see `closure` below); the `abi` step prints the digest of the changes it found |
| `--fresh` | Ignore stored step records and run every step again |
| `--cold` | Remove the build outputs of the candidate checkout and its packages first, so the proof replay elaborates every proof again. Use it for the run that qualifies a commit; a warm replay only re-checks what Lake considers stale |
| `--stop-on-failure` | Stop at the first step that does not pass (default: run the independent steps anyway, so one report shows every problem) |
| `--out <file>` | Also write the report there (outside the repository, below `protocol/.build/`, or in `protocol/qualification/`) |

Needs: Node.js 20 or later, git, Python 3.10 or later, Lean and Lake 4.36.0 (or whatever `lean-toolchain` of the previous pin names), the pinned Rust nightly of `protocol/generations/rust-toolchain.toml`, and network access to GitHub and crates.io. A cold run builds the candidate and its dependencies (about 11 GB of memory in one Lean process, 6 GB of disk, about 20 minutes on a 12-core Apple-silicon machine) and runs the whole LiteSVM suite twice, once for the previous pin. A resumed run takes minutes.

## What is checked

Each step is recorded with its status, duration, evidence files (path and SHA-256) and details in `qualification.json`, written into `<work>/<short commit>/`.

| Step | Item | What it does |
| --- | --- | --- |
| `fetch` | a | Fetches the commit, verifies HEAD and a clean tree, reads `lean-toolchain` and `lake-manifest.json` |
| `manifest` | a | Every package and revision against the previous pin: new packages, a new lean-svm revision (the compiler), a toolchain change |
| `upstream-proofs` | b | The commands of `build.sh --verify-upstream`: orphan check, certified artifact check, `lake build --wfail` of every proof target, and of the lean-svm regression leaves. The command and target lists are read from `build.sh` |
| `certify` | c | Core, Vault, OracleAmmMatcher and OracleAdapter compiled with `--certify` and compared with the digests of the commit's own `TypedCertifiedIndex.lean`. Sizes, hashes and whether each differs from the previous pin go into the report |
| `abi` | d | See below |
| `perpup-build` | e | `build.sh --profile draft --verify-upstream`: Launch, FEED and the fee splitter rebuilt and certified with the candidate's compiler, their proofs checked, proof coverage complete. Their new hashes and sizes are recorded. A PerpUp program that no longer compiles or certifies fails the step with the compiler's error; the sources are never changed to make it pass |
| `perpup-tests` | e | `build.sh --test` (upstream's `cargo test --release` suite, the migration sizing and the fee-splitter tests) and `sources/feed/test.sh` (FEED, Launch and audit-reproduction LiteSVM tests) |
| `upstream-suite` | e | Upstream's `svm-runner` suite (`scripts/build-and-test.sh` step 3) and its build-directory artifact check against the candidate executables |
| `costs` | f | Compute units against the previous pin, see below |
| `released-generation` | - | The files of the released generation hash the same before and after the run |

The previous pin goes through the same build and test steps (cached under `<work>/baseline-<short commit>/`), so costs compare like with like: the same PerpUp sources, built and measured once with each upstream.

The verdict is `qualified` only when every step above is present, `passed` and carries evidence. A step that did not run, was blocked by another, or passed without evidence never qualifies. The summary table at the end of the run names the first step that fails.

### ABI drift

`abi-catalog.json` lists every upstream item PerpUp calls or reads, with the value PerpUp assumes and where it is used:

- `value`: constants, error codes, magics, tags, PDA seed tags, account sizes and struct field offsets (`svm_struct` fields of `Percolator/Layout.lean`, offsets of the vault, adapter and matcher) that the Launch hard-codes, the client, rehearsal and documentation use;
- `opcode`: the handler each instruction number must route to (Core, Vault, Adapter, OracleAmmMatcher), for every instruction PerpUp builds or sends through a CPI;
- `wire`: the wire contract of each of those handlers, read from the handler's source: the instruction-data length checks and field reads (`u64@9`), the account count, the order and names of the accounts, the signer and writable checks, and the account declaration (`svm_accounts`) of its `unpack` helper with each account's constraints. Any change fails the step;
- `closure`: the source text of each called handler and of every definition of the ABI surface it reaches, transitively (helpers, parsers, constants; names are matched by their last segment, which over-approximates). A change is not breaking by itself, but the step fails until a person has read the changes and reruns with `--accept-reviewed <digest>`; the acknowledgement is recorded in the report.

The tool extracts all of these from the upstream sources at both pins (`lib/lean-abi.mjs`), also adds every upstream name that a PerpUp Lean source mentions (the fee splitter and FEED import upstream modules), and fails when any depended-on value changed, vanished or differs from what PerpUp assumes, or when the catalog itself does not hold at the previous pin (a stale catalog is an error, not a pass). Every other changed ABI fact is listed in the report. `abi-catalog.test.mjs` ties the catalog to `Launch.lean`, `rehearse-market.mjs`, `rehearse-lib.mjs` and `client/lib/exits.mjs`: changing a constant there fails the test until the catalog follows. Add a catalog entry whenever PerpUp starts to depend on a new upstream item.

Limit: the `wire` facts are recognised patterns, not a parser: a layout that a helper reads is invisible to them and is covered only by `closure`, which asks for a human review instead of deciding. A behavioural change outside the listed handler surfaces in the executables, the LiteSVM tests and the costs.

### Costs

Compute units are taken from the `PERPUP_*` lines of the PerpUp LiteSVM tests (Graduate, Aggregate and Graduate, Claim flat and with a position, Observe, Aggregate), the fee splitter's Crank, the migration sizing and every `... CU` figure of upstream's own suite (vault and trade flows included). Every increase is flagged in the report; an increase above `--cost-tolerance-pct` fails the step. So does a required figure that is missing on either side, a figure of the PerpUp tests, the splitter or the sizing that existed at the previous pin and vanished, a source (PerpUp tests, splitter, sizing, upstream suite) with no figure at all, and an upstream suite whose figures overlap the previous pin's by less than 90 percent (the suite's figures are keyed by their printed labels).

### Tests

The PerpUp build stage runs `build.sh --test` and `sources/feed/test.sh`. The report records the cargo results of every invocation: an invocation that ran no test fails the step, the number of invocations must equal the previous pin's, every PerpUp test (`perpup_` in its name) that passed at the previous pin must pass, and the number of passing tests must not fall below the previous pin's (`--allow-upstream-test-loss-pct` acknowledges a loss). The upstream suite step requires every suite that passed at the previous pin to print its `[PASS] Suite` line and the final `PASSED 100%` line.

## Resuming and isolation

- A step is skipped on a later run only when its stored record passed, was produced from the same inputs and its evidence files still have their recorded hashes. The inputs are: the commit, the previous pin, the PerpUp build inputs of the snapshot (every file below `protocol/` and `rehearsal/`), the versions of Lean, Lake, Python, Node, git, rustc and cargo, a fingerprint of the source code of the step and of what it calls, the ABI catalog, and the evidence digests of the steps it depends on. Anything else reruns it. Before any step is reused or run, the checkouts are verified to be at their commits with clean trees (also after the run).
- Everything is built in a private snapshot of the repository's files (tracked and not ignored, exactly: files removed from the repository are removed from an older snapshot) below the work directory, with `next` of that copy's `protocol/upstream-pins.json` set to the commit under test. The repository itself is not written. Everything below `protocol/` and `rehearsal/` (pins, `generation.json`, `identities.json`, every generation source and script, `protocol/devnet/releases/`) is hashed before the run and after the last write, and a difference fails the `released-generation` step. The work directory and `--out` are resolved through symbolic links and may not lie in the repository outside `protocol/.build/` (`--out` may also use `protocol/qualification/`). A run that cannot finish (the previous pin does not build, a tool is missing) still writes its report, names the cause in `infrastructureError` and exits with status 2.
- The report holds no local paths; copy a finished report to `protocol/qualification/<short commit>.json` to keep it.

## After a qualified run

The report lists the pins to use: `candidate.commit`, `candidate.leanSvm` and `candidate.toolchain`. Replace the `next` pins in `protocol/upstream-pins.json` with them, then follow [docs/VERIFY.md](../../docs/VERIFY.md). A commit that fails because of upstream itself (their build or proofs do not pass) is not a reason to wait: run the tool again on an older commit with `--commit`.
