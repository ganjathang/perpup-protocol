<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Adapters: checking something that is not an sBPF executable

The runner executes sBPF executables in LiteSVM. A model written in another language or proof system (a functional model, a Lean model, a program in an alternative toolchain that does not produce an sBPF executable) is checked against the same unchanged [fixtures](FORMAT.md) through an **adapter**: a command the runner starts once per fixture.

```sh
conformance-runner run conformance/fixtures/curve-first-1 --adapter <command> [arguments...]
```

`--adapter` takes the rest of the command line as the command. Everything else of the runner works the same (`--filter`, `--report`, `--require-all`, `--repeat`).

## The contract

| | |
| --- | --- |
| Input | The fixture, as JSON, on standard input, **without its `expect` object**: the runtime configuration, the programs, the pre-state and the transaction. The runner withholds the expectation so that an adapter cannot copy it; the fixture name and description remain, so an adapter that looks answers up by name is not a model, and adapters are reviewed code, not a trust boundary |
| Output | One JSON object on standard output, the **outcome**, and nothing else; diagnostics go to standard error |
| Exit status | 0 when an outcome was produced, also when it says the transaction fails. Non-zero means the adapter itself broke, and the fixture fails |
| Determinism | The same input gives the same output; `--repeat 2` checks it |

The outcome has the shape of the expectation:

```json
{
  "status": "success",
  "error": {"scope": "instruction", "instructionIndex": 0, "type": "Custom", "code": 909},
  "accounts": [
    {"address": "…", "exists": true, "lamports": "995000", "owner": "…", "executable": false, "data": "…base64…"},
    {"address": "…", "exists": false}
  ],
  "logs": ["optional program log lines, searched for the fixture's log markers"],
  "computeUnits": 12345
}
```

- `status` is `success`, `failure` or `unsupported`. `error` is present exactly for a failure and has the fields of `expect.error`.
- `unsupported` (with an optional `reason`) means the adapter does not model this fixture. The runner reports `skipped`; it never counts as a pass. An adapter that models one instruction therefore cannot pass a suite by silence.
- `accounts` lists the final state of every account the transaction changed. An address that the adapter leaves out is reported as unchanged, whether the fixture lists it under `accounts` or under `unchanged`. An address it lists that the fixture neither asserts nor declares unchanged must equal the pre-state, or the fixture fails.
- `logs` and `computeUnits` are optional; `computeUnits` is informational.

## How an outcome is judged

The same rules as for an executable ([FORMAT.md](FORMAT.md), "Comparison"): status; the whole error object; for each asserted account existence, lamports, owner, executable flag and every data byte outside the `ignore` ranges; for each `unchanged` account equality with the pre-state; no change to any other account; log markers in order. [compare.mjs](adapters/node/compare.mjs) is a forty-line JavaScript version of the judgement for adapter authors; the runner is the authority.

## What the adapter has to reproduce from the runtime

An executable is run by a runtime that charges fees and enforces account rules. A model has to do the part of that the fixtures' expected states include:

- **The fee.** 5,000 lamports per signature are deducted from the fee payer for every transaction, **also for a failed one**. The signatures counted are the transaction's own (`transaction.signers.length`) **plus every signature an Ed25519 precompile instruction of the transaction verifies**: the FEED fixtures have one transaction signer and one precompile signature per observation and so charge 10,000 lamports per observation. There is no priority fee (no compute-unit price is set in any fixture). The fixtures' expected fee payer state is the final state, fee included.
- **Atomicity.** A failed transaction changes nothing but the fee payer's lamports.
- **Clock and rent.** From `runtime.clock` and `runtime.rent`, never from the wall clock.
- **The programs the runtime provides** (`runtime.assumedPrograms`), if the modelled instruction calls them (for example a token transfer).
- **Account creation and closing,** including the lamports a created account is funded with.

What the model itself must decide is only the program: given the accounts, the instruction data and the clock, which accounts change how, or which error. Fixtures for instructions the model does not cover come back `unsupported`.

## Reference adapter

[adapters/node/reopen-model.mjs](adapters/node/reopen-model.mjs) is a pure JavaScript model of one instruction, Launch Reopen, written from [the specification](../docs/SPECIFICATION.md) (section 2.5) and the curve layout in [ACCOUNTS.md](../docs/ACCOUNTS.md). It is not an sBPF executable and shares no code with the runner. It answers the four Reopen fixtures (too early, at exactly 600 seconds, on an open curve, and the specification-derived boundary) and reports the other 64 fixtures as unsupported.

```sh
conformance/runner/target/release/conformance-runner run conformance/fixtures/curve-first-1 \
  --adapter node conformance/adapters/node/reopen-model.mjs
# 4 passed, 0 failed, 64 skipped of 68
```

The Node test `conformance/adapters/node/reopen-model.test.mjs` (part of `node tools/run-tests.mjs`) runs the same adapter without Rust, and checks that a model that forgets the fee, or answers success where a refusal is expected, is caught.

The model clears the `frozenAt` field on reopen. The specification does not say what happens to it; the executable does it, and the recorded fixtures assert it. The specification-derived Reopen fixture leaves those eight bytes unasserted (an `ignore` range with the reason), so a model that keeps `frozenAt` passes that fixture and fails the recorded ones: which of the two is intended is a question for the specification, not for the suite.

## What an adapter pass means

A model that passes shows that **it agrees with the fixtures it covers**. It is evidence about the model, not about any executable, and the other way round: a passing executable says nothing about a model. Neither replaces proof: the fixtures are finitely many transactions. Recorded fixtures also agree with the executable they were recorded from, including its bugs, if any; the fixtures of kind `specification` are the ones that can disagree with it.

## Writing an adapter for another toolchain

1. Read the fixture JSON and decode the base64 account data and instruction data.
2. Map the pre-state and the instruction onto the model's input. Take the clock and rent from `runtime`.
3. Run the model. A refusal is an outcome with `status: "failure"`, not a crash.
4. Apply the fee, build `accounts` from the model's changes, and print the outcome.
5. Run it with `--require-all` to find the fixtures it does not cover yet.
