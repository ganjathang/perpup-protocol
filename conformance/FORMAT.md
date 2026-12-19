<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Conformance fixture format, version 1

A fixture is one transaction applied to a complete pre-state, with the complete expected outcome. A suite is a directory of fixtures plus a `suite.json`. The format says nothing about how a program is built or what it is written in, so an implementation made with another toolchain qualifies by passing the same unchanged fixtures. How to run a suite is in [README.md](README.md), how to check something that is not an executable in [ADAPTERS.md](ADAPTERS.md). The structure is also written down as a JSON Schema in [format/fixture.schema.json](format/fixture.schema.json); the rules that need cross-references are checked by the reference validator [tools/conformance/format.mjs](../tools/conformance/format.mjs) (plain Node.js, no dependencies) and, with the same rules, by the runner.

## Conventions

- JSON, UTF-8, two-space indentation, one trailing newline. Every object rejects unknown fields: a misspelled assertion would otherwise silently assert nothing.
- Addresses are base58 strings of 32 bytes.
- **Every integer that can exceed 2^53 is a decimal string** (lamports, slots, timestamps, rent). Small integers (an instruction index, an error code, a byte offset) are JSON numbers.
- Binary data (account data, instruction data) is canonical standard base64 with padding.
- The file name is the fixture name plus `.json`. Names are dotted, lower case with hyphens: `<program>.<instruction>.<case>`.
- Fixture files carry a top-level `"$spdx"` array so that they pass the repository licence gate; nothing reads it.

## Suite: `suite.json`

| Field | Meaning |
| --- | --- |
| `format` | `perpup-conformance-suite/1` |
| `name`, `description` | Free text |
| `identitySet` | Which set of compiled-in addresses the executables must have been built with (the suite is bound to it, see below) |
| `roles` | Role name to the default file name of the executable in the directory given to the runner |
| `referenceSha256` | Role name to the SHA-256 of its reference executable. Leave out roles with no reference executable. A suite with only those roles uses `{}`. The mapping must agree with the program entries in the fixtures. |

A role is the abstract name of a program in the system under test (`launch`, `feed`, `core`). A fixture refers to roles, never to files, so a candidate implementation supplies its own files under the same roles.

## Fixture

| Field | Meaning |
| --- | --- |
| `format` | `perpup-conformance/1` |
| `name`, `description` | What the fixture does, in plain sentences |
| `kind` | `recorded`: observed by running an executable. `specification`: computed from the written specification. `upstream`: imported from another project's concrete byte vectors, with the expected program results taken from those vectors. |
| `rule` | Free-text identifier of the promise or rule the fixture checks (for the first suite: the section of the specification and the sentence it quotes) |
| `tags` | Optional labels |
| `source` | Optional scenario and transaction ordinal for a recorded fixture or section and pre-state template for a specification fixture. Required for an upstream fixture, with exactly `{commit, generator, vector}`. `commit` is the full lowercase 40-hex-digit Git commit. `generator` and `vector` are repository-relative paths to the upstream generator and the vector it emitted. Each path component starts with an ASCII letter, digit, underscore or hyphen and may also contain dots after its first character. |
| `runtime` | Everything the runtime contributes, see below |
| `programs` | The executables under test |
| `accounts` | The complete pre-state |
| `transaction` | The transaction |
| `expect` | The expected outcome |

### `runtime`

| Field | Meaning |
| --- | --- |
| `clock` | `slot`, `epochStartTimestamp`, `epoch`, `leaderScheduleEpoch`, `unixTimestamp`, as strings. The clock sysvar is built from these |
| `rent.lamportsPerByte` | The rent sysvar: the minimum balance of an account of `n` data bytes is `(n + 128) * lamportsPerByte` |
| `featureSet` | Name of the runtime feature set the expected result assumes. The runner provides one, `litesvm-0.18.2-mainnet` (the features LiteSVM 0.18.2 enables by default, which are the Mainnet features at its release), and refuses a fixture that names another instead of ignoring the name |
| `assumedPrograms` | `{address, name}` of programs the runtime itself provides (system, SPL Token, the Ed25519 precompile, compute budget, address lookup tables). They are not loaded from executables and are not state. The runner checks that each exists and is executable in its runtime before it runs the fixture |

Sysvars other than clock and rent are provided by the runtime with its defaults and are not asserted. The Instructions sysvar is derived from the transaction. The accounts of the sysvars listed in `RUNTIME_SYSVARS` (`conformance/runner/src/fixture.rs`, mirrored in the Node validator) never appear in `accounts` or `expect`.

### `programs`

`{role, address, referenceSha256}`: the executable of `role` is loaded at `address` before the transaction runs. `referenceSha256` identifies the executable used as a reference. It is required for `recorded` and `specification` fixtures, and omitted for `upstream` fixtures. Use ordinary candidate mode for upstream fixtures. `--require-reference-hashes` in executable mode fails if any role has a missing or mismatched reference hash.

### `accounts` (pre-state)

`{address, lamports, owner, executable, data}` for every account the transaction can touch. **An address that is not listed does not exist**, so an account the transaction creates is simply absent here. The accounts the transaction can touch are: the fee payer, every account of every instruction, every program id (unless it is a role, an assumed program or a sysvar), and every lookup table account. Programs listed in `programs` and `assumedPrograms` and the runtime sysvars are not part of the pre-state.

A transaction that refers to an address the fixture does not list, while the runtime would supply an account there (a program such as Token-2022 that is not declared in `assumedPrograms`), is refused by the runner: the pre-state would not be the one the fixture describes.

Not modelled: `rent_epoch` (the runtime sets it; it is neither written nor compared), and any account the transaction cannot reach.

### `transaction`

| Field | Meaning |
| --- | --- |
| `version` | `legacy` or `v0` |
| `feePayer` | The first account of the message; pays 5,000 lamports per signature: those of the transaction and those verified by Ed25519 precompile instructions inside it |
| `signers` | Exactly the fee payer plus every account an instruction marks `isSigner`. Signatures are not part of a fixture and carry no private keys: the runner disables signature verification and the runtime treats these accounts as signed |
| `instructions` | In order: `{programId, accounts: [{pubkey, isSigner, isWritable}], data}`. The order of the account metas inside an instruction is the order the program sees |
| `lookupTables` | Version 0 only: `{address, addresses}` for each table the message uses. The table account itself must be in `accounts` and its content must equal `addresses`. The runner compiles the message with these tables (which keys are loaded from a table follows the standard message compiler), so a fixture does not store the compiled message |

A compute-unit limit is requested by a ComputeBudget instruction inside `instructions`, as on a real cluster; the format has no separate field for it.

### `expect`

| Field | Meaning |
| --- | --- |
| `status` | `success` or `failure` |
| `error` | Required for a failure, forbidden for a success: `{scope: "instruction", instructionIndex, type, code}`: the instruction at `instructionIndex` failed with the Solana `InstructionError` variant named `type` (for `Custom`, and only for `Custom`, with `code`). The failing instruction must invoke a program under test: a refusal by the runtime itself (a transaction-level error, a failing precompile signature check, or a resource or set-up failure such as `ComputationalBudgetExceeded` or `ProgramFailedToComplete`) would pass for any candidate that can be loaded, so the validator rejects such a fixture |
| `accounts` | The **complete final state** of every account that may differ from its pre-state: `{address, exists, lamports, owner, executable, data}`, or `{address, exists: false}` for an account that does not exist afterwards (never created, or closed) |
| `unchanged` | Accounts asserted to keep every byte, lamport and owner |
| `logMarkers` | Optional substrings that must appear in the program logs, in this order |

`accounts` and `unchanged` together must cover **every** account of the transaction (the rule above under `accounts`); a fixture that leaves one out is invalid, so no account can change without an assertion. The fee payer is in `accounts` because it pays the fee, also when the transaction fails (the reference runtime charges the fee of a failed transaction, which the recorded fixtures show). A failure otherwise asserts that nothing changed by listing every other account under `unchanged`.

`accounts` entries may carry `ignore`: a non-empty list of `{offset, length, reason}` byte ranges of `data` that the fixture does not assert. It exists for specification-derived fixtures whose source is silent about a field; each range names the reason, the runner reports the number of ignored bytes, and the validator allows it only in fixtures of `kind` `specification`.

The error is identified by scope, instruction index, variant name and, for `Custom`, the code. Payloads of other variants are not compared. Not asserted: compute units consumed (reported by the runner for information), return data, inner instructions, the full log text, and which transaction signature results.

## Comparison

The runner compares, for the reference outcome of a candidate:

1. the status, and for a failure the whole `error` object (scope, instruction index, type, code);
2. for every `accounts` entry: `exists`, lamports, owner, executable flag and every data byte outside `ignore` ranges, and the data length;
3. for every `unchanged` entry: equality with the pre-state in the same fields;
4. every account the candidate reports that the fixture neither asserts nor declares unchanged: it must equal the pre-state, otherwise the fixture fails with "not covered by the fixture";
5. the log markers, in order.

A difference is reported with the account, the field, the byte offset of the first byte of each differing run (at most eight runs per account) and the expected and actual bytes. An account an adapter does not report counts as unchanged, whether the fixture lists it under `accounts` or under `unchanged`. A fixture also fails if the runner or adapter cannot execute it; a fixture an adapter declares `unsupported` is reported as `skipped`, which never counts as a pass (`--require-all` turns skipped into a failure).

## One deviation per refusal fixture

A refusal fixture changes exactly **one** input away from a state in which the transaction would succeed, and everything else in the transaction and the pre-state is valid, so that only the check the fixture names can produce the expected error. A fixture that changes the domain tag instead of the genesis hash, or uses an unregistered venue where it claims to test the pairing of a registered venue with another venue's DEX program, would pass for an implementation that lacks the named check. Name the fixture after the deviation, not after the error, and when several checks share an error code give each its own fixture (the wrong tag, the wrong genesis hash and the wrong program id are three fixtures with the same code). The validator cannot check this; reviewers and the recording selection do.

## What the suite is bound to

- **Identity set.** The programs have addresses compiled in (the other programs, the quote mint, the treasury owner, the FEED publisher). A fixture only means something for executables built with the same set; the curve-first-1 suite is bound to the draft identity set of the build (`identitySet` in `suite.json`), which is reproducible from this repository and whose FEED publisher key is a labelled fixture key, so signed observations can be produced. The executables deployed on Devnet carry the release identity set and differ from the draft executables only in those constants; the suite does not run against them, and no fixture that needs a signed observation could be produced for them, because the release publisher key is not in the repository.
- **Runtime.** Expected results include the runtime's own behaviour: the 5,000-lamport signature fee (also on failure), the rent formula above, account creation and reallocation rules, and the behaviour of the system, token and precompile programs. A candidate must run on a runtime that does the same, or an adapter must reproduce it ([ADAPTERS.md](ADAPTERS.md)).
- **Single transaction.** One fixture is one transaction on one pre-state. Scenarios that need several transactions are covered by a fixture per step, each with its own complete pre-state.

## Limits of version 1

- No multi-transaction scenarios, no sequences with time passing between transactions inside one fixture.
- No compute-unit envelope assertion. The compute units consumed are reported but not compared, because a different toolchain may legitimately use a different amount, and an executable that exceeds the budget fails the transaction (and so the fixture) anyway when the budget is part of the transaction.
- No return data, no inner instruction trace, no exact log text.
- Programs are loaded from executables or reproduced by an adapter; there is no way to express "any executable that behaves like a token program"; the runtime's own programs are assumed.
- Sysvars other than clock and rent cannot be configured and are the runtime's defaults: RecentBlockhashes, SlotHashes, StakeHistory, the epoch schedule, the fee structure (5,000 lamports per signature, no priority fee) and the deployment slot recorded in the loader's metadata of each program. A program that reads them is outside what this version can pin down; the fixtures of the first suite do not depend on them, which is not checked mechanically.
- The `error` type names are the Rust variant names of Solana's `InstructionError` and `TransactionError`; another runtime has to map its errors onto them.
