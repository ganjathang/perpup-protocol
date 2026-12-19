<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Contributing

Thank you for looking at PerpUp. Reviews, reproductions, proof work, tests and documentation fixes are welcome.

## What can and cannot change

- **Released generations are immutable.** The program sources, the frozen build input (`protocol/generations/curve-first-1/generation.json`, `sources/launch/identities.json`), the pins and the release manifest describe deployed programs that can no longer change. A change to any file that the compiler sees for a released program, or to those inputs, changes the executable hash and cannot be merged into a released generation. Program changes go into a **new generation** (a new directory under `protocol/generations/`, new program ids, a new manifest).
- Always welcome: documentation, tests (LiteSVM, Node, conformance fixtures), new or stronger proofs in separate files, tooling, the client, the rehearsal, and corrections to anything that describes the released programs inaccurately.
- Security issues: do not open a pull request or issue; follow [SECURITY.md](SECURITY.md).
- Everyone taking part follows the [code of conduct](CODE_OF_CONDUCT.md).

## Build and test

```sh
node tools/run-tests.mjs                                            # offline Node tests (seconds)
node tools/gate/gate.mjs . --config tools/gate/gate-config.json     # privacy, hygiene and licence gate
node tools/docs/gen-reference.mjs --check                           # docs/ERRORS.md and docs/ACCOUNTS.md up to date
protocol/generations/curve-first-1/build.sh --profile release       # executables, proofs, coverage (see docs/VERIFY.md)
conformance/run.sh                                                  # frozen conformance suite on the draft build (conformance/README.md)
node tools/qualify/qualify-upstream.mjs --lean-bin <dir>            # qualify the newest upstream commit as the next pin (tools/qualify/README.md)
```

LiteSVM tests and the local-validator rehearsal: [docs/VERIFY.md](docs/VERIFY.md) and [rehearsal/README.md](rehearsal/README.md). CI runs the same commands ([.github/workflows/ci.yml](.github/workflows/ci.yml)).

## Proposing a change

1. Open an issue first for anything larger than a fix, so the scope is agreed.
2. Keep one logical change per commit, with a conventional-commit subject (`fix(client): …`, `docs(spec): …`, `test(feed): …`).
3. Every commit carries a `Signed-off-by` line (`git commit -s`): the [Developer Certificate of Origin](https://developercertificate.org/) applies. By signing off you certify that you wrote the change or have the right to submit it under the Apache-2.0 licence of this repository.
<!-- REUSE-IgnoreStart -->
4. Every new file carries an SPDX header (`SPDX-License-Identifier: Apache-2.0`) or, for formats without comments, an entry in `REUSE.toml`; the gate checks this.
<!-- REUSE-IgnoreEnd -->
5. Add your name or pseudonym to [AUTHORS](AUTHORS) in your first pull request.
6. Run the commands above. A change to a generator must regenerate its outputs in the same commit.
7. Do not include private keys, RPC URLs with API keys, personal data or machine-specific paths; the gate refuses most of these.

## Style

English only. JavaScript is plain ES modules for Node.js without dependencies; prefer the standard library. Lean follows the conventions of Percolator Lean and lean-svm at the pinned commits. Documentation states the level of every claim (model, source definition, source semantics, compiled) and says what is not established.
