<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation `curve-first-1`

Sources, build, proofs and tests of the generation deployed on Solana Devnet ([deployments](../../../docs/DEPLOYMENTS.md#curve-first-1)). [`build.sh`](build.sh) reproduces the deployed executables byte for byte.

| Path | What it is |
| --- | --- |
| [`build.sh`](build.sh) | The build: pins, upstream fetch and verification, upstream proof replay, the four upstream programs, the three PerpUp programs from one identity set, proof coverage, build receipt. Profiles `release` (the deployed identities) and `draft` (fixture identities for tests) |
| [`generation.json`](generation.json) | The frozen build input of the release (status `built`): pins, toolchains, terms, program ids, expected hashes. The deployed record is the [release manifest](../../devnet/releases/2026-12-17-curve-first-1-devnet.json) |
| [`sources/launch/`](sources/launch/README.md), [`sources/feed/`](sources/feed/README.md), [`sources/fee-splitter/`](sources/fee-splitter/README.md) | The three PerpUp programs, their constant generators, proofs and LiteSVM tests |
| [`sources/upstream/`](sources/upstream/README.md) | How Core, Vault, Matcher and Oracle Adapter are built from upstream, unmodified |
| [`publisher/`](publisher/README.md) | The publisher's policy logic (no deployment or key handling) |
| [`release/`](release/rehearse-lib.mjs) | The pure instruction builders and curve arithmetic of the release rehearsal, reused by the client and the outsider rehearsal |
| [`rehearsal/launch/`](rehearsal/launch/launch_tests.rs), [`rehearsal/sizing/`](rehearsal/sizing/migration_sizing.rs) | LiteSVM tests of the Launch against the upstream executables (with [`audit_repro_tests.rs`](rehearsal/launch/audit_repro_tests.rs): regression tests that pin the findings of this generation's AI-assisted security review), and the single-transaction migration sizing |
| [`proof-coverage.mjs`](proof-coverage.mjs), [`proof-source-audit.mjs`](proof-source-audit.mjs), [`proof-coverage-exclusions.json`](proof-coverage-exclusions.json) | Proof coverage gate and source lint run by `build.sh` |
| [`draft-manifest.fixture.mjs`](draft-manifest.fixture.mjs) | Derives the draft-state manifest for tests and the draft build |

Build, verification and timing: [docs/VERIFY.md](../../../docs/VERIFY.md). Toolchain pins: `../../upstream-pins.json` (`released.curveFirst1`), [`../rust-toolchain.toml`](../rust-toolchain.toml), Lean 4.36.0. Build output goes to `protocol/.build/generations/curve-first-1/` (git-ignored).
