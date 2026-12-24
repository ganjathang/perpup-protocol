<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Protocol changes ship as new generations; a released generation's programs never change, so later entries for the same generation cover documentation, tests and tooling only.

## v0.3.0-alpha

Generation 3 (`g0003`) on Solana Devnet. See [addresses and hashes](docs/DEPLOYMENTS.md), [proofs](docs/PROOFS.md#generation-3) and [known limits](docs/TRUST.md#generation-3).

- **Five programs instead of two.** Curve, Verifier, Wrapper and Register share the work of the former Launch program, next to FEED. A new release can bring another Wrapper and Verifier, while open pools stay with theirs. Core, Matcher and Oracle Adapter are unmodified Percolator Lean at `6655750b`.
- **A pool for any coin.** A coin needs no account on Devnet to get a pool. A full curve freezes, and anyone can reopen it after 600 seconds.
- **Deposits and withdrawals.** When priced in an active market, they use a newer price and respect your minimum.
- **Proofs a user can ask for.** Ten questions with answers, limits and links to the Lean theorems. ProofTab checks them in your browser.
- **Simulator suites.** Every case runs the compiled programs and is compared with a recorded result.
- **Client library.** Addresses, account decoders and instruction builders in JavaScript.
- **Rebuild from source.** One command builds all eight programs and compares them byte for byte with Devnet ([docs/VERIFY.md](docs/VERIFY.md)).

## Unreleased

Planned tag: `v0.2.0-alpha`. First public source release, Generation 1 (`g0001`). The five programs were deployed on Solana Devnet on 19 December 2026. See [addresses and slots](docs/DEPLOYMENTS.md#generation-1) and [proof scope](docs/PROOFS.md#generation-1). Full live web acceptance remains pending.

### Internal Devnet pre-release (curve-first-1)

- **Launch**: bonding curve per token mint, single-transaction migration into a Percolator market, LP claims after migration.
- **FEED**: Ed25519-signed price observations of Mainnet pools, two-venue aggregation into a Pyth-layout market feed.
- **Fee splitter**: trading fees split between LP capital and the treasury under the pre-release terms.
- **Core, Vault, Matcher, Oracle Adapter**: Percolator Lean at `f8be70ef`, unmodified.
- Terms: target 500 USDC net, curve fee 0.95 %, trading fee 30 bps on opening sides, reopen 600 s after a freeze, staleness limit 2,667 slots ([specification](docs/SPECIFICATION.md)).
- Deployed on Solana Devnet on 17 December 2026 with the upgrade authority removed ([deployments](docs/DEPLOYMENTS.md)).

### Repository

- Reproducible build of all seven executables with replay of the upstream proofs ([docs/VERIFY.md](docs/VERIFY.md)).
- Source-level Lean proofs for Launch, FEED and the fee splitter ([docs/PROOFS.md](docs/PROOFS.md)).
- Upstream qualification tool: decides whether a Percolator Lean commit may become the pin of a new generation (build, proof replay, certified executables, ABI drift, PerpUp tests and compute costs against the previous pin) ([tools/qualify](tools/qualify/README.md)).
- Command-line client, on-chain verifier, local-validator rehearsal, publisher logic, generated account and error reference, CI.
- Draft specification of Generation 1 (`g0001`), the hardened successor of `curve-first-1`: normative text, machine-readable terms, layouts, instructions, errors, CPI contracts and numbered guarantees, with a validator ([protocol/generations/g0001/SPEC.md](protocol/generations/g0001/SPEC.md)). No program is built from it yet.
- Conformance suite ([conformance/README.md](conformance/README.md)): a tool-neutral fixture format, a LiteSVM runner, 68 frozen fixtures of the curve-first-1 programs (63 recorded from the existing LiteSVM tests, 5 derived from the specification) and an adapter boundary for implementations that are not executables, so that programs built with another toolchain can qualify against unchanged fixtures.

### Changed since the deployed build

None of these changes reaches the compiler; the release build reproduces the deployed hashes.

- `build.sh` accepts relative paths in `CURVE_FIRST_GENERATION_JSON` and `CURVE_FIRST_WORK_DIR`, and removes a stale build receipt before overwriting the executables.
- Publisher: a zero-byte write of the reservation file is an error instead of a retry loop; an unreadable Mainnet snapshot is reported once, as a skipped round. The published publisher omits the operator's Devnet reserve-floor check, and its constants module keeps only the pool-layout fields it reads.
- Command-line tools resolve symbolic links when deciding whether they are the main module. Before, a tool started through a symlinked path exited 0 without doing anything. The gate and the test runner now fail when they find nothing to check.
- Source comments that pointed to internal documents were reworded ([docs/PROVENANCE.md](docs/PROVENANCE.md)).
- Client: by default `claim` is built only for a flat vault portfolio. While the vault holds a position, or has unsettled PnL in wind-down or after resolution, the command refuses and prints the holder's options instead of sending a claim that cannot succeed or that forfeits PnL (`--forfeit-pnl` overrides the latter; in an active market unsettled PnL of a flat vault is printed and the claim goes ahead; `--with-legs` stays the manual 22-account form and skips these checks). Refusals of the programs are explained by code. `buy` no longer announces a freeze on a reopened curve and stops on a curve that is not open or already at the target, `sell` quotes a zero-output sale as fee 0, the `resolve-market` preview lists the steps the run attempts, and dry runs print compute units.
- Documentation: the limits of a claim against an open vault position ([docs/EXITS.md](docs/EXITS.md) C; the binding one is Vault 510, five times the initial margin stays in the vault; Core 108 and 107 are checked before it), the transaction a holder builds by hand in that case, and what each transaction loads from the lookup table ([docs/DEPLOYMENTS.md](docs/DEPLOYMENTS.md)).
