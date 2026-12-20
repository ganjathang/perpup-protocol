<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Verification toolchains

**Lean today. Rattle next. We will do both.**

PerpUp will support both toolchains: Lean, which everything deployed is built with, and Rattle, which the author of Percolator has started porting Percolator to. This page says what exists today and how we get there.

PerpUp's programs are written in Lean 4, compiled to sBPF with [lean-svm](https://github.com/aeyakovenko/lean-svm) and proved in Lean ([PROOFS.md](PROOFS.md) says what each proof covers). On 18 December 2026 the author of Percolator started porting its models and proofs to [AnTT](https://github.com/aeyakovenko/svm-antt), the proof checker of Anthropic's Rattle ([percolator-rattle](https://github.com/aeyakovenko/percolator-rattle)). We build so that we can move with it: the compiler and the proof checker are replaceable parts, and the protocol's behaviour is defined independently of both. Everything deployed runs on Devnet with test funds only.

## Where we are

| Part | Status |
| --- | --- |
| Lean 4 programs, lean-svm certified compilation, Lean proofs | In use. Everything deployed is built this way |
| Machine-readable specification: layouts, encodings, constants, errors in check order, numbered guarantees | In use for Generation 1 ([`protocol/generations/g0001/spec/`](../protocol/generations/g0001/spec/), checked by `tools/spec/check-spec.mjs`) |
| Tool-neutral conformance suite: frozen fixtures (inputs, account snapshots, expected outputs or errors) that every implementation and every model has to pass | In use (68 frozen `curve-first-1` fixtures, 4 upstream `percolator-rattle` Core `RefreshLeg` vectors, and 30 Generation 1 draft vectors for `Aggregate`, `AssertPosition` and `CollectLocked`; [`conformance/README.md`](../conformance/README.md)) |
| CPI contracts with the Percolator programs, pinned to executable hashes | In use for Generation 1 ([`CPI.md`](../protocol/generations/g0001/CPI.md), `spec/cpi.json`, [`2026-12-19-g0001-devnet.json`](../protocol/devnet/releases/2026-12-19-g0001-devnet.json)) |
| First PerpUp handlers checked in AnTT against the same fixtures | **Checked (20 December 2026) and wired into CI (`antt-check`):** 279 declarations admitted, 0 rejections, 0 holes in 0.66 s median against pinned Rattle checker `3237c149` and `svm-antt` `c2e6cc17` — `CollectModel.antt` + 8 Generation 1 `CollectLocked` fixtures, `ReopenModel.antt` + 2 `Reopen` fixtures (`curve-first-1`), and four Generation 2 reference models with 35 concrete `refl` checks and 31 universal theorems. Reproduce with `bash conformance/antt/check.sh` ([`conformance/antt/README.md`](../conformance/antt/README.md), [`DUAL-PROVER-COMPARISON.md`](DUAL-PROVER-COMPARISON.md)) |
| Programs compiled from Rattle | Not possible today: Rattle has no sBPF backend |

## How a switch works

1. The specification and the guarantees say what the programs must do, without reference to a tool. (Upstream calls the numbered statements "user promises". We call them guarantees.)
2. The conformance suite decides whether an implementation or a model does it. A new toolchain qualifies by passing the unchanged suite.
3. Each guarantee is stated once, apart from the proofs that establish it, so it can be proved again in another checker.
4. Clients, the publisher and the verifier depend only on the ABI and on the generation manifest, which names the toolchain and the compiler.

Programs are immutable, so a switch never changes a deployed generation. It applies to the next one.

## What we do not claim

The AnTT checks cover standalone reference models and fixtures (`Reopen`, Generation 1 `CollectLocked`, and four Generation 2 models with 35 concrete `refl` checks and 31 universal theorems over unbounded `ℕ`) under the normal checker kernel — not an independent slow-kernel replay, `UInt64` bit-width overflow safety, full end-to-end equivalence across all Launch/FEED handlers, or equivalence with compiled sBPF binaries. See [DUAL-PROVER-COMPARISON.md](DUAL-PROVER-COMPARISON.md) for exact measurements and scope boundaries. Executable replay is covered separately by LiteSVM and on-chain byte verification.
