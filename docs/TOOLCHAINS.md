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
| Machine-readable specification: layouts, encodings, constants, errors in check order, numbered guarantees | In progress for the next generation |
| Tool-neutral conformance suite: frozen fixtures (inputs, account snapshots, expected outputs or errors) that every implementation and every model has to pass | In progress |
| CPI contracts with the Percolator programs, pinned to executable hashes | In progress |
| First PerpUp handler checked in AnTT against the same fixtures | Planned. Not started |
| Programs compiled from Rattle | Not possible today: Rattle has no sBPF backend |

## How a switch works

1. The specification and the guarantees say what the programs must do, without reference to a tool. (Upstream calls the numbered statements "user promises". We call them guarantees.)
2. The conformance suite decides whether an implementation or a model does it. A new toolchain qualifies by passing the unchanged suite.
3. Each guarantee is stated once, apart from the proofs that establish it, so it can be proved again in another checker.
4. Clients, the publisher and the verifier depend only on the ABI and on the generation manifest, which names the toolchain and the compiler.

Programs are immutable, so a switch never changes a deployed generation. It applies to the next one.

## What we do not claim

We have no AnTT or Rattle proofs today, and nothing here is checked by two proof systems. A first AnTT check of our own code is planned and not started. This page is updated when that changes.
