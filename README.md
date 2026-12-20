<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# PerpUp Protocol

[![CI](https://github.com/ganjathang/perpup-protocol/actions/workflows/ci.yml/badge.svg)](https://github.com/ganjathang/perpup-protocol/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

Permissionless perpetual-futures markets for Solana tokens, bootstrapped by bonding curves. Live Devnet app: **[perpup.fun](https://perpup.fun)**.

**Generation 2 (`v0.2.1-alpha`) · Solana Devnet · Five immutable programs.** Start with the [design specification](protocol/generations/g0002/DESIGN.md), [deployments](docs/DEPLOYMENTS.md#generation-2), [proofs](docs/PROOFS.md), [Lean 4 vs Rattle/AnTT comparison](docs/DUAL-PROVER-COMPARISON.md), [verification toolchains](docs/TOOLCHAINS.md), and [operating assumptions](docs/TRUST.md).

Anyone can open a curve for a token mint. Buyers supply Devnet USDC and receive LP shares. Once the target is met and two venues provide fresh, agreeing prices (direct USDC or two-hop WSOL + Meteora DLMM), anyone can trigger migration in one transaction. Launch manages the pool portfolio in Core with dynamic capacity scaling and forward-priced async LP deposits and redemptions. LPs earn the spread and a share of trading fees. They also bear losses when traders profit.

Underfunded curves below 5% of target can be reset permissionlessly after one hour with exact 0-fee holder refunds. When LPs redeem against open positions, locked portions stay exposed to pool gains and losses, and even a small open position can delay settlement until wind-down. Anyone can settle a lock epoch once reserves and pending residual checks pass. Each holder then collects the proceeds for their lots. Collection order does not affect the amount.

> [!WARNING]
> Devnet only. The programs have had an AI-assisted security review and no external audit. They run with Devnet USDC, which has no value. The $PERPUP spot token on Solana Mainnet is separate from this protocol and repository.

## Quick verify (read-only, no keys)

Requires Node.js 20 or newer. Nothing is signed or sent.

```sh
node client/perpup-g2.mjs info           # inspects Generation 2 (v0.2.1-alpha) Devnet program IDs and accounts
node tools/verify/verify-g1-devnet.mjs   # verifies the 5 immutable Generation 1 Devnet programs, DEX and vault
node tools/spec/check-spec.mjs           # validates the machine-readable Generation 1 specification
node tools/run-tests.mjs                 # offline unit and conformance format tests
bash conformance/antt/check.sh           # checks all 9 standalone AnTT modules (279 declarations)
```

For Generation 2, check exact on-chain program IDs, SHA-256 digests, byte sizes, deployed slots and `upgradeAuthority: null` in [`protocol/devnet/releases/2026-12-20-g0002-devnet.json`](protocol/devnet/releases/2026-12-20-g0002-devnet.json) and [docs/DEPLOYMENTS.md#generation-2](docs/DEPLOYMENTS.md#generation-2).

## Generation 2 architecture (`v0.2.1-alpha`)

Five immutable programs compiled with [lean-svm](https://github.com/aeyakovenko/lean-svm) (`be6aa017`). Core, Matcher and Oracle Adapter are used unmodified from [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) (commit `32532530`). Generation 2 adds two-hop WSOL + Meteora DLMM price feeds, a time-scaled on-chain circuit breaker, 24-byte observation pair digests, a single feed PDA per mint, permissionless underfunded curve resets below 5%, dynamic LP capacity scaling, and forward-priced async LP deposits and redemptions.

```mermaid
flowchart LR
  P[Price publisher] -- "signed pool observations" --> FEED
  subgraph PerpUp["PerpUp (Generation 2 · v0.2.1-alpha)"]
    Launch
    FEED
  end
  subgraph PL["Percolator Lean (unmodified)"]
    Core
    Matcher
    A[Oracle Adapter]
  end
  FEED -- "price feed" --> A --> Core
  FEED -- "price feed" --> Matcher
  Launch -- "graduate, pool & locked exits" --> Core
  Core -- "trading fees" --> Launch
  Launch -- "treasury share" --> T[Treasury]
```

| Program | Devnet address | Role |
| --- | --- | --- |
| Core | [`HckNq8nF…HigTt`](https://explorer.solana.com/address/HckNq8nFADzLS5t5yY69MM4pvkLR7TTtSfWZ7TVHigTt?cluster=devnet) | Clearing engine (unmodified Percolator Lean) |
| Oracle Adapter | [`9yCcG6uB…hYjFK`](https://explorer.solana.com/address/9yCcG6uB13RG5LhJhnJaEf3VURhZwbUg64ewFRHhYjFK?cluster=devnet) | Reads FEED and supplies marks to Core |
| Matcher | [`3PDDstG9…6FBM`](https://explorer.solana.com/address/3PDDstG97PoCNY3xrfRfuo5GSLiKb87ionPK989W6FBM?cluster=devnet) | Oracle-priced AMM matcher |
| FEED v2 | [`J1bFNZb6…1doy`](https://explorer.solana.com/address/J1bFNZb6rSKv885tyF63SjZUqAnNHe5yF2bpguSU1doy?cluster=devnet) | Direct USDC & two-hop WSOL + Meteora DLMM feed, circuit breaker |
| Launch v2 | [`2bg2RCeW…emie`](https://explorer.solana.com/address/2bg2RCeWSURhjnr74g7Vp9stUSnTmA1UifCNtnq9emie?cluster=devnet) | Curves, underfunded resets, forward-priced LP requests, locked exits |

Full program IDs, SHA-256 digests, byte sizes, deployed slots, DEX (`9jM8jmo3MMynhTn7wyAJydQPfq7bYx9YkWdDkpDJJsWn`) and authority-removal slots are in [docs/DEPLOYMENTS.md](docs/DEPLOYMENTS.md#generation-2) and [`protocol/devnet/releases/2026-12-20-g0002-devnet.json`](protocol/devnet/releases/2026-12-20-g0002-devnet.json).

## Dual verification: Lean 4 and Rattle / AnTT

**Lean today. Rattle next. We support both.** On 18 December 2026 the author of Percolator started porting Percolator's models and proofs to [AnTT](https://github.com/aeyakovenko/svm-antt), the proof checker of Anthropic's Rattle ([percolator-rattle](https://github.com/aeyakovenko/percolator-rattle)). PerpUp keeps the specification, conformance fixtures and ABI independent of any single compiler or proof checker ([docs/TOOLCHAINS.md](docs/TOOLCHAINS.md)).

| Layer | Checker | Scope |
| --- | --- | --- |
| Generation 2 source proofs | Lean 4.36.0 + `lean-svm` | `FeedProofs.lean` (16 theorems) and `LaunchProofs.lean` (12 theorems) with certified sBPF v3 lowering (`refinement: CERTIFIED`) |
| Standalone G1 arithmetic proofs | Lean 4.36.0 | `Settlement.lean` (9 theorems) and `FeeCarry.lean` (3 theorems) — run in CI |
| Full G1 proof replay | Lean 4.36.0 | 26 named G1 statements + 19 pinned upstream Core/Matcher/Adapter statements via [`tools/verify/replay-g1.py`](tools/verify/replay-g1.py) |
| AnTT fixture & model checks | Rattle AnTT + `svm-antt` | **279 declarations admitted, 0 rejections, 0 holes** in 0.66 s median — `CollectModel.antt` + 8 G1 `CollectLocked` fixtures reusing `svm-antt` SPL `TransferChecked`, `ReopenModel.antt` + 2 `Reopen` fixtures (`curve-first-1`), and four Generation 2 reference models with 35 `refl` checks and 31 universal theorems — runs in CI (`antt-check`, [`conformance/antt/README.md`](conformance/antt/README.md), [`docs/DUAL-PROVER-COMPARISON.md`](docs/DUAL-PROVER-COMPARISON.md)) |
| Conformance suite | LiteSVM (Rust) | 68 frozen `curve-first-1` fixtures, 4 upstream `percolator-rattle` Core `RefreshLeg` vectors, and 30 G1 draft vectors ([`conformance/README.md`](conformance/README.md)) |

> [!NOTE]
> Proofs check models or Lean source definitions, **not** compiled sBPF executables. The `lean-svm` compiler is not verified, and Rattle does not yet have an sBPF backend. Executable correspondence and runtime behavior are checked separately via LiteSVM and on-chain byte verification.

Check the standalone G1 specification, arithmetic proofs, and full 9-module AnTT suite locally (Node.js and Lean 4.36.0; `check.sh` also requires `git`, `tar`, and Rust `nightly-2026-08-15` unless `ANTT_BIN` is set):

```sh
node tools/spec/check-spec.mjs
node --test tools/spec/check-spec.test.mjs
lean -DwarningAsError=true protocol/generations/g0001/proofs/Settlement.lean
lean -DwarningAsError=true protocol/generations/g0001/proofs/FeeCarry.lean
bash conformance/antt/check.sh           # fetches pinned Rattle + svm-antt, builds antt if needed, checks all 9 .antt modules (279 declarations)
```

### Reproduce the Generation 1 local draft

Use the pinned toolchain and a clean checkout of Percolator Lean (`7bc56732ce90baa74456ec210df8f95dc397211b`). See the [Launch build](protocol/generations/g0001/sources/launch/README.md) and [FEED build](protocol/generations/g0001/sources/feed/README.md). The following example uses public synthetic identities for local replay only. Never fund or deploy these addresses.

```sh
export LEAN_SVM_DIR="$UPSTREAM/.lake/packages/lean-svm"
src=protocol/generations/g0001/sources
OUT="$(mktemp -d)"
export CORE_ID=11111111111111111111111111111112
export FEED_ID=11111111111111111111111111111113
export LAUNCH_ID=5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV
export QUOTE_MINT=4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
export FEED_ELF="$OUT/perpup_feed.so" LAUNCH_ELF="$OUT/launch.so"
cat > "$OUT/draft.json" <<EOF
{
  "cluster": "devnet",
  "genesisHash": "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
  "quoteMint": "$QUOTE_MINT",
  "identities": {
    "CORE_PROGRAM": "$CORE_ID",
    "FEED_PROGRAM": "$FEED_ID",
    "MATCHER_PROGRAM": "11111111111111111111111111111114",
    "ADAPTER_PROGRAM": "11111111111111111111111111111115",
    "DEX": "11111111111111111111111111111116",
    "TREASURY_OWNER": "11111111111111111111111111111117"
  }
}
EOF
bash "$src/feed/build-feed.sh" "$UPSTREAM" "$OUT" draft
bash "$src/launch/build-launch.sh" "$OUT/draft.json" "$LAUNCH_ELF"
```

Continue in the same shell with the [draft replay commands](conformance/README.md#generation-1-draft-cases).

## Security model (summary)

The short version; [docs/TRUST.md](docs/TRUST.md) has the full one.

- **Immutable and permissionless.** No key can upgrade, pause or reconfigure the deployed programs. Every user action and recovery path is callable by anyone ([docs/EXITS.md](docs/EXITS.md)).
- **One trusted price publisher.** A Devnet program cannot read Mainnet pools, so prices are signed by a single publisher key compiled into FEED. FEED checks signature, freshness and cross-venue agreement, not publisher honesty.
- **Quote token freeze authority.** Devnet USDC has an issuer freeze authority that no program can override.
- **Proofs are not about the executables.** See [docs/PROOFS.md](docs/PROOFS.md) for what each proof level establishes and what remains open.

Report vulnerabilities to security@perpup.fun; see [SECURITY.md](SECURITY.md).

## Repository layout

```
protocol/
  upstream-pins.json            pinned commits of Percolator Lean and lean-svm
  generations/g0002/            Generation 2 (v0.2.1-alpha): design, spec, sources, Lean 4 proofs
  generations/g0001/            Generation 1 (v0.2.0-alpha): spec, CPI contracts, sources, proofs, byte-match test
  generations/curve-first-1/    Historical 7-program pre-release (retained for exits & regression tests)
  devnet/releases/              release manifests (Generation 2, Generation 1 and curve-first-1)
client/                         command-line clients (perpup-g2.mjs for G2, perpup.mjs for curve-first-1)
conformance/                    tool-neutral conformance suite, upstream vectors, and AnTT pilots
rehearsal/                      end-to-end runs on a local validator
tools/                          test runner, spec checker, on-chain verifiers, build & proof replay
docs/                           specification, deployments, trust model, proofs, toolchains
```

## Documentation

| Document | Content |
| --- | --- |
| [g0001/SPEC.md](protocol/generations/g0001/SPEC.md) | Generation 1 specification (layouts, lifecycle, locked exits, guarantees) |
| [g0001/CPI.md](protocol/generations/g0001/CPI.md) | Generation 1 CPI contracts with Percolator Lean |
| [DEPLOYMENTS.md](docs/DEPLOYMENTS.md) | Program IDs, SHA-256 hashes, byte sizes and slots per generation |
| [PROOFS.md](docs/PROOFS.md) | Proof inventory, levels, replay commands and AnTT pilot scope |
| [TOOLCHAINS.md](docs/TOOLCHAINS.md) | Lean 4 and Rattle/AnTT status and toolchain-independence strategy |
| [DUAL-PROVER-COMPARISON.md](docs/DUAL-PROVER-COMPARISON.md) | Empirical side-by-side comparison of Lean 4.36.0 and Rattle/AnTT on Generation 2 invariants |
| [TRUST.md](docs/TRUST.md) | Trust assumptions and known limits |
| [EXITS.md](docs/EXITS.md) | Recovery paths |
| [VERIFY.md](docs/VERIFY.md) | Reproducible builds and test setup |

## Earlier generations (`v0.2.0-alpha` and `curve-first-1`)

Deployed programs are immutable, so each generation lives in its own directory under [`protocol/generations/`](protocol/generations/) with its own program IDs and manifest. Earlier positions exit through the programs they were opened in.

Generation 1 (`v0.2.0-alpha`, 5 immutable Devnet programs: Core `Hrw6sDYc…1grY5`, Adapter `C3TcSMTQ…rSeC`, Matcher `CCn2RaUX…aHRz`, FEED `SoQcJwFn…Mnux`, Launch `HaajrpGp…juHS`, DEX `aniXDYsDUsexrEEQZaSJYBQxn2c4PfLtHPBAZwrDRJ1`) remains live for existing holders; see [docs/DEPLOYMENTS.md#generation-1](docs/DEPLOYMENTS.md#generation-1) and [`protocol/devnet/releases/2026-12-19-g0001-devnet.json`](protocol/devnet/releases/2026-12-19-g0001-devnet.json).

The preceding 7-program internal pre-release (`curve-first-1`, with separate Vault and fee-splitter programs) remains on Devnet and is retained for regression testing and existing holders:

```sh
node tools/verify/verify-devnet.mjs                                              # verify the 7 historical Devnet programs
node client/perpup.mjs curve JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN         # read a curve-first-1 curve
protocol/generations/curve-first-1/build.sh --profile release                    # reproducible cold build (~22 min on 12 cores)
node tools/verify/compare-build.mjs protocol/.build/generations/curve-first-1/build-receipt.json
```

See [docs/DEPLOYMENTS.md](docs/DEPLOYMENTS.md#curve-first-1), [docs/SPECIFICATION.md](docs/SPECIFICATION.md), and [conformance/README.md](conformance/README.md) for the historical 68-fixture suite.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) and the [code of conduct](CODE_OF_CONDUCT.md). Released generations are immutable; program changes go into a new generation.

## Licence

[Apache-2.0](LICENSE). Percolator Lean and lean-svm are Apache-2.0 works of their authors, see [NOTICE](NOTICE). The PerpUp name and logo are not covered by the licence.
