<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# PerpUp Protocol

[![CI](https://github.com/ganjathang/perpup-protocol/actions/workflows/ci.yml/badge.svg)](https://github.com/ganjathang/perpup-protocol/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

**[perpup.fun](https://perpup.fun) · [ProofTab](https://prooftab.perpup.fun/) · [Docs](https://perpup.fun/docs/) · [PerpUp Labs](https://github.com/ganjathang/perpup-labs)**

PerpUp lets anyone start a perpetual futures market for a Solana token. [Try it on Solana Devnet](https://perpup.fun) with test USDC.

This branch holds the released programs. The next version is being built on [`next`](https://github.com/ganjathang/perpup-protocol/tree/next); its [task list](https://github.com/ganjathang/perpup-protocol/issues/26) shows what is done and what is open.

## How a market opens

Buyers contribute USDC through a bonding curve and receive liquidity provider (LP) shares. When the curve reaches its target and the price checks pass, anyone can open the market. Deposits and withdrawals priced in an active market use a newer price and respect your minimum.

A coin needs no account on Devnet to get a pool. While a curve fills, buyers can sell back. A full curve freezes until its market opens, and if that takes longer than ten minutes anyone can reopen it.

LPs earn a share of trading fees and take the other side of trades. When traders profit, the pool can lose money. Shares locked against open positions remain exposed to gains and losses.

## Quick verify (read-only, no keys)

[ProofTab](https://prooftab.perpup.fun/) compares the published program files with Solana in your browser. To do it by hand, open the [deployment record](docs/DEPLOYMENTS.md) and find the program IDs for your market. Follow the Explorer links to check that the programs have no upgrade authority. The record lists the hashes for checking the deployed bytes. You can also [rebuild the programs from source](docs/VERIFY.md) and compare them byte for byte.

Existing positions stay with the programs they opened with.

## Architecture

[Percolator Lean](https://github.com/aeyakovenko/percolator-lean) supplies Core, Matcher and the Oracle Adapter. PerpUp adds five programs: Curve for the bonding curve, FEED for prices, Verifier for the checks before a market opens, Wrapper for the pool, and Register for the list of releases.

```mermaid
flowchart LR
  P[Price publisher] -- "signed pool observations" --> FEED
  subgraph PerpUp["PerpUp"]
    Curve
    Verifier
    Wrapper
    FEED
  end
  subgraph PL["Percolator Lean (unmodified)"]
    Core
    Matcher
    A[Oracle Adapter]
  end
  FEED -- "price feed" --> A --> Core
  FEED -- "price feed" --> Matcher
  Curve -- "full curve" --> Wrapper
  Wrapper -- "asks before opening" --> Verifier
  Wrapper -- "opens the market, holds the pool" --> Core
  Core -- "trading fees" --> Wrapper
  Wrapper -- "treasury share" --> T[Treasury]
```

## Lean proofs

Can someone take my money? Is my payout sent to me? Can a sale pay out less than its minimum? The [proofs](docs/PROOFS.md) answer ten such questions, each with its limits.

You can check them yourself. [ProofTab](https://prooftab.perpup.fun/) runs the check in your browser, with nothing to install. With Lean on your machine, use the [build instructions](docs/TOOLCHAINS.md).

The proofs cover Lean functions and models. We compare the compiled programs with the deployed bytes.

## Security model (summary)

A single publisher signs the price observations. FEED checks freshness and agreement. Markets still rely on the publisher for accurate inputs. The issuer of Devnet USDC can freeze token accounts.

The programs have had an AI-assisted review but no external audit. Open positions can delay withdrawals, and short-term deposits can raise a pool's trading limit. The [trust assumptions](docs/TRUST.md) explain the known limits.

## Repository layout

| Directory | Contents |
| --- | --- |
| [Protocol sources](protocol/generations/) | Designs, terms, source and Lean proofs |
| [Releases](protocol/devnet/releases/) | Devnet manifests and deployment records |
| [Client](client/) | Command-line tools |
| [Conformance](conformance/README.md) | Fixtures and executable tests |
| [Rehearsal](rehearsal/) | Local validator runs |

An earlier experiment is archived with its [fixtures](conformance/antt/README.md) and [report](docs/DUAL-PROVER-COMPARISON.md).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md), the [code of conduct](CODE_OF_CONDUCT.md) and [security reporting instructions](SECURITY.md).

## Licence

[Apache-2.0](LICENSE). Percolator Lean and lean-svm are Apache-2.0 works of their authors, see [NOTICE](NOTICE). The PerpUp name and logo are not covered by the licence.
