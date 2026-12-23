<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# PerpUp Protocol

[![CI](https://github.com/ganjathang/perpup-protocol/actions/workflows/ci.yml/badge.svg)](https://github.com/ganjathang/perpup-protocol/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

PerpUp lets anyone start a perpetual futures market for a Solana token. [Try it on Solana Devnet](https://perpup.fun) with test USDC.

## How a market opens

Buyers contribute USDC through a bonding curve and receive liquidity provider (LP) shares. When the curve reaches its target and the price checks pass, anyone can open the market.

LPs earn a share of trading fees and take the other side of trades. When traders profit, the pool can lose money. Shares locked against open positions remain exposed to gains and losses.

## Quick verify (read-only, no keys)

Open the [deployment record](docs/DEPLOYMENTS.md) and find the program IDs for your market. Follow the Explorer links to check that the programs have no upgrade authority. The record lists the hashes for checking the deployed bytes.

Existing positions stay with the programs they opened with.

## Architecture

[Percolator Lean](https://github.com/aeyakovenko/percolator-lean) supplies Core, Matcher and the Oracle Adapter. PerpUp adds FEED for prices and Launch for bonding curves and liquidity.

```mermaid
flowchart LR
  P[Price publisher] -- "signed pool observations" --> FEED
  subgraph PerpUp["PerpUp"]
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

## Lean proofs

What happens to rounding dust when the last holder claims a reset refund? The refund formula assigns that holder the entire remaining reserve. Lean checks this rule and the bound on each refund.

The [proofs](docs/PROOFS.md) cover selected source definitions and arithmetic. Use the [build instructions](docs/TOOLCHAINS.md) to check executable hashes separately.

## Security model (summary)

A single publisher signs the price observations. FEED checks freshness and agreement. Markets still rely on the publisher for accurate inputs. The issuer of Devnet USDC can freeze token accounts.

The programs have had an AI-assisted review but no external audit. Open positions can delay withdrawals. See the [trust assumptions](docs/TRUST.md) and [earlier exit paths](docs/EXITS.md).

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
