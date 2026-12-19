<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# PerpUp Protocol

Permissionless perpetual-futures markets for Solana tokens, bootstrapped by bonding curves.

**Generation 1 · Solana Devnet · v0.2.0-alpha**. Start with the [specification](protocol/generations/g0001/SPEC.md), [five immutable deployments](docs/DEPLOYMENTS.md#generation-1), [proof replay](docs/PROOFS.md#generation-1) and [operating assumptions](docs/TRUST.md#generation-1). Earlier experimental generations ran on Devnet during development. Their sources remain here for regression testing and existing holders.

Anyone can open a curve for a token mint. Buyers supply Devnet USDC and receive LP shares. Once the target is met and two venues provide fresh, agreeing prices, anyone can trigger migration in one transaction. Launch manages the pool portfolio in Core. LPs earn the spread and a share of trading fees. They also bear losses when traders profit.

When LPs redeem, some shares may stay locked to back existing positions. The locked portion stays at risk. Even a small position can delay payout until wind-down. Anyone can settle a lock epoch once the pool is flat and no profit is pending. Each holder then collects the proceeds for their lots. Collection order does not affect the amount.

> [!WARNING]
> Devnet only. The programs have had an AI-assisted security review and no external audit. They run with Devnet USDC, which has no value. The $PERPUP spot token on Solana Mainnet is separate from this protocol and repository.

## Generation 1

The design uses [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) Core, Matcher and Oracle Adapter unchanged. Launch manages curves, trading-fee distribution and the pool. FEED combines two price observations from a single publisher. [lean-svm](https://github.com/aeyakovenko/lean-svm) compiles the on-chain Lean sources. [Trust assumptions](docs/TRUST.md) include the single publisher and the collateral issuer.

Check the specification and run the [locked settlement](protocol/generations/g0001/proofs/Settlement.lean)
and [fee carry](protocol/generations/g0001/proofs/FeeCarry.lean) arithmetic proofs
with Node.js and Lean 4.36.0. The fee proof covers arbitrary partitions before
resolution, assuming exact integer arithmetic. It makes no claim about the
ordering of settlement and resolution.

```sh
node tools/spec/check-spec.mjs
node --test tools/spec/check-spec.test.mjs
lean protocol/generations/g0001/proofs/Settlement.lean
lean protocol/generations/g0001/proofs/FeeCarry.lean
```

The proof assumes the lots partition the epoch and are each collected once. It shows that the payouts sum to the amount withdrawn in any collection order and bounds the rounding error per lot. Account checks, settlement availability and executable behavior require separate verification.

### Reproduce the local draft

Use the pinned toolchain and a clean checkout of Percolator Lean. See the
[Launch build](protocol/generations/g0001/sources/launch/README.md) and
[FEED build](protocol/generations/g0001/sources/feed/README.md). The following
example uses public synthetic identities for local replay only. Never fund or
deploy these addresses. Set `UPSTREAM` to the built upstream checkout and put
the [conformance runner](conformance/README.md) on PATH.

```sh
export LEAN_SVM_DIR="$UPSTREAM/.lake/packages/lean-svm"
src=protocol/generations/g0001/sources
OUT="$(mktemp -d)"
export CORE_ID=11111111111111111111111111111112
export FEED_ID=11111111111111111111111111111113
export LAUNCH_ID=5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV
export QUOTE_MINT=4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
export FEED_ELF="$OUT/perpup_feed.so" LAUNCH_ELF="$OUT/perpup_launch.so"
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
The 30 synthetic cases cover Aggregate, AssertPosition and CollectLocked.
They do not exercise a live publisher, market lifecycle or deployment.

**Lean today. Rattle next. We will do both.** On 18 December 2026 the upstream author started porting Percolator's models and proofs to AnTT, the proof checker of Anthropic's Rattle. PerpUp will support both toolchains. Today everything is Lean, and we have no AnTT or Rattle proof yet. We build so that the compiler and the proof checker stay replaceable: see [verification toolchains](docs/TOOLCHAINS.md).

Percolator Lean and lean-svm are pinned in [`protocol/upstream-pins.json`](protocol/upstream-pins.json), the transitive packages in Percolator Lean's `lake-manifest.json`. The build verifies every checkout. No upstream source is vendored: the build fetches it. Licences and exact commits are in [NOTICE](NOTICE).

## Internal pre-release architecture (curve-first-1)

```mermaid
flowchart LR
  P[Price publisher] -- "signed pool observations" --> FEED
  subgraph PerpUp
    Launch
    FEED
    S[Fee splitter]
  end
  subgraph PL["Percolator Lean (unmodified)"]
    Core
    Vault
    Matcher
    A[Oracle Adapter]
  end
  FEED -- "price feed" --> A --> Core
  FEED -- "price feed" --> Matcher
  Launch -- "Graduate: create market" --> Core
  Launch -- "deposit reserve, LP claims" --> Vault
  Vault -- "LP capital" --> Core
  Core -- "trading fees" --> S
  S -- "Pool share" --> Core
  S -- "Remainder" --> T[Treasury]
```

| Program | Source | Role |
| --- | --- | --- |
| Launch | [`sources/launch/`](protocol/generations/curve-first-1/sources/launch/README.md) | Bonding curve per token mint, single-transaction migration into a market, LP claims after migration |
| FEED | [`sources/feed/`](protocol/generations/curve-first-1/sources/feed/README.md) | Verifies Ed25519-signed observations of Mainnet pools and aggregates two venues into a Pyth-layout price feed |
| Fee splitter | [`sources/fee-splitter/`](protocol/generations/curve-first-1/sources/fee-splitter/README.md) | Settles a market's trading fees: split between LP capital and the treasury |
| Core, Vault, Matcher, Oracle Adapter | [Percolator Lean](protocol/generations/curve-first-1/sources/upstream/README.md) | Perpetual-futures engine, used as is |

A curve moves through three phases:

1. **Open.** Constant-product curve with virtual reserves. Buy and sell at any time; each trade pays the curve fee.
2. **Frozen.** The buy that reaches the target freezes the curve until it migrates. If it does not migrate within 600 seconds, anyone can reopen it and holders can sell. A reopened curve freezes again only through a buy that carries valid price evidence.
3. **Graduated.** `Graduate` checks two fresh, agreeing price records from different venues, then creates the market, vault, matcher and adapter state through CPI and deposits the whole reserve. Shares are redeemed with `Claim`.

No program has an upgrade authority, and the three PerpUp programs have no administrator, pause switch or runtime configuration. Launch initialises and configures each market's Percolator accounts once, signing as the curve's PDA. Generation-wide identities (the other programs, DEX, quote mint, treasury owner, publisher) are compiled in; curve and user accounts are derived or passed at run time. The complete rules are in the [specification](docs/SPECIFICATION.md).

### Generations

Deployed programs are immutable, so the protocol evolves in generations. A generation is a self-contained directory under [`protocol/generations/`](protocol/generations/) with its sources, build script, proofs and tests, deployed under its own program ids with its own release manifest. A new generation never changes an earlier one, and positions exit through the programs of the generation they were opened in. [docs/DEPLOYMENTS.md](docs/DEPLOYMENTS.md) lists the deployed generations.

## Check the internal pre-release

Requires Node.js 20 or newer. These commands read only; nothing is signed or sent.

```sh
node tools/run-tests.mjs                 # offline unit tests
node tools/verify/verify-devnet.mjs      # deployed bytes match the release manifest, upgrade authority is none
node client/perpup.mjs curve JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN   # read a live curve
```

The [client](client/README.md) covers the curve lifecycle, LP claims, the fee crank and the wind-down (open, buy, sell, reopen, graduate, crank, resolve, claim). It does not build trades or price observations. It has no dependencies, simulates by default and sends only with `--send`.

## Build the internal pre-release

```sh
GEN=protocol/generations/curve-first-1
$GEN/build.sh --profile release
node tools/verify/compare-build.mjs protocol/.build/generations/curve-first-1/build-receipt.json
```

`build.sh` fetches and verifies the pinned upstream checkouts, replays Percolator's proofs, compiles the four upstream programs and compares them with upstream's certified digests, checks the PerpUp proofs, compiles the three PerpUp programs and writes a build receipt. The executables are reproducible byte for byte: `compare-build.mjs` compares the seven hashes in the build receipt with the release manifest, and `verify-devnet.mjs --elf-dir` compares the built files with the bytes on chain.

Supported hosts are macOS arm64 and Linux x86_64. A cold build takes about 22 minutes on 12 cores and needs about 11 GB of memory and 6 GB of disk. Requirements and details: [docs/VERIFY.md](docs/VERIFY.md).

## Test

```sh
# Unit tests (Node.js only)
node tools/run-tests.mjs

# Program tests in LiteSVM against the real upstream executables (Lean, Rust nightly)
node rehearsal/draft-manifest.mjs --out draft.json
CURVE_FIRST_GENERATION_JSON=draft.json $GEN/build.sh --profile draft --test --launch-test
$GEN/sources/feed/test.sh

# The frozen conformance suite (68 fixtures) on the draft executables, see conformance/README.md
conformance/run.sh

# End to end on a local validator (Agave 4.3.x)
node rehearsal/rehearse.mjs --profile draft
```

The draft profile builds the same sources with fixture identities, so that tests can sign as the publisher. Details: [docs/VERIFY.md](docs/VERIFY.md#tests) and [rehearsal/README.md](rehearsal/README.md). CI runs the unit tests, the program tests and the release build with the hash comparison ([ci.yml](.github/workflows/ci.yml)).

## Repository layout

```
protocol/
  upstream-pins.json            pinned commits of Percolator Lean and lean-svm
  generations/<id>/
    build.sh                    the build
    generation.json             build input: terms, pins, program ids
    sources/launch/             Launch program, proofs
    sources/feed/               FEED program, proofs, tests
    sources/fee-splitter/       fee splitter program, proofs, tests
    sources/upstream/           how the four Percolator programs are built
    publisher/                  price publisher: selection, validation and signing policy
    rehearsal/                  LiteSVM tests of Launch, migration sizing
  devnet/releases/              release manifests
client/                         command-line client and library
rehearsal/                      end-to-end runs on a local validator
conformance/                    tool-neutral conformance suite: fixture format, runner, frozen fixtures, adapters
tools/                          test runner, on-chain verifier, build comparison, reference generator
docs/                           specification and reference
```

## Internal pre-release security model

The short version; [docs/TRUST.md](docs/TRUST.md) has the full one.

- **Immutable and permissionless.** No key can change, pause or configure the programs. Every user action and every recovery path (sell, reopen, wind-down, resolve, claim) is callable by anyone. [docs/EXITS.md](docs/EXITS.md) documents each path.
- **One trusted price publisher.** A Devnet program cannot read Mainnet pools, so prices are signed by a single publisher key compiled into FEED. FEED checks signature, freshness and cross-venue agreement. It cannot check that the publisher reported honestly. If the publisher stops, curves can be reopened and markets can be wound down by anyone.
- **Quote token freeze authority.** Devnet USDC has an issuer freeze authority that no program can override.
- **Proofs are not about the executables.** The Lean proofs are about models, source definitions or the program source under lean-svm's semantics. Nothing is proved about the compiled executables, and the compiler is not verified. [docs/PROOFS.md](docs/PROOFS.md) lists what is proved at which level and what is not.

Report vulnerabilities to security@perpup.fun, see [SECURITY.md](SECURITY.md).

## Documentation

| Document | Content |
| --- | --- |
| [SPECIFICATION.md](docs/SPECIFICATION.md) | Curve lifecycle, instructions, fees, graduation, price feed, wind-down, claims |
| [ACCOUNTS.md](docs/ACCOUNTS.md), [ERRORS.md](docs/ERRORS.md) | Account layouts and error codes, generated from the source |
| [TRUST.md](docs/TRUST.md) | Trust assumptions and known limits |
| [EXITS.md](docs/EXITS.md) | Recovery paths with commands |
| [PROOFS.md](docs/PROOFS.md) | Proof inventory, levels, exclusions, replay |
| [VERIFY.md](docs/VERIFY.md) | Reproducible build, on-chain verification, test setup |
| [TOOLCHAINS.md](docs/TOOLCHAINS.md) | Lean today, Rattle next: how we will support both and keep the compiler and the proof checker replaceable |
| [DEPLOYMENTS.md](docs/DEPLOYMENTS.md) | Program ids, hashes and accounts per generation |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) and the [code of conduct](CODE_OF_CONDUCT.md). Released generations are immutable; program changes go into a new generation.

## Licence

[Apache-2.0](LICENSE). Percolator Lean and lean-svm are Apache-2.0 works of their authors, see [NOTICE](NOTICE). The PerpUp name and logo are not covered by the licence.
