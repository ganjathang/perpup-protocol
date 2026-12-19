<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1 Launch source

The source uses the account layouts, dispatch and CPI contracts in the
[Generation 1 specification](../../SPEC.md). The accounts passed to Core
are spelled out in the individual CPI functions in [Launch.lean](Launch.lean).

The B2 arithmetic computes the number of shares leaving the pool before
rounding the quote payment. For positive equity and ordinary share supply,
the uncovered locked numerator equals the denominator minus available quote
times total shares. Taking the complementary floor gives the same answer as
the specified ceiling, with a binary quotient over three 64-bit words when
necessary. Collection uses the difference of the two interval endpoint floors.

## Build and tests

Use Lean 4.36.0, Node.js and the built lean-svm checkout named by
[terms.json](../../spec/terms.json). Set `LEAN_SVM_DIR` to that checkout.
Run the builder with a JSON input containing `cluster`, `genesisHash`,
`quoteMint` and an `identities` object with the named Core, FEED, Matcher,
Adapter, DEX and treasury public keys. For a release, use the
[shared release input](../../spec/README.md#release-input) for both builds.
The legacy input without a profile is for local fixtures only.

```sh
node --test protocol/generations/g0001/sources/launch/generate.test.mjs
protocol/generations/g0001/sources/launch/build-launch.sh build-input.json launch.so
```

The generator rejects builds outside the Devnet profile. The builder
elaborates the Launch modules, runs the source-level differential arithmetic
cases, then requests strict lowering certification from the pinned compiler.
Release acceptance also requires real-program CPI conformance and artifact
verification against the generation manifest.

A pool instruction re-derives the canonical reward authority and checks both
the supplied key and the bump stored at graduation. A synthetic curve with
a different bump fails with 901, even if an off-curve address can be derived
using that bump.

## Local runtime checks

Use the full synthetic build pair from the conformance instructions and the
pinned upstream checkout with its built programs. Set `UPSTREAM`, `LAUNCH`
and `FEED` to absolute paths and export `LAUNCH_SHA256`, `FEED_SHA256`, `CORE_SHA256`, `ADAPTER_SHA256`
and `MATCHER_SHA256` from the trusted build record. Run from this directory with the Cargo dependencies cached.

```sh
export PERPUP_GRADUATE_LAUNCH_ELF="$LAUNCH" PERPUP_GRADUATE_FEED_ELF="$FEED"
export PERPUP_GRADUATE_CORE_ELF="$UPSTREAM/build/percolator.so"
export PERPUP_GRADUATE_ADAPTER_ELF="$UPSTREAM/build/oracle_adapter.so"
export PERPUP_GRADUATE_MATCHER_ELF="$UPSTREAM/build/oracle_amm_matcher.so"
bash GraduateIntegrationTest.sh "$UPSTREAM"
bash pool-runtime/test.sh "$UPSTREAM" "$LAUNCH" "$LAUNCH_SHA256"
```

The first suite creates fresh records and exercises atomic aggregation and
graduation with an address lookup table, including rollback. The second runs
pool operations through fee settlement, closing, epoch settlement and individual
collection in reverse order. One case injects a pending-profit balance to
isolate the consent check. These local runs use synthetic accounts.
