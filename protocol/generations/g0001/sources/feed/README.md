<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1 FEED

[Feed.lean](Feed.lean) implements [SPEC sections 4, 7 and 16](../../SPEC.md).
Observe accepts the compiled publisher's canonical Ed25519 obligation from the
immediately preceding instruction and writes a record at the PDA for the venue,
mint and pool. Aggregate publishes two mutually named, fresh observations of
the same Mainnet slot and time as a Pyth PriceUpdateV2-compatible market feed.
The mint and signed lot exponent determine its address. Relayers need only
their own payer signer. There is no administrative instruction.

Replays of the current observation or aggregate leave every byte unchanged and
must still pass freshness and the other preceding checks. Later writes bind
the Mainnet source slot and time. The market feed carries both signed depths,
the older of the two cluster signing slots, and its own posting slot. The
publisher is responsible for both observations' accuracy and uniqueness and
the meaning of the measured depths. Program checks cannot measure those depths
on Mainnet.

## Build and test

Use the checkout and toolchain pinned in [terms.json](../../spec/terms.json).
Build its Lean library and lean-svm compiler, and put the pinned Lean 4.36.0
on PATH. From this directory:

```sh
./build-feed.sh /path/to/percolator-lean /path/to/output draft
./test.sh /path/to/percolator-lean /path/to/output
```

The draft publisher's signing key is a public test fixture. It must never
be used in deployment. The release form accepts a public build-input JSON
with the [shared release input](../../spec/README.md#release-input).
Supply this input after the `release` argument. A missing profile is rejected.
The FEED compiler enforces the Devnet build profile and accepts only a
non-placeholder publisher distinct from the fixture key.

The build runs the Lean proofs and an axiom audit before requiring strict
lean-svm lowering certification. The test runner checks the draft ELF
digest and uses an isolated copy of the pinned upstream LiteSVM harness
with Ed25519 precompiles enabled. Cargo runs offline against its lockfile
and needs the pinned Rust toolchain and dependencies pre-cached. The FEED
proofs cover source definitions, including aggregation arithmetic and the
address tag and header formats. The compiled-program tests check the
handler behavior and exact account bytes. Neither constitutes an on-chain
deployment, release qualification or end-to-end Launch integration.

For independent reproduction, use clean upstream builds, including fresh
compiled Lean modules and compiler, in two checkouts at the specified pins.
Run the draft build in each and compare the two executables with `cmp`.
The adjacent digest checks for changes since a build. It cannot establish
the provenance of cached modules or independently confirm reproducibility.
