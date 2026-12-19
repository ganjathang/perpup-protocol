<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Build and verification

Two independent checks establish what runs on chain:

1. The deployed programs are immutable and their bytes are the ones the release manifest names.
2. The source in this repository builds to exactly those bytes.

Neither sends a transaction or needs a key.

## Verify the deployment

```sh
node tools/verify/verify-devnet.mjs                    # default endpoint
node tools/verify/verify-devnet.mjs --url "$RPC_URL"   # another endpoint
```

For each program, at `finalized` commitment, the verifier checks that:

- the program account is executable and owned by the upgradeable loader;
- its program-data address equals the manifest's;
- the upgrade authority is none;
- the first `elfBytes` bytes of the program data hash to the manifest's SHA-256, and every byte after them is zero.

It also checks the DEX account, the DEX vault, the treasury token account and the frozen lookup table against the bring-up record. Expected output: `all 42 checks passed`.

The same check with the Solana CLI:

```sh
solana program show "$PROGRAM_ID" --url devnet        # Authority: none
solana program dump "$PROGRAM_ID" out.so --url devnet
shasum -a 256 out.so
```

Each program-data account is sized to its executable, so the dump needs no trimming.

## Reproduce the build

### Requirements

| | |
| --- | --- |
| Host | macOS arm64 or Linux x86_64 |
| Tools | git, curl, `tar` with zstd, Node.js 20+, Python 3.10+ |
| Lean | 4.36.0. Taken from `PATH`, otherwise `build.sh` downloads the pinned release and checks its SHA-256 |
| Rust | Not needed for the build. Only the LiteSVM tests use it (nightly, pinned in `protocol/generations/rust-toolchain.toml`) |
| Resources | About 11 GB of memory in a single Lean process, 6 GB of disk |
| Time | About 22 minutes cold and 5 minutes warm on a 12-core Apple-silicon machine |

### Build and compare

```sh
GEN=protocol/generations/curve-first-1
OUT=protocol/.build/generations/curve-first-1

$GEN/build.sh --profile release
node tools/verify/compare-build.mjs $OUT/build-receipt.json     # local build equals the release manifest
node tools/verify/verify-devnet.mjs --elf-dir $OUT/elf          # local build equals the bytes on chain
```

`build.sh --profile release` does the following and exits non-zero if any part fails:

- validates the build input [`generation.json`](../protocol/generations/curve-first-1/generation.json) and generates the constants of the three PerpUp programs from it and `identities.json`;
- fetches Percolator Lean and verifies that it and every Lake package, lean-svm included, are at their pinned commits with clean trees;
- replays upstream's full proof check;
- compiles Core, Vault, Matcher and Oracle Adapter with `--certify` and compares each executable with the digest in upstream's `TypedCertifiedIndex.lean`;
- compiles Launch, FEED and the fee splitter with `--certify` and checks their proofs;
- checks the proof coverage of the whole generation;
- writes `build-receipt.json` and validates `generation.json` against it.

### Expected output

| Program | SHA-256 | Bytes |
| --- | --- | --- |
| Core | `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26` | 113,664 |
| Vault | `abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2` | 69,120 |
| Matcher | `763e3465f58fa70bfe94f40ab688420fdfd240a9e89bbb52ea3fa634757990bc` | 35,472 |
| Oracle Adapter | `2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182` | 25,152 |
| Fee splitter | `d004c6c882642ac41728660d10fae65904951185f373f14efedb06d854d36bee` | 10,184 |
| Launch | `0507efffdeaec07dc1552d6e7e538692aec0cd813308ec9a5be38e0d5bac6e9a` | 59,960 |
| FEED | `af94dae3e2e314bcd0d2cee5acf33e0d6c840cc6ce762aa8c31f868e2294b7d1` | 18,736 |

Build configuration digest (`configSha256`): `fa226fb6ecccad1137524c7403f073347878840b44ce644a106ec03bd85b6907`.

### Reproducibility

| Artifact | Reproducible |
| --- | --- |
| The seven executables | Yes, byte for byte |
| `configSha256` | Yes |
| `build-receipt.json` | No. It records the duration of the proof replay, so two receipts generally differ |
| Deployment signatures and slots | No. They are on-chain evidence |

### Notes

- **Shared output directory.** The draft and release profiles write to the same directory. A draft build replaces the release executables; rebuild with `--profile release` before comparing or verifying.
- **Cached proof replay.** `build.sh` verifies that cached checkouts are at their pinned commits with clean trees, then lets Lake decide what to rebuild. It does not re-verify cached build outputs, so a warm replay takes seconds. For a cold replay of every proof, delete the output directory first: `rm -rf protocol/.build/generations/curve-first-1`. CI caches only the Lean toolchain and always replays cold.
- **`generation.json` is the build input, not the deployment record.** The release receipt records its SHA-256, so the file stays as it was at build time (status `built`). Slots and signatures are in the [release manifest](../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json). Its `vault.source` note describes a patch set that was not used: the deployed Vault is upstream's, as its hash shows.
- **Paths.** `CURVE_FIRST_GENERATION_JSON` and `CURVE_FIRST_WORK_DIR` may be relative or absolute.

## Tests

```sh
# Unit tests: generators, manifest validation, proof tooling, publisher policy, client, verifier
node tools/run-tests.mjs

# LiteSVM tests of Launch, FEED and the fee splitter against the upstream executables,
# upstream's own LiteSVM suite, and the migration sizing
node rehearsal/draft-manifest.mjs --out draft.json
CURVE_FIRST_GENERATION_JSON=draft.json $GEN/build.sh --profile draft --test --launch-test
$GEN/sources/feed/test.sh

# End to end on a local validator
node rehearsal/rehearse.mjs --profile draft       # all journeys, fixture identities
$GEN/build.sh --profile release                   # the draft build replaced the release executables
node rehearsal/rehearse.mjs --profile release     # exit paths on the release executables
```

The conformance suite replays 68 recorded and specification-derived transactions against the draft executables of that build and reports every difference; it is described in [conformance/README.md](../conformance/README.md):

```sh
conformance/run.sh      # after build.sh --profile draft
```

The LiteSVM tests need Lean and the pinned Rust nightly. The rehearsal needs Agave 4.3.x and is described in [rehearsal/README.md](../rehearsal/README.md).

One unit test is skipped unless `PUBLISHER_UPSTREAM_DIR` points to a Percolator Lean checkout: it compares the publisher's Pyth offsets and maximum price with upstream's source.
