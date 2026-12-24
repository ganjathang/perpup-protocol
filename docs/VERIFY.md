<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Build and verification

Rebuild the programs that run on Solana Devnet from public source and compare them byte for byte. Nothing here sends a transaction or needs a key.

## Rebuild and compare

```sh
git clone https://github.com/ganjathang/perpup-protocol
cd perpup-protocol
node tools/verify/rebuild.mjs build ../perpup-rebuild
```

The folder has to be new or empty and outside the repository. Clone with the history, because the script compares the sources with the release commit.

On GitHub Actions, dispatch [Rebuild release on Linux](../.github/workflows/rebuild-linux.yml) to run the same command on Ubuntu 24.04 x86_64. The run prints elapsed time, peak single-process RSS and the peak sampled disk use of the rebuild directory. It uploads the available hashes and step logs even when the comparison fails.

[`rebuild.mjs`](../tools/verify/rebuild.mjs) stops at the first failure and

1. reads every PerpUp address and key compiled into the programs from the [release manifest](../protocol/devnet/releases/2026-12-24-g0003-devnet.json). Standard Solana addresses, such as the token program and the sysvars, and the Mainnet mints of the price source are fixed in the sources;
2. checks that the manifest and [`upstream-pins.json`](../protocol/upstream-pins.json) name the same revisions, that the program sources are those of the release commit and that they give the two commitments the manifest records;
3. takes Lean 4.36.0 from `PATH`, or downloads the release archive and checks its SHA-256;
4. fetches [Percolator Lean](https://github.com/aeyakovenko/percolator-lean/tree/6655750bab025f10365ccdbc0953364709e09d12) and [lean-svm](https://github.com/aeyakovenko/lean-svm/tree/82b05a6123e7655fecdeae77a544747364f3cfad) at the pins and checks that both checkouts are unmodified;
5. builds Core, Matcher and Oracle Adapter from the upstream source, and Register, FEED, Curve, Verifier and Wrapper from [this repository](../protocol/generations/g0003/sources), each with `lean-svm build --certify`;
6. compares all eight, byte for byte and in length, with the manifest and with the program data on chain, read at `finalized`, and checks that no program has an upgrade authority.

A successful run ends with

```text
all 8 programs match the release manifest and Solana Devnet, byte for byte
```

and the exit status is 0.

Use `--url "$RPC_URL"` for another endpoint and `--offline` to compare with the manifest only. The programs are in `../perpup-rebuild/programs`, with `SHA256SUMS`, and the log of every step is in `../perpup-rebuild/logs`. To compare them again:

```sh
node tools/verify/rebuild.mjs compare ../perpup-rebuild/programs
```

The same comparison for one program with the Solana CLI:

```sh
solana program dump -u devnet 3vr7e4dosDtbgv5cVcjXxpRahiVz9NCeqmnYNZaJJuP5 curve.so
cmp curve.so ../perpup-rebuild/programs/perpup_curve.so && echo "EXACT BYTE-FOR-BYTE MATCH"
```

This follows [Reproducible Build & Mainnet Byte-for-Byte Comparison](https://github.com/aeyakovenko/lean-svm#2-reproducible-build--mainnet-byte-for-byte-comparison) of lean-svm.

## Requirements

| | macOS, Apple silicon | Linux x86_64 |
| --- | --- | --- |
| Measured on | macOS 26, 12-core Apple M2 Max, 32 GiB | Ubuntu 24.04, GitHub runner with 4 cores and 15 GiB |
| Lean threads | one per core | 2 (`LEAN_NUM_THREADS=2`) |
| Time, with all downloads | 9 minutes | 24 minutes |
| Largest single process | 5.4 GiB | 5.9 GiB |
| Disk, of which 3 GB are the toolchain | 5 GB | 5.4 GB |

Both runs are from 24 December 2026 and match the release and Devnet byte for byte ([Linux run](https://github.com/ganjathang/perpup-protocol/actions/runs/51650890834)). On the Mac all processes together reached 22 GiB of resident memory at the peak, with shared pages counted once per process, next to other work.

You need git, curl, `tar` with `zstd`, `shasum` (part of Perl, not on every Linux) and Node.js 20 or later. The script takes Lean 4.36.0 from `PATH` or downloads it (about 640 MB).

## Programs

| Program | Devnet address | SHA-256 | Bytes |
| --- | --- | --- | ---: |
| Curve | `3vr7e4dosDtbgv5cVcjXxpRahiVz9NCeqmnYNZaJJuP5` | `373a5a638e8d47af57eabfec2cf241fb5893fe373b10d8f43713505b6b70b7d3` | 119,472 |
| Wrapper | `24uNuMySbzzCcGYgvggMA9GB7MUnYKVdVF6CH4yJbhhb` | `a3c0607a914297a0a70c11791b7ff287829818603908d4416e0ec320359f954a` | 131,144 |
| Verifier | `AS2rB8yYwqCRJRHFxgFCwuqSxneQ5zcytFN7PjVmyzmJ` | `60591de229e86d4d646fe289db0b7d467520a0599a28adcbb02fa4db9ffab073` | 39,864 |
| FEED | `DcY23VYvDFq5QXZBjJmZZSLZGs91H5MvFGvVxQa7QmmQ` | `59d99f1c5f2c4bd31d4fe5a05275956db7940fb5d9bbb354be68c66d8847c8d9` | 34,608 |
| Register | `9PQ11TUAEJoPyfbqzMWq4PCWcRHncaQm3BQGLMy8SsC9` | `25d3608c48c580f44418df526f4aace73f599799a8310ae16a64c54f0a72bbb2` | 47,176 |
| Core | `5K8nJxdXfWCfa7rz5QnwkaZKJv6qzLfDgGp9127M5W18` | `c44e5ed24ab302b1e97f4c4afcffcf7ba5ecc5442bed11ed55ecaf4ec8c69038` | 133,512 |
| Matcher | `BF8KE3S1ZgnLy6L2XuQPZR2WKiYb8KFoXeCNREAfChFs` | `0778a6a7720023d9ee0dafdce98eb563f93c1e87178a86da812c8b22f79a7628` | 35,688 |
| Oracle Adapter | `3cu8J1AfYqSwYuLhtZtZaQjZtDVSGhzmKBdWGBAjvbnb` | `de4f3ee09a929fd57ae4181b1d57826694dd56b7b185d367f42ca1164956970d` | 25,032 |

## What this shows

A successful `build` shows that this source, built with this compiler at this revision, gives exactly the bytes on chain. It does not show how the deployed files were made. `compare` on its own builds nothing: it shows only that the files you give it equal the chain and the manifest.

`--certify` is lean-svm's check of its own lowering steps during the build. It is not yet a machine-checked proof from the source to the bytes.

The properties proved about the sources are listed in the [proofs](PROOFS.md#generation-3). This script does not replay them; [`check-all.sh`](TOOLCHAINS.md#replay-generation-3) does.

## Earlier release: curve-first-1

The text below describes the seven programs of `curve-first-1`, deployed on 17 December 2026.

Two independent checks establish what runs on chain:

1. The deployed programs are immutable and their bytes are the ones the release manifest names.
2. The source in this repository builds to exactly those bytes.

Neither sends a transaction or needs a key.

### Verify the deployment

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

### Reproduce the build

#### Requirements

| | |
| --- | --- |
| Host | macOS arm64 or Linux x86_64 |
| Tools | git, curl, `tar` with zstd, Node.js 20+, Python 3.10+ |
| Lean | 4.36.0. Taken from `PATH`, otherwise `build.sh` downloads the pinned release and checks its SHA-256 |
| Rust | Not needed for the build. Only the LiteSVM tests use it (nightly, pinned in `protocol/generations/rust-toolchain.toml`) |
| Resources | About 11 GB of memory in a single Lean process, 6 GB of disk |
| Time | About 22 minutes cold and 5 minutes warm on a 12-core Apple-silicon machine |

#### Build and compare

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

#### Expected output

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

#### Reproducibility

| Artifact | Reproducible |
| --- | --- |
| The seven executables | Yes, byte for byte |
| `configSha256` | Yes |
| `build-receipt.json` | No. It records the duration of the proof replay, so two receipts generally differ |
| Deployment signatures and slots | No. They are on-chain evidence |

#### Notes

- **Shared output directory.** The draft and release profiles write to the same directory. A draft build replaces the release executables; rebuild with `--profile release` before comparing or verifying.
- **Cached proof replay.** `build.sh` verifies that cached checkouts are at their pinned commits with clean trees, then lets Lake decide what to rebuild. It does not re-verify cached build outputs, so a warm replay takes seconds. For a cold replay of every proof, delete the output directory first: `rm -rf protocol/.build/generations/curve-first-1`. CI caches only the Lean toolchain and always replays cold.
- **`generation.json` is the build input, not the deployment record.** The release receipt records its SHA-256, so the file stays as it was at build time (status `built`). Slots and signatures are in the [release manifest](../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json). Its `vault.source` note describes a patch set that was not used: the deployed Vault is upstream's, as its hash shows.
- **Paths.** `CURVE_FIRST_GENERATION_JSON` and `CURVE_FIRST_WORK_DIR` may be relative or absolute.

### Tests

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
