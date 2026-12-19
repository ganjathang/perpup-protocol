<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Provenance of the first commit

This table describes the first commit of this repository (`56c87de2291edc84f01df64b87812f96bfc22629`) and is not updated afterwards; every later change is in the git history. Every file of that commit compared with the release source commit `ec6877d32d5f7b79aa2e5c374268ead7b31cbda9` (the `sourceCommit` of the release manifest) of PerpUp's private development repository. Kinds:

- **byte-identical**: exactly the bytes of that commit;
- **byte-identical except an added SPDX header**: the only change is the two-line licence header at the top (after a shebang);
- **same code, comments edited**: a Lean source whose text without comments equals the source commit's: only comments differ (the comments were reworded after the release, see below);
- **transformed**: changed by a documented export transform (licence header, JSON key selection, import paths of the publisher, rewording of comments that point to unpublished material, removal of two lines that guard the operator's Devnet reserve floor);
- **frozen build input**: exported from the later commit named in the source column, exactly as the release build read it;
- **changed**: the file differs from the source commit: comments, notes, tests or tooling edited after the release, or a fix to the build tooling (see below);
- **release record**: the release manifest and bring-up record, written after deployment, published unchanged;
- **added after the source commit**: a file that did not exist in that commit, published unchanged;
- **written for this repository**: documentation, client, rehearsal, tools.

- added after the source commit, unchanged: 2
- written for this repository: 49
- changed after the source commit: 15
- same code as the source commit, comments and notes edited: 4
- frozen build input, exported from the commit named: 1
- byte-identical except an added SPDX header: 34
- byte-identical: 17
- release record written after deployment, unchanged: 2
- transformed (json-pick): 1
- transformed (replace-text, spdx): 6
- transformed (rewrite-imports, replace-text, spdx): 2
- transformed (rewrite-imports, spdx): 5

After the release, comments and notes that cited internal decision numbers, design briefs and research notes were reworded so that they state the fact they pointed to. No code, constant, identifier or compiled string changed: the release build from this tree reproduces the deployed hashes ([VERIFY.md](VERIFY.md)).

## Files that still reference internal documents

Three files are recorded by hash or embedded in another record and are therefore published unchanged. The repository gate (`tools/gate/gate-config.json`) lists each as an explicit exemption and fails on any other occurrence.

| File | Why it is unchanged |
| --- | --- |
| [`generation.json`](../protocol/generations/curve-first-1/generation.json) | The release receipt records its SHA-256 |
| [`upstream-pins.json`](../protocol/upstream-pins.json) | The release manifest embeds its pins line verbatim |
| [Release manifest](../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json) | Historical record of the deployment |

The manifest's `sourceCommit` (`ec6877d3…`) is the source-freeze commit of the private development repository. The release tooling wrote the Devnet identities into `identities.json` and `generation.json` in two later commits; `generation.json` is published byte for byte as the release build read it.

## File table

| File | Kind | Source |
| --- | --- | --- |
| `.github/ISSUE_TEMPLATE/bug_report.md` | written for this repository |  |
| `.github/ISSUE_TEMPLATE/config.yml` | written for this repository |  |
| `.github/PULL_REQUEST_TEMPLATE.md` | written for this repository |  |
| `.github/workflows/ci.yml` | written for this repository |  |
| `.gitignore` | written for this repository |  |
| `CHANGELOG.md` | written for this repository |  |
| `client/lib/exits.mjs` | written for this repository |  |
| `client/lib/perpup.mjs` | written for this repository |  |
| `client/lib/solana.mjs` | written for this repository |  |
| `client/perpup.mjs` | written for this repository |  |
| `client/README.md` | written for this repository |  |
| `client/test/client.test.mjs` | written for this repository |  |
| `CONTRIBUTING.md` | written for this repository |  |
| `docs/ACCOUNTS.md` | written for this repository |  |
| `docs/DEPLOYMENTS.md` | written for this repository |  |
| `docs/ERRORS.md` | written for this repository |  |
| `docs/EXITS.md` | written for this repository |  |
| `docs/PROOFS.md` | written for this repository |  |
| `docs/PROVENANCE.md` | written for this repository |  |
| `docs/SPECIFICATION.md` | written for this repository |  |
| `docs/TRUST.md` | written for this repository |  |
| `docs/VERIFY.md` | written for this repository |  |
| `LICENSE` | written for this repository |  |
| `LICENSES/Apache-2.0.txt` | written for this repository |  |
| `NOTICE` | written for this repository |  |
| `protocol/devnet/generations/generation-manifest.mjs` | transformed (replace-text, spdx) | `protocol/devnet/generations/generation-manifest.mjs` |
| `protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json` | release record written after deployment, unchanged | `protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json` |
| `protocol/devnet/releases/2026-12-18-curve-first-1-bringup.json` | release record written after deployment, unchanged | `protocol/devnet/releases/2026-12-18-curve-first-1-bringup.json` |
| `protocol/generations/absolute-path.sh` | added after the source commit, unchanged | `protocol/generations/absolute-path.sh` |
| `protocol/generations/curve-first-1/build.sh` | changed after the source commit | `protocol/generations/curve-first-1/build.sh` |
| `protocol/generations/curve-first-1/draft-manifest.fixture.mjs` | added after the source commit, unchanged | `protocol/generations/curve-first-1/draft-manifest.fixture.mjs` |
| `protocol/generations/curve-first-1/generation.json` | frozen build input, exported from the commit named | `commit 6edb962b` |
| `protocol/generations/curve-first-1/proof-coverage-exclusions.json` | changed after the source commit | `protocol/generations/curve-first-1/proof-coverage-exclusions.json` |
| `protocol/generations/curve-first-1/proof-coverage.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/proof-coverage.mjs` |
| `protocol/generations/curve-first-1/proof-coverage.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/proof-coverage.test.mjs` |
| `protocol/generations/curve-first-1/proof-source-audit.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/proof-source-audit.mjs` |
| `protocol/generations/curve-first-1/proof-source-audit.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/proof-source-audit.test.mjs` |
| `protocol/generations/curve-first-1/proofs/README.md` | written for this repository |  |
| `protocol/generations/curve-first-1/publisher/README.md` | written for this repository |  |
| `protocol/generations/curve-first-1/publisher/src/admission.mjs` | changed after the source commit | `protocol/generations/curve-first-1/publisher/src/admission.mjs` |
| `protocol/generations/curve-first-1/publisher/src/feed-terms.mjs` | changed after the source commit | `protocol/generations/curve-first-1/publisher/src/feed-terms.mjs` |
| `protocol/generations/curve-first-1/publisher/src/journal.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/publisher/src/journal.mjs` |
| `protocol/generations/curve-first-1/publisher/src/lease.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/publisher/src/lease.mjs` |
| `protocol/generations/curve-first-1/publisher/src/message.mjs` | transformed (rewrite-imports, spdx) | `protocol/generations/curve-first-1/publisher/src/message.mjs` |
| `protocol/generations/curve-first-1/publisher/src/observation.mjs` | transformed (rewrite-imports, replace-text, spdx) | `protocol/generations/curve-first-1/publisher/src/observation.mjs` |
| `protocol/generations/curve-first-1/publisher/src/reservations.mjs` | transformed (replace-text, spdx) | `protocol/generations/curve-first-1/publisher/src/reservations.mjs` |
| `protocol/generations/curve-first-1/publisher/src/service.mjs` | transformed (rewrite-imports, replace-text, spdx) | `protocol/generations/curve-first-1/publisher/src/service.mjs` |
| `protocol/generations/curve-first-1/publisher/src/transaction.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/publisher/src/transaction.mjs` |
| `protocol/generations/curve-first-1/publisher/test/admission.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/publisher/test/admission.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/feed-layout.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/publisher/test/feed-layout.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/journal-lease.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/publisher/test/journal-lease.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/message.test.mjs` | transformed (rewrite-imports, spdx) | `protocol/generations/curve-first-1/publisher/test/message.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/observation.test.mjs` | transformed (rewrite-imports, spdx) | `protocol/generations/curve-first-1/publisher/test/observation.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/reservations.test.mjs` | changed after the source commit | `protocol/generations/curve-first-1/publisher/test/reservations.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/service.test.mjs` | transformed (rewrite-imports, spdx) | `protocol/generations/curve-first-1/publisher/test/service.test.mjs` |
| `protocol/generations/curve-first-1/publisher/test/transaction.test.mjs` | transformed (rewrite-imports, spdx) | `protocol/generations/curve-first-1/publisher/test/transaction.test.mjs` |
| `protocol/generations/curve-first-1/README.md` | written for this repository |  |
| `protocol/generations/curve-first-1/rehearsal/launch/audit_repro_tests.rs` | written for this repository |  |
| `protocol/generations/curve-first-1/rehearsal/launch/launch_tests.rs` | changed after the source commit | `protocol/generations/curve-first-1/rehearsal/launch/launch_tests.rs` |
| `protocol/generations/curve-first-1/rehearsal/launch/run-tests.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/rehearsal/launch/run-tests.sh` |
| `protocol/generations/curve-first-1/rehearsal/sizing/build-standin.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/rehearsal/sizing/build-standin.sh` |
| `protocol/generations/curve-first-1/rehearsal/sizing/migration_sizing.rs` | changed after the source commit | `protocol/generations/curve-first-1/rehearsal/sizing/migration_sizing.rs` |
| `protocol/generations/curve-first-1/rehearsal/sizing/MigrationStandIn.lean` | changed after the source commit | `protocol/generations/curve-first-1/rehearsal/sizing/MigrationStandIn.lean` |
| `protocol/generations/curve-first-1/release/rehearse-lib.mjs` | transformed (replace-text, spdx) | `protocol/generations/curve-first-1/release/rehearse-lib.mjs` |
| `protocol/generations/curve-first-1/release/rehearse-market.mjs` | transformed (replace-text, spdx) | `protocol/generations/curve-first-1/release/rehearse-market.mjs` |
| `protocol/generations/curve-first-1/release/rehearse-market.test.mjs` | transformed (replace-text, spdx) | `protocol/generations/curve-first-1/release/rehearse-market.test.mjs` |
| `protocol/generations/curve-first-1/release/rehearse.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/release/rehearse.test.mjs` |
| `protocol/generations/curve-first-1/sources/fee-splitter/fee_splitter_tests.rs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/fee-splitter/fee_splitter_tests.rs` |
| `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitter.lean` | same code as the source commit, comments and notes edited | `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitter.lean` |
| `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterAudit.lean` | byte-identical | `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterAudit.lean` |
| `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterProofs.lean` | byte-identical | `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterProofs.lean` |
| `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterRunWitness.lean` | byte-identical | `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterRunWitness.lean` |
| `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterSanity.lean` | byte-identical | `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterSanity.lean` |
| `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterSource.lean` | byte-identical | `protocol/generations/curve-first-1/sources/fee-splitter/FeeSplitterSource.lean` |
| `protocol/generations/curve-first-1/sources/fee-splitter/observations.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/fee-splitter/observations.mjs` |
| `protocol/generations/curve-first-1/sources/fee-splitter/README.md` | written for this repository |  |
| `protocol/generations/curve-first-1/sources/fee-splitter/splitter-constants.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/fee-splitter/splitter-constants.mjs` |
| `protocol/generations/curve-first-1/sources/fee-splitter/splitter-constants.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/fee-splitter/splitter-constants.test.mjs` |
| `protocol/generations/curve-first-1/sources/fee-splitter/test.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/fee-splitter/test.sh` |
| `protocol/generations/curve-first-1/sources/feed/build-feed.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/feed/build-feed.sh` |
| `protocol/generations/curve-first-1/sources/feed/feed_tests.rs` | changed after the source commit | `protocol/generations/curve-first-1/sources/feed/feed_tests.rs` |
| `protocol/generations/curve-first-1/sources/feed/feed-constants.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/feed/feed-constants.mjs` |
| `protocol/generations/curve-first-1/sources/feed/feed-constants.test.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/feed/feed-constants.test.mjs` |
| `protocol/generations/curve-first-1/sources/feed/Feed.lean` | same code as the source commit, comments and notes edited | `protocol/generations/curve-first-1/sources/feed/Feed.lean` |
| `protocol/generations/curve-first-1/sources/feed/FeedProofs.lean` | byte-identical | `protocol/generations/curve-first-1/sources/feed/FeedProofs.lean` |
| `protocol/generations/curve-first-1/sources/feed/README.md` | written for this repository |  |
| `protocol/generations/curve-first-1/sources/feed/runner/Cargo.lock` | byte-identical | `protocol/generations/curve-first-1/sources/feed/runner/Cargo.lock` |
| `protocol/generations/curve-first-1/sources/feed/test.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/feed/test.sh` |
| `protocol/generations/curve-first-1/sources/launch/build-launch.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/build-launch.sh` |
| `protocol/generations/curve-first-1/sources/launch/certify-repro/check.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/certify-repro/check.sh` |
| `protocol/generations/curve-first-1/sources/launch/certify-repro/RentSysvar.lean` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/certify-repro/RentSysvar.lean` |
| `protocol/generations/curve-first-1/sources/launch/config-paths.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/config-paths.mjs` |
| `protocol/generations/curve-first-1/sources/launch/gen-terms.mjs` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/gen-terms.mjs` |
| `protocol/generations/curve-first-1/sources/launch/gen-terms.test.mjs` | changed after the source commit | `protocol/generations/curve-first-1/sources/launch/gen-terms.test.mjs` |
| `protocol/generations/curve-first-1/sources/launch/identities.json` | changed after the source commit | `protocol/generations/curve-first-1/sources/launch/identities.json` |
| `protocol/generations/curve-first-1/sources/launch/Launch.lean` | same code as the source commit, comments and notes edited | `protocol/generations/curve-first-1/sources/launch/Launch.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Arith.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Arith.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/audit-selftest.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/proofs/audit-selftest.sh` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Audit.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Audit.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/AuditCore.lean` | same code as the source commit, comments and notes edited | `protocol/generations/curve-first-1/sources/launch/proofs/AuditCore.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/BuyLink.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/BuyLink.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/check.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/proofs/check.sh` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Claim.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Claim.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Common.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Common.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Dispatch.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Dispatch.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/README.md` | changed after the source commit | `protocol/generations/curve-first-1/sources/launch/proofs/README.md` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Sanity.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Sanity.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Sell.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Sell.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/Solvency.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/Solvency.lean` |
| `protocol/generations/curve-first-1/sources/launch/proofs/StateMachine.lean` | byte-identical | `protocol/generations/curve-first-1/sources/launch/proofs/StateMachine.lean` |
| `protocol/generations/curve-first-1/sources/launch/README.md` | written for this repository |  |
| `protocol/generations/curve-first-1/sources/launch/signer-seeds/check.sh` | byte-identical except an added SPDX header | `protocol/generations/curve-first-1/sources/launch/signer-seeds/check.sh` |
| `protocol/generations/curve-first-1/sources/launch/signer-seeds/SignerSeeds.lean` | changed after the source commit | `protocol/generations/curve-first-1/sources/launch/signer-seeds/SignerSeeds.lean` |
| `protocol/generations/curve-first-1/sources/upstream/README.md` | written for this repository |  |
| `protocol/generations/rust-toolchain.toml` | byte-identical except an added SPDX header | `protocol/generations/rust-toolchain.toml` |
| `protocol/generations/validate.mjs` | transformed (replace-text, spdx) | `protocol/generations/validate.mjs` |
| `protocol/generations/validate.test.mjs` | changed after the source commit | `protocol/generations/validate.test.mjs` |
| `protocol/generations/verify-checkout.sh` | byte-identical except an added SPDX header | `protocol/generations/verify-checkout.sh` |
| `protocol/generations/verify-checkout.test.mjs` | changed after the source commit | `protocol/generations/verify-checkout.test.mjs` |
| `protocol/mainnet-constants.mjs` | written for this repository |  |
| `protocol/pins.sh` | byte-identical except an added SPDX header | `protocol/pins.sh` |
| `protocol/read-pin.mjs` | byte-identical except an added SPDX header | `protocol/read-pin.mjs` |
| `protocol/upstream-pins.json` | transformed (json-pick) | `protocol/upstream-pins.json` |
| `README.md` | written for this repository |  |
| `rehearsal/draft-manifest.mjs` | written for this repository |  |
| `rehearsal/README.md` | written for this repository |  |
| `rehearsal/rehearse.mjs` | written for this repository |  |
| `rehearsal/test/rehearsal.test.mjs` | written for this repository |  |
| `rehearsal/validator.mjs` | written for this repository |  |
| `REUSE.toml` | written for this repository |  |
| `SECURITY.md` | written for this repository |  |
| `tools/docs/gen-reference.mjs` | written for this repository |  |
| `tools/docs/gen-reference.test.mjs` | written for this repository |  |
| `tools/gate/gate-config.json` | written for this repository |  |
| `tools/gate/gate.mjs` | written for this repository |  |
| `tools/run-tests.mjs` | written for this repository |  |
| `tools/verify/compare-build.mjs` | written for this repository |  |
| `tools/verify/verify-devnet.mjs` | written for this repository |  |
| `tools/verify/verify.test.mjs` | written for this repository |  |
