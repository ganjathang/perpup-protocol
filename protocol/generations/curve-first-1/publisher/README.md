<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Price publisher

The price publisher observes Mainnet pools, decides what to sign, and relays signed observations to FEED. This directory contains the logic that decides what gets signed. Deployment, process supervision, key handling and the Mainnet reader are the operator's and are not part of this repository ([trust model](../../../../docs/TRUST.md#price-publisher)).

| Module | Decides |
| --- | --- |
| [`src/observation.mjs`](src/observation.mjs) | Venue selection per mint (registered venues only, two distinct pools on distinct DEX programs), pool sanity, price conversion to E6, confidence, agreement within the compiled band, freshness of every field FEED checks, and whether an aggregate is current |
| [`src/admission.mjs`](src/admission.mjs) | The admission record: at least two venues and 15,000 USD of depth together, valid 24 hours, renewed in the background |
| [`src/message.mjs`](src/message.mjs) | The exact 256-byte message FEED verifies, record and feed addresses and layouts |
| [`src/transaction.mjs`](src/transaction.mjs) | The round transaction: Ed25519 check and Observe for each venue, then Aggregate, paid and signed only by the publisher |
| [`src/reservations.mjs`](src/reservations.mjs) | Signing policy: a reservation is written and synced before every signature, so a restart never signs a second, different observation for the same record and slot |
| [`src/journal.mjs`](src/journal.mjs) | Journal of signed packets before sending, and reconciliation by signature (never re-signing) |
| [`src/lease.mjs`](src/lease.mjs) | Single-writer lease so only one publisher process signs per key |
| [`src/service.mjs`](src/service.mjs) | One round end to end with all I/O injected: Mainnet snapshot, Devnet context, local FEED checks, reserve, sign, journal, send, reconcile |
| [`src/feed-terms.mjs`](src/feed-terms.mjs) | Reads FEED's compiled terms from `generation.json`, and the FEED program id and publisher key the release record names |

A live publisher is pinned to the release record: `bootChecks` and `createPublisher` refuse to start unless the configured FEED program id equals `programs.feed.id` and the signer's public key equals `terms.feed.publishers[0]` in `generation.json`. The operator's entry point passes the signer's public key to `bootChecks` as `signerPublicKey`. Every round, admission and reconciliation reads its mode and these identities once at entry (`releasePin`) and uses only that captured value afterwards, so a configuration that changes while it waits cannot change what it signs or sends; a round that starts as a dry run never signs. A journaled packet is rebroadcast only when the release publisher pays for it and it invokes the release FEED. A dry run signs nothing and is not pinned.

The constants these modules take from the operator's shared Mainnet modules (pool layouts, Mainnet USDC, Mainnet genesis, the reader's freshness limit) are in [`../../../mainnet-constants.mjs`](../../../mainnet-constants.mjs).

Tests: `node --test protocol/generations/curve-first-1/publisher/test/*.test.mjs` (fakes for every I/O boundary; no network).
