// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Cases of the Generation 3 FEED against INTERFACE.md sections 0, 3, 5.3, 8 and 15.1. Four builds
// run side by side: the FEED, the FEED for a local source cluster, a successor of the first and one
// that demands two of three publishers.
// tools/run.py sets the environment and compares the results with the inventory.

// The shared runner also offers steps that only other suites use.
#![allow(dead_code)]

use generation_3_harness::Sim;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v0, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

mod ids {
    include!(concat!(env!("HARNESS_FIXTURES"), "/feed_ids.rs"));
}

include!("feed/model.rs");
include!("feed/world.rs");
include!("shared/slots.rs");
include!("shared/runner.rs");
include!("shared/steps.rs");
include!("feed/checks.rs");
include!("feed/observe.rs");
include!("feed/round.rs");
include!("feed/signers.rs");
include!("feed/two_hop.rs");
include!("feed/table.rs");
include!("feed/examples.rs");
include!("feed/successor.rs");
include!("feed/publish.rs");
include!("feed/shape.rs");
include!("feed/funding.rs");
include!("feed/random.rs");
include!("feed/measurement.rs");

type Part = (&'static str, fn(&mut Suite));
const PARTS: &[Part] = &[
    ("observe", observe_cases),
    ("round", round_cases),
    ("signers", signer_cases),
    ("two_hop", two_hop_cases),
    ("table", table_cases),
    ("examples", example_cases),
    ("successor", successor_cases),
    ("publish", publish_cases),
    ("shape", shape_cases),
    ("funding", funding_cases),
    ("random", random_cases),
    ("measurement", measurement_cases),
];

/// HARNESS_PARTS limits a run to some parts (comma separated). The inventory comparison needs all.
#[test]
fn feed_program() {
    let only = std::env::var("HARNESS_PARTS").unwrap_or_default();
    let mut suite = Suite::new();
    for (name, part) in PARTS {
        if only.is_empty() || only.split(',').any(|p| p == *name) {
            part(&mut suite);
        }
    }
    suite.finish();
}
