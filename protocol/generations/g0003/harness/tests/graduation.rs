// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Cases of the graduation part of the Wrapper and of the Verifier against INTERFACE.md sections 5.4,
// 9, 10, 12, 15.4 and 15.5. Every program of the transaction is real: Register, Curve and FEED of
// this generation, and Core, Adapter and Matcher at the upstream pin.
// tools/run.py sets the environment and compares the results with the inventory.

// The shared models also describe records and steps that only their own suites use.
#![allow(dead_code)]

use generation_3_harness::Sim;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

mod ids {
    include!(concat!(env!("HARNESS_FIXTURES"), "/graduation_ids.rs"));
}

/// The program whose errors `Suite::code` expects.
const PROGRAM: &str = "Verifier";

include!("register/model.rs");
include!("curve/model.rs");
include!("shared/platform.rs");
include!("curve/instructions.rs");
include!("curve/opening.rs");
include!("shared/slots.rs");
include!("shared/runner.rs");
include!("shared/steps.rs");
include!("curve/steps.rs");
include!("graduation/world.rs");
include!("graduation/publisher.rs");
include!("graduation/transaction.rs");
include!("graduation/model.rs");
include!("graduation/success.rs");
include!("graduation/verifier.rs");
include!("graduation/order.rs");
include!("graduation/evidence.rs");
include!("graduation/lifecycle.rs");
include!("graduation/operations.rs");
include!("graduation/sweep.rs");
include!("graduation/wrapper.rs");
include!("graduation/faults.rs");
include!("graduation/compute.rs");

type Part = (&'static str, fn(&mut Suite));
const PARTS: &[Part] = &[
    ("success", success_cases),
    ("verifier", verifier_cases),
    ("evidence", evidence_cases),
    ("lifecycle", lifecycle_cases),
    ("operations", operation_cases),
    ("sweep", sweep_cases),
    ("wrapper", wrapper_cases),
    ("faults", fault_cases),
    ("compute", compute_cases),
];

/// HARNESS_PARTS limits a run to some parts (comma separated). The inventory comparison needs all.
#[test]
fn graduation_cases() {
    let only = std::env::var("HARNESS_PARTS").unwrap_or_default();
    let mut suite = Suite::new();
    for (name, part) in PARTS {
        if only.is_empty() || only.split(',').any(|p| p == *name) {
            part(&mut suite);
        }
    }
    suite.finish();
}
