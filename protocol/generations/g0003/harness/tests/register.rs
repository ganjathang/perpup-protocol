// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Cases of the Generation 3 Register against INTERFACE.md sections 0, 5.1, 6, 14 and 15.3. The
// Curve, the Verifier and the Wrapper are test programs (sources/register/testing). tools/run.py
// sets the environment and compares the results with the inventory.

use generation_3_harness::Sim;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v0, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

#[allow(dead_code)]
mod ids {
    include!(concat!(env!("HARNESS_FIXTURES"), "/register_ids.rs"));
}

include!("register/model.rs");
include!("register/world.rs");
include!("register/instructions.rs");
include!("shared/runner.rs");
include!("register/governance.rs");
include!("register/proposal.rs");
include!("register/activation.rs");
include!("register/reservation.rs");
include!("register/graduation.rs");
include!("register/overtaken.rs");
include!("register/markets.rs");
include!("register/shape.rs");
include!("register/order.rs");
include!("register/funding.rs");
include!("register/measurement.rs");

type Part = (&'static str, fn(&mut Suite));
const PARTS: &[Part] = &[
    ("governance", governance_cases),
    ("proposal", proposal_cases),
    ("activation", activation_cases),
    ("reservation", reservation_cases),
    ("graduation", graduation_cases),
    ("overtaken", overtaken_cases),
    ("markets", market_cases),
    ("shape", shape_cases),
    ("order", order_cases),
    ("funding", funding_cases),
    ("measurement", measurement_cases),
];

/// HARNESS_PARTS limits a run to some parts (comma separated). The inventory comparison needs all.
#[test]
fn register_program() {
    let only = std::env::var("HARNESS_PARTS").unwrap_or_default();
    let mut suite = Suite::new();
    for (name, part) in PARTS {
        if only.is_empty() || only.split(',').any(|p| p == *name) {
            part(&mut suite);
        }
    }
    suite.finish();
}
