// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Cases of the Generation 3 Curve against INTERFACE.md sections 0, 5.2, 7, 9.1, 14 and 15.2, with
// the real Register. Wrapper, Verifier and FEED are test programs (sources/curve/testing).
// tools/run.py sets the environment and compares the results with the inventory.

// The shared model of the Register also describes records that only its own suite reads.
#![allow(dead_code)]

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

mod ids {
    include!(concat!(env!("HARNESS_FIXTURES"), "/curve_ids.rs"));
}

// Record formats and byte helpers of the Register's suite.
include!("register/model.rs");
include!("curve/model.rs");
include!("shared/platform.rs");
include!("curve/world.rs");
include!("curve/instructions.rs");
include!("curve/opening.rs");
include!("shared/slots.rs");
include!("shared/runner.rs");
include!("shared/steps.rs");
include!("curve/steps.rs");
include!("curve/graduation.rs");
include!("curve/trades.rs");
include!("curve/binding.rs");
include!("curve/overtaken.rs");
include!("curve/recovery.rs");
include!("curve/lastsale.rs");
include!("curve/sweeps.rs");
include!("curve/handover.rs");
include!("curve/readback.rs");
include!("curve/shape.rs");
include!("curve/order.rs");
include!("curve/funding.rs");
include!("curve/money.rs");
include!("curve/measurement.rs");

type Part = (&'static str, fn(&mut Suite));
const PARTS: &[Part] = &[
    ("open", open_cases),
    ("trades", trade_cases),
    ("binding", binding_cases),
    ("overtaken", overtaken_cases),
    ("recovery", recovery_cases),
    ("last-sale", last_sale_cases),
    ("removed", removed_cases),
    ("full-burn", full_burn_cases),
    ("sweeps", sweep_cases),
    ("handover", handover_cases),
    ("finalize", finalize_cases),
    ("readback", readback_cases),
    ("shape", shape_cases),
    ("records", record_cases),
    ("order", order_cases),
    ("funding", funding_cases),
    ("money", money_cases),
    ("measurement", measurement_cases),
];

/// HARNESS_PARTS limits a run to some parts (comma separated). The inventory comparison needs all.
#[test]
fn curve_cases() {
    let only = std::env::var("HARNESS_PARTS").unwrap_or_default();
    let mut suite = Suite::new();
    for (name, part) in PARTS {
        if only.is_empty() || only.split(',').any(|p| p == *name) {
            part(&mut suite);
        }
    }
    suite.finish();
}

/// A longer run of the price path cases with other seeds. Run with --ignored.
#[test]
#[ignore = "long run, see the README"]
fn price_bound_long() {
    let mut suite = Suite::new();
    suite.group = "CRV-LASTSALE";
    for seed in 1_001..=1_400 { price_bound(&mut suite, seed, 1_000); }
    suite.finish();
}
