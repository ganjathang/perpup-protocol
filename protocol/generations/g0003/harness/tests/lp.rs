// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// LP lifecycle of the Wrapper against INTERFACE.md section 11, with every other program real: the pool
// comes from a graduation, prices from the FEED, trades and the end of a market from Core. Expected
// amounts come from an independent reference of the arithmetic, which has its own checks.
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
const PROGRAM: &str = "Wrapper";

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
include!("graduation/lifecycle.rs");
include!("lp/world.rs");
include!("lp/reference.rs");
include!("lp/after.rs");
include!("lp/decision.rs");
include!("lp/checks.rs");
include!("lp/arithmetic.rs");
include!("lp/order.rs");
include!("lp/requests.rs");
include!("lp/execution.rs");
include!("lp/cancel.rs");
include!("lp/settle.rs");
include!("lp/returned.rs");
include!("lp/resolved.rs");
include!("lp/markets.rs");
include!("lp/signed.rs");
include!("lp/precedence.rs");
include!("lp/claims.rs");
include!("lp/attribution.rs");
include!("lp/capacity.rs");
include!("lp/spreads.rs");
include!("lp/portfolio.rs");
include!("lp/conditions.rs");
include!("lp/journeys.rs");
include!("lp/variants.rs");

type Part = (&'static str, fn(&mut Suite));
const PARTS: &[Part] = &[
    ("arithmetic", arithmetic_cases),
    ("requests", request_cases),
    ("execution", execution_cases),
    ("cancel", cancellation_cases),
    ("settle", settlement_cases),
    ("returned", returned_cases),
    ("resolved", resolution_cases),
    ("markets", market_cases),
    ("signed", signed_cases),
    ("precedence", precedence_cases),
    ("claims", claim_cases),
    ("attribution", attribution_cases),
    ("capacity", capacity_cases),
    ("spreads", matcher_spread_cases),
    ("portfolio", portfolio_cases),
    ("isolation", isolation_cases),
    ("conditions", condition_cases),
    ("packets", packet_cases),
    ("journeys", journey_cases),
    ("variants", variant_cases),
];

/// HARNESS_PARTS limits a run to some parts (comma separated). The inventory comparison needs all.
#[test]
fn lp_programs() {
    let only = std::env::var("HARNESS_PARTS").unwrap_or_default();
    let mut suite = Suite::new();
    for (name, part) in PARTS {
        if only.is_empty() || only.split(',').any(|p| p == *name) {
            part(&mut suite);
        }
    }
    suite.finish();
}
