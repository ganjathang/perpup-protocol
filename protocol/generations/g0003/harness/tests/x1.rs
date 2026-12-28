// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Two releases on one platform: the second one has its own Wrapper and Verifier, a successor FEED and
// Core, Adapter and Matcher at other addresses. States, instructions and books are those of the graduation,
// LP and exits suites. tools/run.py sets the environment and compares the results with the inventory.

// The files of the other suites also hold their own cases, which do not run here.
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
    include!(concat!(env!("HARNESS_FIXTURES"), "/x1_ids.rs"));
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
include!("lp/resolved.rs");
include!("lp/markets.rs");
include!("lp/signed.rs");
include!("lp/precedence.rs");
include!("lp/claims.rs");
include!("lp/attribution.rs");
include!("lp/capacity.rs");
include!("lp/portfolio.rs");
include!("lp/conditions.rs");
include!("lp/journeys.rs");
include!("lp/variants.rs");
include!("exits/account.rs");
include!("exits/payout.rs");
include!("exits/sol.rs");
include!("exits/shadow.rs");
include!("exits/quotes.rs");
include!("exits/shares.rs");
include!("exits/compare.rs");
include!("exits/booked.rs");
include!("exits/life.rs");
include!("exits/journeys.rs");
include!("exits/traders.rs");
include!("exits/obstacles.rs");
include!("exits/keeper.rs");
include!("exits/alone.rs");
include!("exits/waits.rs");
include!("exits/cost.rs");
include!("exits/growth.rs");
include!("exits/teeth.rs");
include!("x1/releases.rs");
include!("x1/succession.rs");
include!("x1/leaving.rs");

type Part = (&'static str, fn(&mut Suite));
const PARTS: &[Part] = &[("release", release_change_cases), ("both", both_markets_cases), ("mint", one_mint_cases), ("leaving", leaving_cases)];

/// HARNESS_PARTS limits a run to some parts (comma separated). The inventory comparison needs all.
#[test]
fn x1() {
    let only = std::env::var("HARNESS_PARTS").unwrap_or_default();
    let mut suite = Suite::new();
    for (name, part) in PARTS {
        if only.is_empty() || only.split(',').any(|p| p == *name) {
            part(&mut suite);
        }
    }
    suite.finish();
}
