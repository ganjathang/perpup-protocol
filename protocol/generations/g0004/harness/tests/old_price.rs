// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! What users can still do while a market runs and its last price gets old, while it ends and after it: the same
//! cases on the compiled programs of the released line and of this one.
//!
//! The programs are named as for `coexistence.rs`.

#![allow(dead_code, unused_imports)]

use generation_3_harness::Sim;
use generation_4_harness::pinned_elf;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

/// The released line's programs with its own harness.
mod old {
    use super::*;
    pub mod ids {
        include!("../../../g0003/harness/fixtures/graduation/graduation_ids.rs");
    }
    const PROGRAM: &str = "Wrapper";
    const MAX: u64 = u64::MAX;
    include!("../../../g0003/harness/tests/register/model.rs");
    include!("../../../g0003/harness/tests/curve/model.rs");
    include!("../../../g0003/harness/tests/shared/platform.rs");
    include!("../../../g0003/harness/tests/curve/instructions.rs");
    include!("../../../g0003/harness/tests/curve/opening.rs");
    include!("../../../g0003/harness/tests/shared/slots.rs");
    include!("../../../g0003/harness/tests/shared/runner.rs");
    include!("../../../g0003/harness/tests/shared/steps.rs");
    include!("../../../g0003/harness/tests/curve/steps.rs");
    include!("../../../g0003/harness/tests/graduation/world.rs");
    include!("../../../g0003/harness/tests/graduation/publisher.rs");
    include!("../../../g0003/harness/tests/graduation/transaction.rs");
    include!("../../../g0003/harness/tests/graduation/model.rs");
    include!("../../../g0003/harness/tests/graduation/lifecycle.rs");
    include!("../../../g0003/harness/tests/lp/world.rs");
    include!("../../../g0003/harness/tests/lp/reference.rs");
    include!("old_price/old.rs");
    include!("old_price/cases.rs");
}

/// This line's programs.
mod new {
    use super::*;
    mod released {
        include!("../../../g0003/harness/fixtures/graduation/graduation_ids.rs");
    }
    mod own {
        include!("../fixtures/graduation_ids.rs");
    }
    mod ids {
        pub use super::own::{COMPONENTS, CURVE, POLICY, PRE_STATE, PRE_STATE_SEED, REGISTER, VAULT, VERIFIER, WRAPPER};
        pub use super::released::*;
    }
    const PROGRAM: &str = "Wrapper";
    const SCHEMA: u64 = 2;
    include!("../../../g0003/harness/tests/register/model.rs");
    include!("curve/model.rs");
    include!("shared/platform.rs");
    include!("curve/instructions.rs");
    include!("../../../g0003/harness/tests/shared/slots.rs");
    include!("../../../g0003/harness/tests/shared/runner.rs");
    include!("../../../g0003/harness/tests/shared/steps.rs");
    include!("curve/steps.rs");
    include!("../../../g0003/harness/tests/graduation/publisher.rs");
    include!("graduation/world.rs");
    include!("graduation/build.rs");
    include!("lp/world.rs");
    include!("old_price/new.rs");
    include!("old_price/cases.rs");
    include!("old_price/new_cases.rs");

}

#[test]
fn an_old_price_on_the_released_line() {
    old::checks(&[
        // A request is priced until it expires.
        ("execute a deposit, no later price",             "W1432 W1432 W1432 W1432 W1432 ok    ok    ok"),
        ("execute a withdrawal, no later price",          "W1432 W1432 W1432 W1432 W1432 ok    ok    ok"),
        ("execute a deposit, later price",                "ok    W1433 W1433 W1433 W1433 ok    ok    ok"),
        ("execute a withdrawal, later price",             "ok    W1433 W1433 W1433 W1433 ok    ok    ok"),
        ("withdraw, position in this market", "ok    ok    ok    ok    ok    ok    ok    ok"),
        ("open a trade",                      "ok    M300  M300  M300  M300  M300  M300  M300"),
        ("reduce a trade",                    "ok    M300  M300  M300  M300  M300  M300  M300"),
        ("close a trade",                     "ok    M300  M300  M300  M300  M300  M300  M300"),
        ("collect settled shares",            "ok    ok    ok    ok    ok    ok    ok    ok"),
        ("settle locked shares",              "ok    W1471 W1471 W1471 W1413 W1413 W1413 ok"),
        // Shares are redeemed without a request only after the resolution, and after the locked ones are settled.
        ("redeem shares",                     "W1407 W1407 W1407 W1407 W1407 W1407 W1407 W1415"),
    ]);
}

#[test]
fn an_old_price_on_this_line() {
    new::checks(&[
        // A request is priced for 1,500 slots. From then on its execution returns what it holds.
        ("execute a deposit, no later price",             "W1432 W1432 ok    ok    ok    ok    ok    ok"),
        ("execute a withdrawal, no later price",          "W1432 W1432 ok    ok    ok    ok    ok    ok"),
        ("execute a deposit, later price",                "ok    W1433 ok    ok    ok    ok    ok    ok"),
        ("execute a withdrawal, later price",             "ok    W1433 ok    ok    ok    ok    ok    ok"),
        ("withdraw, position in this market", "ok    ok    ok    ok    C122  C122  ok    ok"),
        ("open a trade",                      "ok    ok    ok    ok    M106  M106  M106  M106"),
        ("reduce a trade",                    "ok    ok    ok    ok    ok    ok    ok    M106"),
        ("close a trade",                     "ok    ok    ok    ok    ok    ok    ok    M106"),
        // Shares are redeemed without a request only after the resolution.
        ("redeem shares",                     "W1407 W1407 W1407 W1407 W1407 W1407 W1407 ok"),
    ]);
}
