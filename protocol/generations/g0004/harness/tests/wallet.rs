// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! A wallet that is a program on the released paths, on a pool that this line's graduation made: trading account,
//! collateral, a trade with the pool, a pool deposit and the redemption after the market's end. Its address signs by
//! seeds through CPI and another key pays the network fee. Each path also runs with a plain key in the same place.
//!
//! The programs are named as for `graduation.rs`. The comparison of closes is in `matcher.rs`.

// The shared models also describe records and steps that only their own suites use.
#![allow(dead_code)]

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

/// The released line's simulator record, which here also takes a built-in program.
mod sim {
    include!("../../../g0003/harness/src/sim.rs");

    impl Sim {
        pub fn add_builtin<F>(&mut self, id: Address, function: F)
        where
            F: FnOnce(&mut LiteSVM, Address),
        {
            function(&mut self.svm, id);
        }
    }
}
use sim::Sim;

mod released {
    include!("../../../g0003/harness/fixtures/graduation/graduation_ids.rs");
}
mod own {
    include!("../fixtures/graduation_ids.rs");
}
/// The drafts' identities: this line's release on the released line's Register, Curve, FEED and quote mint.
mod ids {
    pub use super::own::{COMPONENTS, CURVE, POLICY, PRE_STATE, PRE_STATE_SEED, REGISTER, VAULT, VERIFIER, WRAPPER};
    pub use super::released::*;
}

#[path = "wallet/model.rs"]
mod model;
#[path = "wallet/program.rs"]
mod program;

/// The program whose errors `Suite::code` expects.
const PROGRAM: &str = "Wrapper";
/// Schema identifier the Verifier of this release implements.
const SCHEMA: u64 = 2;

include!("../../../g0003/harness/tests/register/model.rs");
include!("../../../g0003/harness/tests/curve/model.rs");
include!("../../../g0003/harness/tests/shared/platform.rs");
include!("../../../g0003/harness/tests/curve/instructions.rs");
include!("curve/opening.rs");
include!("../../../g0003/harness/tests/shared/slots.rs");
include!("../../../g0003/harness/tests/shared/runner.rs");
include!("../../../g0003/harness/tests/shared/steps.rs");
include!("../../../g0003/harness/tests/curve/steps.rs");
include!("../../../g0003/harness/tests/graduation/publisher.rs");
include!("graduation/world.rs");
include!("graduation/build.rs");
include!("lp/world.rs");
include!("wallet/cases.rs");
