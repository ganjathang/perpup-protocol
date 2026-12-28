// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The way out of every holding with the client's commands, a key and the accounts a node holds: at a price that
//! stopped, through the end of the market, on the curve, and after a takeover across two markets and the close of the
//! first one.
//!
//! The programs are named as for `graduation.rs`. The client's commands need Node.

// The shared models also describe records and steps that only their own suites use.
#![allow(dead_code)]

#![allow(dead_code)]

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
include!("old_price/new.rs");
include!("old_price/cases.rs");
mod client {
    use super::*;
    include!("coexistence/client.rs");
}
include!("exits/client.rs");
include!("exits/journeys.rs");
include!("exits/markets.rs");
include!("exits/safety.rs");
include!("exits/requests.rs");
include!("exits/cuts.rs");
include!("exits/keyonly.rs");
include!("exits/waits.rs");
