// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The depositor's side of a pool against the compiled programs: requests, fees, the reserve, the end of a market
//! and the last holder out, on a pool that this line's graduation made.
//!
//! The programs are named as for `graduation.rs`.

// The shared models also describe records and steps that only their own suites use.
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
    pub use super::own::{COMPONENTS, CURVE, POLICY, PRE_STATE, PRE_STATE_SEED, PRICE, REGISTER, VAULT, VERIFIER, WRAPPER};
    pub use super::released::*;
}

/// The program whose errors `Suite::code` expects.
const PROGRAM: &str = "Wrapper";
/// Schema identifier the Verifier of this release implements.
const SCHEMA: u64 = 2;

#[path = "wallet/model.rs"]
mod model;
use model::Line as PriceLine;

include!("../../../g0003/harness/tests/register/model.rs");
include!("curve/model.rs");
include!("shared/platform.rs");
include!("curve/instructions.rs");
include!("../../../g0003/harness/tests/shared/slots.rs");
include!("../../../g0003/harness/tests/shared/runner.rs");
include!("../../../g0003/harness/tests/shared/steps.rs");
include!("curve/steps.rs");
include!("graduation/publisher.rs");
include!("graduation/world.rs");
include!("graduation/build.rs");
include!("lp/world.rs");
include!("lp/requests.rs");
include!("lp/market.rs");
include!("lp/resolved.rs");
include!("lp/register.rs");
include!("lp/client.rs");
include!("lp/rights.rs");
include!("lp/exits.rs");
include!("lp/reserve.rs");
include!("lp/early_deposit.rs");
include!("lp/faults.rs");
include!("lp/differential.rs");
include!("lp/identity.rs");
include!("lp/handover.rs");
include!("lp/marked.rs");
include!("lp/look.rs");
include!("lp/portfolio.rs");
include!("lp/trading_fee.rs");
include!("lp/waiting_fees.rs");
include!("lp/signed_loss.rs");
include!("lp/in_full.rs");
include!("lp/left.rs");
include!("lp/least.rs");
include!("shared/client_price.rs");
include!("lp/leverage.rs");
include!("lp/quiet.rs");
include!("lp/search.rs");
include!("lp/search_shares.rs");
