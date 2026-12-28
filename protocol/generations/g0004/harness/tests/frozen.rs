// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The issuer of the collateral freezes one token account: Core's vault, the treasury's account or a holder's.
//! For every instruction of the Curve, the Wrapper and Core that moves the collateral, what still works and what
//! is refused, against the compiled programs.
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
/// The drafts' identities: this line's programs, with the released line's FEED and quote mint.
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
include!("frozen/world.rs");
include!("frozen/curve.rs");
include!("frozen/pool.rs");
include!("frozen/after.rs");
include!("frozen/trader.rs");
