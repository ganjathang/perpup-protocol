// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Both lines side by side on one FEED: a market of the released line keeps working on its Register and Curve
//! while markets of this line start on their own, the same coin included, and no program takes the other line's
//! records.
//!
//! HARNESS_G3_{WRAPPER,VERIFIER,CORE,ADAPTER,MATCHER}_ELF name the programs of the released line's candidate,
//! HARNESS_{REGISTER,CURVE,FEED}_ELF its Register, Curve and FEED; the other variables are those of `graduation.rs`.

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
    include!("coexistence/old.rs");
}

/// This line's release.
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
    include!("../../../g0003/harness/tests/curve/model.rs");
    include!("../../../g0003/harness/tests/shared/platform.rs");
    include!("../../../g0003/harness/tests/curve/instructions.rs");
    include!("../../../g0003/harness/tests/shared/slots.rs");
    include!("../../../g0003/harness/tests/shared/runner.rs");
    include!("../../../g0003/harness/tests/shared/steps.rs");
    include!("../../../g0003/harness/tests/curve/steps.rs");
    include!("../../../g0003/harness/tests/graduation/publisher.rs");
    include!("graduation/world.rs");
    include!("graduation/build.rs");
    include!("graduation/send.rs");
    include!("graduation/trader.rs");
    include!("coexistence/new.rs");
}

#[test]
fn a_released_market_keeps_working_while_a_new_one_starts() {
    let (sim, old_pool) = old::graduated();
    let mut world = new::joined(sim);
    let new_pool = new::starts_a_market(&mut world);
    // Mint A has its released market; its first curve on this line's Register opens all the same.
    new::opens_mint_a(&mut world);
    let sim = old::deposit_works(new::sim(&world));

    // Each Register and each Curve refuses the other line's records.
    let ((old_slot, old_curve), (new_slot, new_curve)) = (old::records(), new::records());
    assert_ne!((old_slot, old_curve), (new_slot, new_curve));
    for (name, refusals) in [("released", old::refuses(&sim, new_slot, new_curve)), ("this", new::refuses(&world, old_slot, old_curve))] {
        for (program, (accepted, from, error)) in ["Register", "Curve"].into_iter().zip(refusals) {
            println!("{name} {program}: {error} for the other line's record");
            assert!(!accepted && from == program, "{name} {program}: {error} from {from}");
        }
    }

    // Each program refuses the other line's pool record.
    let (accepted, program) = old::takes(&sim, new_pool);
    assert!(!accepted && program == "Wrapper", "released Wrapper: {program}");
    let (accepted, program) = new::takes(&world, old_pool);
    assert!(!accepted && program == "Wrapper", "this Wrapper: {program}");
    let verifiers = [("released", old::asserts(&sim, new_pool), old::asserts(&sim, old_pool)), ("this", new::asserts(&world, old_pool), new::asserts(&world, new_pool))];
    for (name, (accepted, program, error), own) in verifiers {
        println!("{name} Verifier: {error} for the other line's record, {} for its own", own.2);
        assert!(!accepted && program == "Verifier", "{name} Verifier: {error} from {program}");
        assert_ne!(error, own.2, "{name} Verifier: the record is what is refused");
    }
}
