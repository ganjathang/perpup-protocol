// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

//! The simulator profiles of the Generation 4 harness.

use litesvm::LiteSVM;

/// The two runtime profiles.
///
/// `baseline` is the simulator default. `direct-mapping` is
/// the profile of the qualified upstream runner: mainnet features of Agave 4.3.2 plus
/// account data direct mapping and the other gates that the simulator's list lacks.
pub fn runtime(profile: &str) -> LiteSVM {
    use agave_feature_set::*;

    match profile {
        "baseline" => LiteSVM::new().with_precompiles(),
        "direct-mapping" => {
            let mut features = LiteSVM::mainnet_feature_set();
            for (gate, slot) in [
                (virtual_address_space_adjustments::ID, 473_472_000),
                (account_data_direct_mapping::ID, 473_904_000),
                (direct_account_pointers_in_program_input::ID, 476_064_000),
                (enable_sha512_syscall::ID, 476_496_000),
                (set_lamports_per_byte_to_2575::ID, 479_520_000),
                (disable_sbpf_v0_v1_v2_deployment::ID, 479_952_000),
            ] {
                features.activate(&gate, slot);
            }
            assert_eq!(features.active().len(), 258);
            LiteSVM::default()
                .with_feature_set(features)
                .with_builtins()
                .with_lamports(1_000_000_000_000_000)
                .with_sysvars()
                .with_feature_accounts()
                .with_default_programs()
                .with_sigverify(true)
                .with_blockhash_check(true)
                .with_precompiles()
        }
        _ => panic!("unknown runtime profile {profile}"),
    }
}
