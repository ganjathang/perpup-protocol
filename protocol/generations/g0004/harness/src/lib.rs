// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

//! The simulator profiles of the Generation 4 harness, and the check that the upstream programs are those of the pin.

use litesvm::LiteSVM;
use sha2::{Digest, Sha256};

/// `pinned.json`: what `../build.sh` must produce from the pin.
const PINNED: &str = include_str!("../pinned.json");
const PINS: &str = include_str!("../../../../upstream-pins.json");

/// The trading fee, in basis points, of the offer and of the markets that the suites create and compute with. It is 10
/// unless `HARNESS_TRADING_FEE_BPS` names another one when the suites are compiled.
pub const TRADING_FEE_BPS: u64 = match option_env!("HARNESS_TRADING_FEE_BPS") {
    Some(text) => match u64::from_str_radix(text, 10) {
        Ok(fee) if fee >= 10 && fee <= 1_000 => fee,
        _ => panic!("HARNESS_TRADING_FEE_BPS is a number from 10 to 1000"),
    },
    None => 10,
};
/// A trading fee next to it, inside the range as well.
pub const OTHER_TRADING_FEE_BPS: u64 = if TRADING_FEE_BPS == 1_000 { 999 } else { TRADING_FEE_BPS + 1 };

/// What the fee for opening contracts of this value is above the one at 10 basis points. The suites that give a trader
/// little money on purpose add it, so that the same money is left after the opening at every fee.
pub const fn more_fee(value: u64) -> u64 { value * (TRADING_FEE_BPS - 10) / 10_000 }

/// How long a slot takes on the clock of the suites, in milliseconds: `PERPUP_SLOT_MS`, or 216, as the clusters ran
/// at the end of December 2026. From 150 to 600, the bounds of the web pages. The programs count slots and, apart from them, the seconds of the cluster's clock, so
/// a suite that moves one derives the other from this.
pub fn slot_ms() -> u64 {
    match std::env::var("PERPUP_SLOT_MS") {
        Ok(text) => text.parse().ok().filter(|ms| (150..=600).contains(ms)).expect("PERPUP_SLOT_MS is a whole number of milliseconds from 150 to 600"),
        Err(_) => 216,
    }
}
/// The whole seconds that `slots` take.
pub fn seconds_of(slots: u64) -> i64 { (slots * slot_ms() / 1_000) as i64 }
/// The fewest slots that take `seconds` or longer.
pub fn slots_in(seconds: u64) -> u64 { (seconds * 1_000).div_ceil(slot_ms()) }

/// The upstream programs, by the variable that names each.
const UPSTREAM: [(&str, &str); 2] = [("PERPUP_CORE_ELF", "percolator.so"), ("PERPUP_ADAPTER_ELF", "oracle_adapter.so")];

/// Whether `elf` is the program `name` of the pin.
pub fn check_pinned(name: &str, elf: &[u8]) {
    let pinned: serde_json::Value = serde_json::from_str(PINNED).unwrap();
    let pins: serde_json::Value = serde_json::from_str(PINS).unwrap();
    let released = &pins["released"]["g0004"];
    let line = if released.is_null() {
        assert_eq!(pins["next"]["generation"], "g0004", "upstream-pins.json has no line for g0004");
        &pins["next"]
    } else {
        released
    };
    for key in ["percolatorLean", "leanSvm"] {
        assert_eq!(pinned[key], line[key], "pinned.json was made for another {key}");
    }
    let digest: String = Sha256::digest(elf).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(pinned["sha256"][name].as_str(), Some(digest.as_str()), "{name} is not the program of the pin");
}

/// The bytes of the upstream program that `variable` names, checked: load these, not a second read of the file.
pub fn pinned_elf(variable: &str) -> Vec<u8> {
    let (_, name) = UPSTREAM.into_iter().find(|(named, _)| *named == variable).expect("no upstream program");
    let path = std::env::var(variable).unwrap_or_else(|_| panic!("{variable} names no program"));
    let elf = std::fs::read(path).unwrap();
    check_pinned(name, &elf);
    elf
}

/// Every upstream program that the environment names is checked before a simulator exists.
fn check_environment() {
    for (variable, name) in UPSTREAM {
        if let Ok(path) = std::env::var(variable) {
            check_pinned(name, &std::fs::read(path).unwrap());
        }
    }
}

/// The two runtime profiles.
///
/// `baseline` is the simulator default. `direct-mapping` is
/// the profile of the qualified upstream runner: mainnet features of Agave 4.3.2 plus
/// account data direct mapping and the other gates that the simulator's list lacks.
pub fn runtime(profile: &str) -> LiteSVM {
    use agave_feature_set::*;

    check_environment();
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
