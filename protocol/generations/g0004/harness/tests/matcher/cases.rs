// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The compiled matcher and `client/matcher.mjs` on the same inputs. Every case is asked twice: directly, and by
//! `FORWARD`, which owns the maker's portfolio and whose own data is a trade that says "only reduce". The answer is
//! the same.

use std::process::Command;

use serde_json::Value;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

use crate::world::{put, simulator, Settings, World, CORE, FORWARD, INSTRUCTIONS, MATCHER, ONE, WORKING};

fn number(case: &Value, name: &str) -> u64 {
    case[name].as_str().unwrap_or_else(|| panic!("{name}")).parse().unwrap()
}

fn cases() -> Vec<Value> {
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/quote-cases.mjs");
    let out = Command::new("node").arg(script).output().expect("node");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

/// What Core sends for one row.
fn request(case: &Value, number_: u64, market_id: u64) -> Vec<u8> {
    let mut data = vec![2, 1, 0, 0, 0, 0, 0, 0];
    data.extend_from_slice(&number_.to_le_bytes());
    data.extend([number(case, "takerBuys") as u8, number(case, "oldPrice") as u8, number(case, "makerSide") as u8]);
    data.extend([0; 5]);
    for value in [market_id, number(case, "qty"), number(case, "mark"), number(case, "bandBps"),
        number(case, "makerContracts")] {
        data.extend_from_slice(&value.to_le_bytes());
    }
    data
}

fn run(profile: &str) {
    let mut w = World::new(1_500 * ONE, WORKING);
    w.svm = simulator(profile);
    w.svm.airdrop(&solana_signer::Signer::pubkey(&w.payer), 1_000_000_000_000).unwrap();
    // late enough for a look that is 151 slots old
    w.wait(1_000);
    // at the same place in a bucket of the window as the cases' slot
    while w.slot % 32 != 1_000 % 32 {
        w.wait(1);
    }
    let (portfolio, scratch) = (Address::new_unique(), Address::new_unique());
    let mut answered = 0;
    let all = cases();
    for (i, case) in all.iter().enumerate() {
        let settings = Settings {
            depth: number(case, "depth"), half_spread: number(case, "halfSpread"), skew: number(case, "skew"),
            slope: number(case, "slope"), max_oi: number(case, "maxOi"),
            base_capacity: number(case, "baseCapacity"), ..WORKING
        };
        let context = w.matcher_account(settings, portfolio, 7);
        let mut maker = vec![0; 904];
        maker[104..112].copy_from_slice(&number(case, "capital").to_le_bytes());
        maker[112..120].copy_from_slice(&number(case, "totalLockedMm").to_le_bytes());
        let data = request(case, 41 + i as u64, 7);
        // stands in for `CheckMark` of this slot at the case's mark
        let mut account = w.svm.get_account(&context).unwrap();
        account.data[32..40].copy_from_slice(&w.slot.to_le_bytes());
        account.data[40..48].copy_from_slice(&number(case, "mark").to_le_bytes());
        // and for the look that it records, as many slots before this one as in the case
        let look_slot = match number(case, "lookSlot") {
            0 => 0,
            at => w.slot - (number(case, "slot") - at),
        };
        account.data[88..96].copy_from_slice(&number(case, "lookPrice").to_le_bytes());
        account.data[96..104].copy_from_slice(&look_slot.to_le_bytes());
        account.data[104..112].copy_from_slice(&number(case, "follower").to_le_bytes());
        for (at, word) in [(112, "high"), (120, "low"), (128, "priorHigh"), (136, "priorLow")] {
            account.data[at..at + 8].copy_from_slice(&number(case, word).to_le_bytes());
        }
        w.svm.set_account(context, account).unwrap();
        let quote_accounts = vec![
            AccountMeta::new(context, false), AccountMeta::new_readonly(portfolio, false),
            AccountMeta::new_readonly(INSTRUCTIONS, false),
        ];
        put(&mut w.svm, scratch, CORE, data.clone());
        let mut order = vec![23, 1, number(case, "takerBuys") as u8];
        order.extend_from_slice(&number(case, "qty").to_le_bytes());
        order.extend_from_slice(&1u64.to_le_bytes());
        let mut accounts = vec![AccountMeta::new_readonly(MATCHER, false), AccountMeta::new_readonly(scratch, false)];
        accounts.extend(quote_accounts.clone());
        let start = w.svm.clone();
        for (owner, instruction) in [
            (CORE, Instruction { program_id: MATCHER, accounts: quote_accounts, data }),
            (FORWARD, Instruction { program_id: FORWARD, accounts, data: order }),
        ] {
            w.svm = start.clone();
            put(&mut w.svm, portfolio, owner, maker.clone());
            let got = w.send(&[instruction], &[]);
            let expect = &case["expect"];
            match expect.get("error") {
                Some(code) => {
                    let code = code.as_u64().unwrap();
                    let error = got.expect_err(&format!("case {i} must be refused with {code}: {case}"));
                    assert!(error.contains(&format!("Custom({code})")), "case {i}: {error}, not {code}: {case}");
                }
                None => {
                    got.unwrap_or_else(|e| panic!("case {i}: {e}: {case}\n{}", w.logs.join("\n")));
                    let data = w.data(context);
                    let word = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
                    assert_eq!(&data[..8], b"MRET\0\0\0\0", "case {i}");
                    assert_eq!((word(8), word(16), word(24)),
                        (41 + i as u64, number(expect, "price"), number(expect, "qty")), "case {i}: {case}");
                    answered += 1;
                }
            }
        }
    }
    println!("{profile}: {} cases asked twice, {answered} times quoted, {} times refused", all.len(), 2 * all.len() - answered);
}

#[test]
fn the_program_answers_as_the_client() {
    run("baseline");
}

#[test]
fn the_program_answers_as_the_client_with_direct_mapping() {
    run("direct-mapping");
}
