// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The compiled matcher and `client/matcher.mjs` on the same inputs. A case whose fill Core holds to "only reduce"
//! runs below `FORWARD`, which stands for Core: it owns the maker's portfolio and its own data is the trade.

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
    w.wait(0);
    let (portfolio, scratch) = (Address::new_unique(), Address::new_unique());
    let mut answered = 0;
    let all = cases();
    for (i, case) in all.iter().enumerate() {
        let closes = case["closes"].as_bool().unwrap();
        let settings = Settings {
            depth: number(case, "depth"), half_spread: number(case, "halfSpread"), skew: number(case, "skew"),
            slope: number(case, "slope"), max_oi: number(case, "maxOi"),
            base_capacity: number(case, "baseCapacity"),
        };
        let context = w.matcher_account(settings, portfolio, 7);
        let mut maker = vec![0; 904];
        maker[104..112].copy_from_slice(&number(case, "capital").to_le_bytes());
        maker[112..120].copy_from_slice(&number(case, "totalLockedMm").to_le_bytes());
        put(&mut w.svm, portfolio, if closes { FORWARD } else { CORE }, maker);
        let data = request(case, 41 + i as u64, 7);
        let quote_accounts = vec![
            AccountMeta::new(context, false), AccountMeta::new_readonly(portfolio, false),
            AccountMeta::new_readonly(INSTRUCTIONS, false),
        ];
        let instruction = if closes {
            put(&mut w.svm, scratch, CORE, data);
            let mut order = vec![23, 1, number(case, "takerBuys") as u8];
            order.extend_from_slice(&number(case, "qty").to_le_bytes());
            order.extend_from_slice(&1u64.to_le_bytes());
            let mut accounts = vec![AccountMeta::new_readonly(MATCHER, false), AccountMeta::new_readonly(scratch, false)];
            accounts.extend(quote_accounts);
            Instruction { program_id: FORWARD, accounts, data: order }
        } else {
            Instruction { program_id: MATCHER, accounts: quote_accounts, data }
        };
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
    println!("{profile}: {} cases, {answered} quoted, {} refused", all.len(), all.len() - answered);
}

#[test]
fn the_program_answers_as_the_client() {
    run("baseline");
}

#[test]
fn the_program_answers_as_the_client_with_direct_mapping() {
    run("direct-mapping");
}
