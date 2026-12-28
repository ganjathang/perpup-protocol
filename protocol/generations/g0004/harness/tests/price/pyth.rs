// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Pyth: the real push accounts of SOL and JUP, and what is refused.

use solana_address::Address;
use solana_instruction::AccountMeta;

use super::world::*;

const JUP: Address = Address::from_str_const("JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN");
const PUSH_ORACLE: Address = Address::from_str_const("pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT");

fn mint_of(name: &str) -> Address {
    if name == "SOL" { WSOL } else { JUP }
}

fn init_data(unit: i8, mint: Address, max_age: u64, conf_bps: u64) -> Vec<u8> {
    let mut data = vec![4, unit as u8, 0, 0, 0, 0, 0, 0];
    data.extend_from_slice(mint.as_ref());
    data.extend_from_slice(&max_age.to_le_bytes());
    data.extend_from_slice(&conf_bps.to_le_bytes());
    data
}

fn refresh(w: &mut World, price: Address, account: Address) -> Result<(), String> {
    let ix = World::ix(vec![5], price, false, vec![AccountMeta::new_readonly(account, false)]);
    w.send(&[ix], &[])
}

struct Real {
    w: World,
    account: Address,
    price: Address,
}

fn real(name: &str, unit: i8) -> Real {
    let mut w = World::new();
    w.load(&["pyth."]);
    let all = fixture("price_accounts.json");
    let account: Address = all[format!("pyth.{name}")]["address"].as_str().unwrap().parse().unwrap();
    let data = w.data(account);
    // the compiled account is the push oracle's address of this feed, shard 0
    assert_eq!(Address::find_program_address(&[&0u16.to_le_bytes(), &data[41..73]], &PUSH_ORACLE).0, account);
    w.clock(word(&data, 125) + 10, word(&data, 93) as i64 + 5);
    let rest = vec![AccountMeta::new_readonly(account, false)];
    let price = w.create_and(init_data(unit, mint_of(name), 120, 200), rest).unwrap();
    Real { w, account, price }
}

#[test]
fn the_real_sol_and_jup_updates_go_straight_through() {
    for (name, unit, scale) in [("SOL", 0, 100u64), ("JUP", 0, 100), ("JUP", 3, 0)] {
        let mut r = real(name, unit);
        refresh(&mut r.w, r.price, r.account).unwrap();
        let (source, d) = (r.w.data(r.account), r.w.data(r.price));
        let (price, conf) = (word(&source, 73), word(&source, 81));
        // expo -8 to millionths per 10^unit tokens
        let (out, out_conf) = if scale == 0 { (price * 10, conf * 10) } else { (price / scale, conf.div_ceil(scale)) };
        assert_eq!((word(&d, 73), word(&d, 81)), (out, out_conf), "{name}");
        assert_eq!((word(&d, 93), word(&d, 125), word(&d, 208)), (word(&source, 93), word(&source, 125), word(&source, 125)));
        assert_eq!((word(&d, 216), word(&d, 224), &d[41..73]), (0, 0, mint_of(name).as_ref()));
        assert_eq!((word(&d, 296), word(&d, 240)), (1, 0), "{name}");
        println!("[price] Pyth {name} unit {unit}: {} ± {}, {} CU, {} bytes", word(&d, 73), word(&d, 81), r.w.units, r.w.bytes);
    }
}

#[test]
fn what_pyth_refuses() {
    let mut r = real("SOL", 0);
    refresh(&mut r.w, r.price, r.account).unwrap();
    let good = r.w.svm.get_account(&r.account).unwrap();
    let published = word(&good.data, 93);
    let breaks: [(&str, fn(&mut solana_account::Account)); 12] = [
        ("another owner", |a| a.owner = Address::new_unique()),
        ("another discriminator", |a| a.data[0] ^= 1),
        ("partly verified", |a| a.data[40] = 0),
        ("another feed", |a| a.data[41] ^= 1),
        ("price zero", |a| set(&mut a.data, 73, 0)),
        ("price negative", |a| set(&mut a.data, 73, u64::MAX)),
        ("confidence wider than 2 percent", |a| { let p = word(&a.data, 73); set(&mut a.data, 81, p / 40) }),
        ("exponent above zero", |a| a.data[89..93].copy_from_slice(&1i32.to_le_bytes())),
        ("exponent below -18", |a| a.data[89..93].copy_from_slice(&(-19i32).to_le_bytes())),
        ("older than the stored one", |a| { let t = word(&a.data, 93); set(&mut a.data, 93, t - 1) }),
        ("dated 40 seconds ahead", |a| { let t = word(&a.data, 93); set(&mut a.data, 93, t + 45) }),
        ("posted in the future", |a| { let s = word(&a.data, 125); set(&mut a.data, 125, s + 1_000) }),
    ];
    let before = r.w.data(r.price);
    for (name, f) in breaks {
        let mut a = good.clone();
        f(&mut a);
        r.w.svm.set_account(r.account, a).unwrap();
        assert!(refresh(&mut r.w, r.price, r.account).is_err(), "{name}");
        assert_eq!(r.w.data(r.price), before, "{name}");
    }
    r.w.svm.set_account(r.account, good.clone()).unwrap();
    // the same update again writes the same
    refresh(&mut r.w, r.price, r.account).unwrap();
    assert_eq!(r.w.data(r.price), before);
    // another account with the same feed is not the pinned one
    let other = Address::new_unique();
    r.w.svm.set_account(other, good).unwrap();
    assert!(refresh(&mut r.w, r.price, other).is_err(), "another account");
    r.w.clock(r.w.slot + 500, published as i64 + 121);
    assert!(refresh(&mut r.w, r.price, r.account).is_err(), "too old");
    // Init refuses a partly verified account, another mint and limits out of range
    let rest = vec![AccountMeta::new_readonly(r.account, false)];
    for (name, data) in [
        ("a mint without a source", init_data(0, USDC, 120, 200)),
        ("JUP with SOL's account", init_data(0, JUP, 120, 200)),
        ("no age", init_data(0, WSOL, 0, 200)),
        ("age above a day", init_data(0, WSOL, 86_401, 200)),
        ("confidence limit above 100 percent", init_data(0, WSOL, 120, 10_001)),
        ("unit", init_data(19, WSOL, 120, 200)),
    ] {
        assert!(r.w.create_and(data, rest.clone()).is_err(), "{name}");
    }
    r.w.change(r.account, |a| a.data[40] = 0);
    assert!(r.w.create_and(init_data(0, WSOL, 120, 200), rest).is_err(), "partly verified at Init");
}

#[test]
fn a_mint_is_bound_to_its_feed_and_account() {
    let mut w = World::new();
    w.load(&["pyth."]);
    let all = fixture("price_accounts.json");
    let at = |name: &str| -> Address { all[format!("pyth.{name}")]["address"].as_str().unwrap().parse().unwrap() };
    let (sol, jup) = (at("SOL"), at("JUP"));
    let init = |w: &mut World, mint: Address, account: Address| {
        w.create_and(init_data(0, mint, 120, 200), vec![AccountMeta::new_readonly(account, false)])
    };
    assert!(init(&mut w, WSOL, jup).is_err(), "wSOL with JUP's account");
    assert!(init(&mut w, JUP, sol).is_err(), "JUP with SOL's account");
    // a full update of the right feed in another account
    let copy = Address::new_unique();
    let account = w.svm.get_account(&sol).unwrap();
    w.svm.set_account(copy, account).unwrap();
    assert!(init(&mut w, WSOL, copy).is_err(), "another account of the feed");
    // the right account holding another feed
    let other = w.data(jup)[41..73].to_vec();
    w.change(sol, |a| a.data[41..73].copy_from_slice(&other));
    assert!(init(&mut w, WSOL, sol).is_err(), "another feed in the account");
}
