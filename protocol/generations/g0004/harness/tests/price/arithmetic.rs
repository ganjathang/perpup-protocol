// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The compiled program against `sources/price/model.py`, which computes over unbounded integers: random and extreme
//! reserves, states and looks, written into the accounts directly. `fixtures/price_vectors.json` is its output for
//! 900 pool cases and 300 Pyth cases with seed 1; `PERPUP_PRICE_VECTORS` names another file.

use serde_json::Value;
use solana_address::Address;

use super::world::*;

fn vectors() -> Value {
    match std::env::var("PERPUP_PRICE_VECTORS") {
        Ok(path) => serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap(),
        Err(_) => fixture("price_vectors.json"),
    }
}

fn n(value: &Value) -> u64 {
    value.as_u64().unwrap_or_else(|| value.as_i64().unwrap() as u64)
}

fn reserves(v: &Value) -> Reserves {
    Reserves {
        coin: n(&v["vaultCoin"]), pc: n(&v["vaultPc"]), owed_coin: n(&v["owedCoin"]), owed_pc: n(&v["owedPc"]),
        lp: n(&v["lpCount"]), supply: n(&v["supply"]),
    }
}

/// A price account as the case states it, seeded directly.
fn state(case: &Value, kind: u8, pool: &Pool, hop: Option<&Pool>) -> Vec<u8> {
    let s = &case["state"];
    let mut d = vec![0; SIZE];
    set(&mut d, 0, 0xcdf47e9d6323f122);
    d[8] = kind;
    d[9] = n(&case["flags"]) as u8;
    d[10] = n(&case["dec"]) as u8;
    d[11] = s["seeded"].as_bool().unwrap() as u8;
    d[12..16].copy_from_slice(&(n(&s["run"]) as u32).to_le_bytes());
    for (at, name) in [(16, "mark"), (24, "pending"), (32, "pendingSlot"), (101, "pendingTime"), (73, "price"),
        (81, "conf"), (93, "publishTime"), (125, "postedSlot")] {
        set(&mut d, at, n(&s[name]));
    }
    for (i, p) in s["params"].as_array().unwrap().iter().enumerate() {
        d[109 + 2 * i..][..2].copy_from_slice(&(n(p) as u16).to_le_bytes());
    }
    d[136..168].copy_from_slice(pool.pool.as_ref());
    if let Some(hop) = hop {
        d[168..200].copy_from_slice(hop.pool.as_ref());
    }
    d[232] = case["unit"].as_i64().unwrap() as i8 as u8;
    d
}

#[test]
fn pool_looks_match_the_model() {
    let mut w = World::new();
    let all = vectors();
    let (mut accepted, mut refused, mut published) = (0, 0, 0);
    for (i, case) in all["pool"].as_array().unwrap().iter().enumerate() {
        let coin = (Address::new_unique(), 0);
        let pc = (Address::new_unique(), 0);
        let pool = w.pool(coin, pc, reserves(&case["pool"]));
        let hop = (!case["hop"].is_null()).then(|| {
            w.pool((Address::new_unique(), 0), (Address::new_unique(), 0), reserves(&case["hop"]))
        });
        let price = Address::new_unique();
        let data = state(case, hop.is_some() as u8, &pool, hop.as_ref());
        w.put(price, PRICE, data.clone());
        w.clock(n(&case["slot"]), n(&case["time"]) as i64);
        let result = w.refresh(price, &pool, hop.as_ref());
        let expect = &case["expect"];
        if expect.is_null() {
            assert!(result.is_err(), "case {i} must be refused: {case}");
            assert_eq!(w.data(price), data, "case {i}");
            refused += 1;
            continue;
        }
        result.unwrap_or_else(|e| panic!("case {i}: {e}: {case}"));
        let got = w.seen(price);
        let want = Seen {
            seeded: expect["seeded"].as_bool().unwrap(), run: n(&expect["run"]) as u32, mark: n(&expect["mark"]),
            pending: n(&expect["pending"]), pending_slot: n(&expect["pendingSlot"]),
            pending_time: n(&expect["pendingTime"]), price: n(&expect["price"]), conf: n(&expect["conf"]),
            publish_time: n(&expect["publishTime"]), posted_slot: n(&expect["postedSlot"]), depth: n(&expect["depth"]),
            burned: n(&expect["burned"]) as u16, burned_hop: n(&expect["burnedHop"]) as u16,
        };
        assert_eq!(got, want, "case {i}: {case}");
        published += (got.publish_time == n(&case["time"])) as u32;
        accepted += 1;
    }
    println!("[price] pool looks against the model: {accepted} run ({published} published), {refused} refused");
    assert!(accepted > 400 && refused > 100 && published > 50);
}

#[test]
fn pyth_conversions_match_the_model() {
    let mut w = World::new();
    let all = vectors();
    let (mut accepted, mut refused) = (0, 0);
    for (i, case) in all["pyth"].as_array().unwrap().iter().enumerate() {
        let (s, p) = (&case["state"], &case["pyth"]);
        let account = Address::new_unique();
        let feed = [7u8; 32];
        let mut update = vec![0; 134];
        set(&mut update, 0, 0xcdf47e9d6323f122);
        update[40] = 1;
        update[41..73].copy_from_slice(&feed);
        set(&mut update, 73, n(&p["price"]));
        set(&mut update, 81, n(&p["conf"]));
        update[89..93].copy_from_slice(&(p["expo"].as_i64().unwrap() as i32).to_le_bytes());
        set(&mut update, 93, n(&p["publishTime"]));
        set(&mut update, 125, n(&p["postedSlot"]));
        w.put(account, PYTH, update);
        let price = Address::new_unique();
        let mut data = vec![0; SIZE];
        set(&mut data, 0, 0xcdf47e9d6323f122);
        data[8] = 2;
        data[136..168].copy_from_slice(account.as_ref());
        data[168..200].copy_from_slice(&feed);
        data[232] = s["unit"].as_i64().unwrap() as i8 as u8;
        set(&mut data, 240, n(&s["maxAge"]));
        set(&mut data, 248, n(&s["confLimit"]));
        set(&mut data, 93, n(&s["storedTime"]));
        w.put(price, PRICE, data.clone());
        w.clock(n(&case["slot"]), n(&case["time"]) as i64);
        let ix = World::ix(vec![5], price, false,
            vec![solana_instruction::AccountMeta::new_readonly(account, false)]);
        let result = w.send(&[ix], &[]);
        let expect = &case["expect"];
        if expect.is_null() {
            assert!(result.is_err(), "case {i} must be refused: {case}");
            assert_eq!(w.data(price), data, "case {i}");
            refused += 1;
            continue;
        }
        result.unwrap_or_else(|e| panic!("case {i}: {e}: {case}"));
        let d = w.data(price);
        for (at, name) in [(73, "price"), (81, "conf"), (93, "publishTime"), (125, "postedSlot"), (208, "postedSlot")] {
            assert_eq!(word(&d, at), n(&expect[name]), "case {i} {name}: {case}");
        }
        accepted += 1;
    }
    println!("[price] Pyth conversions against the model: {accepted} run, {refused} refused");
    assert!(accepted > 50 && refused > 100);
}
