// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The compiled program against `sources/price/model.py`, which computes over unbounded integers: random and extreme
//! reserves, states and looks. Looks start from states written into the account; `Init` runs on the same reserves and
//! is held to exact fractions instead of the model's rounding. `fixtures/price_vectors.json` is the model's output for
//! 900 pool cases and 300 Pyth cases with seed 1; `PERPUP_PRICE_VECTORS` names another file.

use serde_json::Value;
use solana_address::Address;

use super::world::*;

pub(super) fn vectors() -> Value {
    match std::env::var("PERPUP_PRICE_VECTORS") {
        Ok(path) => serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap(),
        Err(_) => fixture("price_vectors.json"),
    }
}

pub(super) fn n(value: &Value) -> u64 {
    value.as_u64().unwrap_or_else(|| value.as_i64().unwrap() as u64)
}

pub(super) fn reserves(v: &Value) -> Reserves {
    Reserves {
        coin: n(&v["vaultCoin"]), pc: n(&v["vaultPc"]), owed_coin: n(&v["owedCoin"]), owed_pc: n(&v["owedPc"]),
        lp: n(&v["lpCount"]), supply: n(&v["supply"]),
    }
}

/// A price account as the case states it, seeded directly.
pub(super) fn state(case: &Value, kind: u8, pool: &Pool, hop: Option<&Pool>) -> Vec<u8> {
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
    for (at, name) in [(240, "gap"), (248, "span"), (280, "calm"), (296, "settled")] {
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
            publish_time: n(&expect["publishTime"]), posted_slot: n(&expect["postedSlot"]), gap: n(&expect["gap"]),
            span: n(&expect["span"]), reserve: n(&expect["reserve"]), hop_reserve: n(&expect["hopReserve"]),
            burned: n(&expect["burned"]) as u16, burned_hop: n(&expect["burnedHop"]) as u16, calm: n(&expect["calm"]),
            settled: n(&expect["settled"]),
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
        set(&mut data, 109, n(&s["maxAge"]));
        set(&mut data, 117, n(&s["confLimit"]));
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

#[test]
fn init_on_random_reserves_is_within_the_exact_value() {
    let mut w = World::new();
    let all = vectors();
    let (mut accepted, mut refused) = (0, 0);
    for (i, case) in all["init"].as_array().unwrap().iter().enumerate() {
        let (flags, dec) = (n(&case["flags"]), n(&case["dec"]) as u8);
        let hop = !case["hop"].is_null();
        let (base, quote) = ((Address::new_unique(), dec), if hop { (WSOL, 9) } else { (USDC, 6) });
        // the model's reserves are stated coin and pc; the flags say which of them is the base or the wSOL side
        let side = |r: Reserves, a: (Address, u8), b: (Address, u8), swapped: bool, w: &mut World| {
            let (coin, pc) = if swapped { (b, a) } else { (a, b) };
            w.pool(coin, pc, r)
        };
        let pool = side(reserves(&case["pool"]), base, quote, flags & 1 != 0, &mut w);
        let second = hop.then(|| {
            let (coin, pc) = if flags & 2 != 0 { ((USDC, 6), (WSOL, 9)) } else { ((WSOL, 9), (USDC, 6)) };
            w.hop_pool(coin, pc, reserves(&case["hop"]))
        });
        let unit = case["unit"].as_i64().unwrap() as i8;
        let result = match &second {
            Some(second) => w.init_hop(&pool, second, unit, WORKING),
            None => w.init(&pool, unit, WORKING),
        };
        let expect = &case["expect"];
        let Ok(price) = result else {
            assert!(expect.is_null() || !expect["sure"].as_bool().unwrap(), "case {i} was refused: {case}");
            refused += 1;
            continue;
        };
        assert!(!expect.is_null(), "case {i} must be refused: {case}");
        let s = w.seen(price);
        assert!(n(&expect["low"]) <= s.mark && s.mark <= n(&expect["high"]), "case {i}: {s:?} {case}");
        assert_eq!((s.reserve, s.hop_reserve, s.burned as u64, s.burned_hop as u64),
            (n(&expect["reserve"]), n(&expect["hopReserve"]), n(&expect["burned"]), n(&expect["burnedHop"])), "case {i}");
        assert_eq!((s.pending, s.price, s.settled, s.run), (s.mark, 0, 0, 0), "case {i}");
        accepted += 1;
    }
    println!("[price] Init on random reserves: {accepted} run, {refused} refused");
    assert!(accepted > 300 && refused > 100);
}
