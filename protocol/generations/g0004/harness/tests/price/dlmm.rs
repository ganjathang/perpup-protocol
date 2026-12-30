// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Meteora DLMM pools: recorded Mainnet pools with the bin arrays of their active bins, the floor of the array index on
//! both sides of zero, the depth at the ends of an array, and each refusal with one thing wrong.
use super::world::*;
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

pub fn active(w: &World, p: &Pool) -> i32 {
    i32::from_le_bytes(w.data(p.pool)[76..80].try_into().unwrap())
}

/// Where bin `id` stands in its array.
pub fn place(id: i32) -> usize {
    56 + 144 * id.rem_euclid(70) as usize
}

/// The amounts of bin `id` in the array of the pool's fourth place, and its stored price.
fn bin(w: &World, p: &Pool, id: i32) -> (u64, u64, u128) {
    let data = w.data(p.lp_mint);
    let at = place(id);
    (word(&data, at), word(&data, at + 8), u128::from_le_bytes(data[at + 16..at + 32].try_into().unwrap()))
}

/// The pool stands at bin `id`, which holds these amounts at this price, and the array is that of `id`.
fn stand(w: &mut World, p: &Pool, id: i32, x: u64, y: u64, price: u128) {
    w.change(p.pool, |a| a.data[76..80].copy_from_slice(&id.to_le_bytes()));
    w.change(p.lp_mint, |a| {
        set(&mut a.data, 8, i64::from(id.div_euclid(70)) as u64);
        let at = place(id);
        set(&mut a.data, at, x);
        set(&mut a.data, at + 8, y);
        a.data[at + 16..at + 32].copy_from_slice(&price.to_le_bytes());
    });
}

/// `price * 10^exp / 2^64`, which the program's ratio gives within one unit.
fn of_price(price: u128, exp: u32) -> u64 {
    let scale = 10u128.pow(exp);
    ((price >> 64) * scale + (((price & u128::from(u64::MAX)) * scale) >> 64)) as u64
}

#[test]
fn recorded_pools_against_usdc_and_through_sol() {
    let mut w = World::new();
    let p = w.dlmm("trump");
    let id = active(&w, &p);
    let (_, _, price) = bin(&w, &p, id);
    // the stored price is the venue's (1 + bin step)^id
    let step = u16::from_le_bytes(w.data(p.pool)[80..82].try_into().unwrap());
    let want = (1.0 + f64::from(step) / 10_000.0).powi(id);
    assert!((price as f64 / 2f64.powi(64) / want - 1.0).abs() < 1e-9);
    let account = w.init(&p, 3, WORKING).unwrap();
    println!("[price] DLMM Init: {} CU, {} bytes", w.units, w.bytes);
    let seen = w.seen(account);
    assert!(seen.mark.abs_diff(of_price(price, 9)) <= 1, "{} {}", seen.mark, of_price(price, 9));
    assert_eq!(seen.reserve, 0);
    w.rest();
    w.refresh(account, &p, None).unwrap();
    println!("[price] DLMM Refresh: {} CU", w.units);

    let jup = w.dlmm("jupsol");
    let sol = w.dlmm("solusdc");
    // a DLMM pool is none of the listed second pools
    assert!(w.init_hop(&jup, &sol, 3, WORKING).is_err());
    let whirl = w.whirl("solusdc", SYSTEM);
    let account = w.init_hop(&jup, &whirl, 3, WORKING).unwrap();
    println!("[price] DLMM and Whirlpool InitHop: {} CU, {} bytes", w.units, w.bytes);
    w.rest();
    w.refresh(account, &jup, Some(&whirl)).unwrap();
    println!("[price] DLMM and Whirlpool RefreshHop: {} CU, {} bytes", w.units, w.bytes);
}

#[test]
fn the_array_of_the_active_bin_is_found_on_both_sides_of_zero() {
    let mut w = World::new();
    let p = w.dlmm("trump");
    let (_, _, price) = bin(&w, &p, active(&w, &p));
    for id in [-443_636, -141, -140, -71, -70, -69, -1, 0, 1, 69, 70, 139, 140, 443_636] {
        stand(&mut w, &p, id, 1, 1, price);
        w.init(&p, 3, WORKING).unwrap_or_else(|e| panic!("{id}: {e}"));
        // the array beside it
        w.change(p.lp_mint, |a| set(&mut a.data, 8, i64::from(id.div_euclid(70) + 1) as u64));
        assert!(w.init(&p, 3, WORKING).is_err(), "{id}");
    }
}

/// A pool whose quote is its second token and, with `first`, the recorded pool with its two mints exchanged.
fn quoted(w: &mut World, first: bool) -> Pool {
    let mut p = w.dlmm("trump");
    if first {
        w.change(p.pool, |a| {
            for i in 0..32 {
                a.data.swap(88 + i, 120 + i);
            }
        });
        std::mem::swap(&mut p.coin_mint, &mut p.pc_mint);
    }
    p
}

#[test]
fn the_depth_is_the_active_bin_and_its_neighbour_on_the_quote_side_within_the_array() {
    const PRICE: u128 = 1 << 64;
    for first in [false, true] {
        for (id, counted) in [(-269, true), (-280, first), (-211, !first)] {
            let mut w = World::new();
            let p = quoted(&mut w, first);
            let amount = |x: u64| if first { (x, 1) } else { (1, x) };
            let beside = if first { id + 1 } else { id - 1 };
            let (x, y) = amount(1 << 30);
            // the neighbour stands in the array only where `counted`
            if counted {
                stand(&mut w, &p, beside, x, y, PRICE);
            }
            stand(&mut w, &p, id, x, y, PRICE);
            let k = if counted { 31 } else { 30 };
            let taken = w.init_least(&p, None, 3, (k, 0));
            assert!(taken.is_ok(), "first {first}, bin {id}: {taken:?}");
            assert!(w.init_least(&p, None, 3, (k + 1, 0)).is_err(), "first {first}, bin {id}");
        }
    }
}

/// Each thing wrong with a DLMM pool and its bin array, which `lp_mint` names.
pub fn wrong() -> Vec<Case> {
    vec![
        ("pool owner", |p| p.pool, |a| a.owner = SYSTEM),
        ("pool discriminator", |p| p.pool, |a| a.data[0] ^= 1),
        ("pool length", |p| p.pool, |a| a.data.push(0)),
        ("disabled", |p| p.pool, |a| a.data[82] = 1),
        ("array owner", |p| p.lp_mint, |a| a.owner = SYSTEM),
        ("array discriminator", |p| p.lp_mint, |a| a.data[0] ^= 1),
        ("array length", |p| p.lp_mint, |a| a.data.push(0)),
        ("array of another pool", |p| p.lp_mint, |a| a.data[24] ^= 1),
        ("array of another index", |p| p.lp_mint, |a| a.data[8] ^= 1),
    ]
}

#[test]
fn each_thing_wrong_with_a_dlmm_pool_is_refused() {
    let mut w = World::new();
    let p = w.dlmm("trump");
    let price = w.init(&p, 3, WORKING).unwrap();
    w.rest();
    let here = place(active(&w, &p));
    let empty = w.data(p.lp_mint);
    assert!(word(&empty, here) | word(&empty, here + 8) != 0);
    for (name, which, f) in wrong() {
        let at = which(&p);
        let account = w.svm.get_account(&at).unwrap();
        w.change(at, f);
        assert!(w.refresh(price, &p, None).is_err(), "{name}");
        w.svm.set_account(at, account).unwrap();
    }
    for (name, from, length) in [("empty bin", here, 16), ("no price", here + 16, 16)] {
        let account = w.svm.get_account(&p.lp_mint).unwrap();
        w.change(p.lp_mint, |a| a.data[from..from + length].fill(0));
        assert!(w.refresh(price, &p, None).is_err(), "{name}");
        w.svm.set_account(p.lp_mint, account).unwrap();
    }
    w.refresh(price, &p, None).unwrap();
}

#[test]
fn a_dlmm_pool_is_taken_once_it_is_open() {
    let mut w = World::new();
    let p = w.dlmm("trump");
    let price = w.init(&p, 3, WORKING).unwrap();
    for kind in [0u8, 1] {
        w.change(p.pool, |a| {
            a.data[86] = kind;
            set(&mut a.data, 816, u64::MAX);
        });
        assert!(w.init(&p, 3, WORKING).is_err(), "{kind}");
        // opening does not come back: a later look does not ask
        w.rest();
        w.refresh(price, &p, None).unwrap();
        w.change(p.pool, |a| set(&mut a.data, 816, 1));
        w.init(&p, 3, WORKING).unwrap();
    }
}

#[test]
fn limit_orders_count_on_their_own_side_in_a_pool_that_takes_them() {
    const PRICE: u128 = 1 << 64;
    let mut w = World::new();
    let p = w.dlmm("trump");
    let id = active(&w, &p);
    stand(&mut w, &p, id - 1, 0, 0, PRICE);
    stand(&mut w, &p, id, 0, 0, PRICE);
    // nothing in either bin but what is written here
    let order = |w: &mut World, bin: i32, open: u64, done: u64, side: u8| {
        w.change(p.lp_mint, |a| {
            set(&mut a.data, place(bin) + 112, open);
            set(&mut a.data, place(bin) + 128, done);
            a.data[place(bin) + 140] = side;
        });
    };
    let kind = |w: &mut World, kind: u8, reward: u8| {
        w.change(p.pool, |a| {
            a.data[35] = kind;
            a.data[264..296].fill(0);
            a.data[408..440].fill(0);
            a.data[439] = reward;
        });
    };
    order(&mut w, id, 0, 0, 0);
    order(&mut w, id - 1, 0, 0, 0);
    kind(&mut w, 2, 1);
    assert!(w.init(&p, 3, WORKING).is_err(), "an empty bin");

    // bids hold the quote: the open amount and the remainder, in the active bin and in the one below
    order(&mut w, id, 1 << 29, 1 << 29, 0);
    order(&mut w, id - 1, 1 << 29, 1 << 29, 0);
    for (function, reward) in [(2, 1), (0, 0)] {
        kind(&mut w, function, reward);
        w.init_least(&p, None, 3, (31, 0)).unwrap();
        assert!(w.init_least(&p, None, 3, (32, 0)).is_err());
    }
    for (function, reward) in [(0, 1), (1, 0), (3, 0)] {
        kind(&mut w, function, reward);
        assert!(w.init(&p, 3, WORKING).is_err(), "{function} {reward}");
    }

    // asks hold the base: the bin gives a price, and no quote
    kind(&mut w, 2, 0);
    order(&mut w, id, 1 << 29, 0, 1);
    order(&mut w, id - 1, 0, 0, 0);
    w.init(&p, 3, WORKING).unwrap();
    assert!(w.init_least(&p, None, 3, (1, 0)).is_err());
}
