// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Meteora DAMM v2 pools: recorded Mainnet accounts of the three fee modes, against USDC and SOL, and each refusal with
//! one thing wrong.
use super::world::*;
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

/// The price of one whole token A in whole token B, from the recorded root, in floating point.
fn by_root(w: &World, p: &Pool) -> f64 {
    let data = w.data(p.pool);
    let root = u128::from_le_bytes(data[456..472].try_into().unwrap()) as f64 / 2f64.powi(64);
    let places = |mint: Address| i32::from(w.data(mint)[44]);
    root * root * 10f64.powi(places(p.coin_mint) - places(p.pc_mint))
}

/// The amount that the pool keeps of this token.
fn kept(w: &World, p: &Pool, mint: Address) -> u64 {
    word(&w.data(p.pool), if mint == p.coin_mint { 680 } else { 688 })
}

/// A published price in USDC millionths per `10^unit` base, as whole USDC per whole base.
fn whole(spot: u64, unit: i32) -> f64 {
    spot as f64 / 1e6 / 10f64.powi(unit)
}

/// Fees in both tokens (`cred`, `pearl`), in the second only (`met`) and compounding (`load`, `vlt`); classic mints and
/// Token-2022 mints; a pool that opens at a slot and one that opens at a time.
#[test]
fn recorded_pools_of_each_mode() {
    let mut w = World::new();
    for (name, unit) in [("met", 3), ("pearl", 3), ("cred", 3)] {
        let p = w.damm(name, SYSTEM);
        assert_eq!(p.pc_mint, USDC, "{name}");
        let price = w.init(&p, unit, WORKING).unwrap();
        println!("[price] DAMM v2 {name} Init: {} CU, {} bytes", w.units, w.bytes);
        let want = by_root(&w, &p);
        let seen = w.seen(price);
        assert!((whole(seen.mark, i32::from(unit)) / want - 1.0).abs() < 1e-4, "{name}: {} {want}", seen.mark);
        assert_eq!((seen.reserve, seen.burned), (kept(&w, &p, USDC), 0), "{name}");
        w.rest();
        w.refresh(price, &p, None).unwrap();
        println!("[price] DAMM v2 {name} Refresh: {} CU", w.units);
    }
    let sol = w.whirl("solusdc", TOKEN);
    for (name, unit) in [("load", 6), ("vlt", 6)] {
        let p = w.damm(name, SYSTEM);
        assert_eq!(p.pc_mint, WSOL, "{name}");
        let price = w.init_hop(&p, &sol, unit, WORKING).unwrap();
        println!("[price] DAMM v2 {name} and Whirlpool InitHop: {} CU, {} bytes", w.units, w.bytes);
        w.rest();
        w.refresh(price, &p, Some(&sol)).unwrap();
        println!("[price] DAMM v2 {name} and Whirlpool RefreshHop: {} CU, {} bytes", w.units, w.bytes);
    }
}

/// Two DAMM v2 pools make a route too: the coin against SOL and SOL against USDC.
#[test]
fn two_damm_pools() {
    let mut w = World::new();
    let sol = w.damm("sol", SYSTEM);
    let load = w.damm("load", TOKEN);
    assert_eq!(sol.coin_mint, WSOL);
    let price = w.init_hop(&load, &sol, 6, WORKING).unwrap();
    println!("[price] two DAMM v2 InitHop: {} CU, {} bytes", w.units, w.bytes);
    let want = by_root(&w, &load) * by_root(&w, &sol);
    let seen = w.seen(price);
    assert!((whole(seen.mark, 6) / want - 1.0).abs() < 1e-4, "{} {want}", whole(seen.mark, 6));
    w.rest();
    w.refresh(price, &load, Some(&sol)).unwrap();
    println!("[price] two DAMM v2 RefreshHop: {} CU, {} bytes", w.units, w.bytes);
}

/// `a * b >> 128`, for the amounts of a range.
fn upper(a: u128, b: u128) -> u128 {
    let half = |x: u128| (x >> 64, x & u128::from(u64::MAX));
    let ((a1, a0), (b1, b0)) = (half(a), half(b));
    let (low, one, two) = (a0 * b0, a1 * b0, a0 * b1);
    let middle = (low >> 64) + half(one).1 + half(two).1;
    a1 * b1 + half(one).0 + half(two).0 + (middle >> 64)
}

/// The minima of a pool of one range: what can be sold out of it from the present root to the end of the range, here
/// `liquidity x (root - lowest root)` of the quote, which the amount that the pool keeps can exceed.
#[test]
fn the_depth_of_a_range_is_what_can_be_sold_out_of_it() {
    let mut w = World::new();
    for name in ["met", "pearl", "cred", "sol"] {
        let p = w.damm(name, SYSTEM);
        let data = w.data(p.pool);
        let wide = |at: usize| u128::from_le_bytes(data[at..at + 16].try_into().unwrap());
        let quote = upper(wide(360), wide(456) - wide(424));
        assert!(quote <= u128::from(word(&data, 688)), "{name}");
        let k = quote.ilog2() as u8;
        w.init_deep(&p, None, 3, (k, 0)).unwrap();
        assert!(w.init_deep(&p, None, 3, (k + 1, 0)).is_err(), "{name}");
    }
}

/// The recorded SOL / USDC pool of the largest liquidity stands just above the lowest root of its range: it keeps less
/// than one USDC, and nothing can be sold into it. It gives no price.
#[test]
fn a_pool_at_an_end_of_its_range_is_refused() {
    let mut w = World::new();
    let p = w.damm("edge", SYSTEM);
    let data = w.data(p.pool);
    let wide = |at: usize| u128::from_le_bytes(data[at..at + 16].try_into().unwrap());
    assert!(word(&data, 688) > 0);
    assert_eq!(upper(wide(360), wide(456) - wide(424)), 0);
    assert!(w.init(&p, 3, WORKING).is_err());
}

/// The pool opens at the slot or the time that it names; `Init` waits for it.
#[test]
fn init_waits_for_the_opening() {
    for (name, hop, by_slot) in [("cred", false, true), ("met", false, false), ("load", true, true)] {
        let mut w = World::new();
        let sol = hop.then(|| w.whirl("solusdc", TOKEN));
        let p = w.damm(name, SYSTEM);
        let opens = word(&w.data(p.pool), 472);
        let (slot, time) = AFTER_DAMM;
        w.clock(if by_slot { opens - 1 } else { slot }, if by_slot { time } else { opens as i64 - 1 });
        let open = |w: &mut World| match &sol {
            Some(sol) => w.init_hop(&p, sol, 6, WORKING),
            None => w.init(&p, 3, WORKING),
        };
        assert!(open(&mut w).is_err(), "{name}");
        w.clock(if by_slot { opens } else { slot }, if by_slot { time } else { opens as i64 });
        open(&mut w).unwrap();
    }
}

/// Each thing wrong with a DAMM v2 pool.
pub fn wrong() -> Vec<Case> {
    /// The end of the range at `at` one step from the root.
    fn step(data: &mut [u8], at: usize, by: i128) {
        let root = u128::from_le_bytes(data[456..472].try_into().unwrap());
        data[at..at + 16].copy_from_slice(&root.wrapping_add_signed(by).to_le_bytes());
    }
    /// The root in the place of the end of the range at `at`.
    fn meet(data: &mut [u8], at: usize) {
        let root: [u8; 16] = data[456..472].try_into().unwrap();
        data[at..at + 16].copy_from_slice(&root);
    }
    vec![
        ("pool owner", |p| p.pool, |a| a.owner = SYSTEM),
        ("pool size", |p| p.pool, |a| a.data.push(0)),
        ("pool discriminator", |p| p.pool, |a| a.data[0] ^= 1),
        ("disabled", |p| p.pool, |a| a.data[481] = 1),
        ("unknown fee mode", |p| p.pool, |a| a.data[484] = 3),
        ("older layout", |p| p.pool, |a| a.data[696] = 0),
        ("newer layout", |p| p.pool, |a| a.data[696] = 2),
        ("no liquidity", |p| p.pool, |a| a.data[360..376].fill(0)),
        ("root at the lowest", |p| p.pool, |a| meet(&mut a.data, 424)),
        ("root at the highest", |p| p.pool, |a| meet(&mut a.data, 440)),
        ("root under the range", |p| p.pool, |a| a.data[424..440].fill(0xff)),
        ("root over the range", |p| p.pool, |a| a.data[440..456].fill(0)),
        ("nothing to sell of token B", |p| p.pool, |a| step(&mut a.data, 424, -1)),
        ("nothing to sell of token A", |p| p.pool, |a| step(&mut a.data, 440, 1)),
        ("no token A", |p| p.pool, |a| set(&mut a.data, 680, 0)),
        ("no token B", |p| p.pool, |a| set(&mut a.data, 688, 0)),
        ("vault A key", |p| p.pool, |a| a.data[232] ^= 1),
        ("vault B key", |p| p.pool, |a| a.data[264] ^= 1),
        ("vault program", |p| p.coin_vault, |a| a.owner = SYSTEM),
        ("vault length", |p| p.pc_vault, |a| a.data.push(0)),
        ("vault frozen", |p| p.pc_vault, |a| a.data[108] = 2),
        ("vault mint", |p| p.coin_vault, |a| a.data[0] ^= 1),
        ("mint of the pool", |p| p.pool, |a| a.data[200] ^= 1),
    ]
}

#[test]
fn each_thing_wrong_with_a_damm_pool_is_refused() {
    let mut w = World::new();
    let p = w.damm("cred", SYSTEM);
    let price = w.init(&p, 3, WORKING).unwrap();
    w.rest();
    for (name, which, f) in wrong() {
        let at = which(&p);
        let account = w.svm.get_account(&at).unwrap();
        w.change(at, f);
        assert!(w.refresh(price, &p, None).is_err(), "{name}");
        w.svm.set_account(at, account).unwrap();
    }
    w.refresh(price, &p, None).unwrap();
}
