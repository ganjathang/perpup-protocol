// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Orca Whirlpool pools: recorded Mainnet accounts of both token orders, and each refusal with one thing wrong.
use super::world::*;
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

/// The price of one whole base in whole quote, from the recorded root, in floating point.
fn by_root(w: &World, p: &Pool, base: Address, decimals: (u8, u8)) -> f64 {
    let data = w.data(p.pool);
    let root = u128::from_le_bytes(data[65..81].try_into().unwrap()) as f64 / 2f64.powi(64);
    let b_per_a = root * root * 10f64.powi(i32::from(decimals.0) - i32::from(decimals.1));
    if base == p.coin_mint { b_per_a } else { 1.0 / b_per_a }
}

/// A vault's amount less the protocol's fees.
fn held(w: &World, p: &Pool, mint: Address) -> u64 {
    let (vault, owed) = if mint == p.coin_mint { (p.coin_vault, 85) } else { (p.pc_vault, 93) };
    word(&w.data(vault), 64) - word(&w.data(p.pool), owed)
}

/// A published price in USDC millionths per `10^unit` base, as whole USDC per whole base.
fn whole(spot: u64, unit: i32) -> f64 {
    spot as f64 / 1e6 / 10f64.powi(unit)
}

#[test]
fn a_real_whirlpool_in_either_token_order() {
    let mut w = World::new();
    let sol = w.whirl("solusdc", SYSTEM);
    assert_eq!((sol.coin_mint, sol.pc_mint), (WSOL, USDC));
    let price = w.init(&sol, 0, WORKING).unwrap();
    let want = by_root(&w, &sol, WSOL, (9, 6));
    let seen = w.seen(price);
    assert!((whole(seen.mark, 0) / want - 1.0).abs() < 1e-5, "{} {want}", whole(seen.mark, 0));
    assert_eq!((seen.reserve, seen.burned), (held(&w, &sol, USDC), 0));
    println!("[price] Whirlpool SOL/USDC ${want:.4}, {} CU, {} bytes", w.units, w.bytes);
    w.rest();
    w.refresh(price, &sol, None).unwrap();
    println!("[price] Whirlpool Refresh: {} CU", w.units);

    // the base is the second side of the pool, and the hop is a Whirlpool too
    let bonk = w.whirl("bonksol", TOKEN);
    assert_eq!(bonk.coin_mint, WSOL);
    let base = bonk.pc_mint;
    let price = w.init_hop(&bonk, &sol, 6, WORKING).unwrap();
    println!("[price] two Whirlpools InitHop: {} CU", w.units);
    let in_sol = by_root(&w, &bonk, base, (9, 5));
    let sol_usdc = by_root(&w, &sol, WSOL, (9, 6));
    let want = in_sol * sol_usdc;
    let seen = w.seen(price);
    assert!((whole(seen.mark, 6) / want - 1.0).abs() < 1e-4, "{} {want}", whole(seen.mark, 3));
    assert_eq!(seen.hop_reserve, held(&w, &sol, USDC));
    let wsol = held(&w, &bonk, WSOL) as f64 * sol_usdc / 1e3;
    assert!((seen.reserve as f64 / wsol - 1.0).abs() < 1e-5, "{} {wsol}", seen.reserve);
    w.rest();
    w.refresh(price, &bonk, Some(&sol)).unwrap();
    println!("[price] two Whirlpools RefreshHop: {} CU, {} bytes", w.units, w.bytes);
}

/// Each thing wrong with the `Oracle` of a Whirlpool with adaptive fees.
pub fn wrong_oracle() -> [(&'static str, fn(&mut solana_account::Account)); 5] {
    [
        ("owner", |a| a.owner = SYSTEM),
        ("size", |a| a.data.push(0)),
        ("discriminator", |a| a.data[0] ^= 1),
        ("pool", |a| a.data[8] ^= 1),
        ("enabled later", |a| set(&mut a.data, 40, u64::MAX >> 1)),
    ]
}

#[test]
fn a_whirlpool_with_adaptive_fees_names_its_oracle_at_init() {
    let mut w = World::new();
    let trump = w.whirl("trump", SYSTEM);
    let oracle = trump.lp_mint;
    let want = by_root(&w, &trump, trump.coin_mint, (6, 6));
    let price = w.init(&trump, 0, WORKING).unwrap();
    let got = whole(w.seen(price).mark, 0);
    assert!((got / want - 1.0).abs() < 1e-5, "{got} {want}");
    // a later look reads neither the Oracle nor what stands in its place
    w.rest();
    w.refresh(price, &Pool { lp_mint: SYSTEM, ..trump }, None).unwrap();

    let without = Pool { lp_mint: SYSTEM, ..trump };
    assert!(w.init(&without, 0, WORKING).is_err(), "no Oracle");
    let account = w.svm.get_account(&oracle).unwrap();
    for (name, f) in wrong_oracle() {
        w.change(oracle, f);
        assert!(w.init(&trump, 0, WORKING).is_err(), "{name}");
        w.svm.set_account(oracle, account.clone()).unwrap();
    }
    let now = w.time as u64;
    w.change(oracle, |a| set(&mut a.data, 40, now));
    w.init(&trump, 0, WORKING).unwrap();
}

/// Each thing wrong with a Whirlpool.
pub fn wrong() -> Vec<Case> {
    vec![
        ("pool owner", |p| p.pool, |a| a.owner = SYSTEM),
        ("pool size", |p| p.pool, |a| a.data.push(0)),
        ("pool discriminator", |p| p.pool, |a| a.data[0] ^= 1),
        ("no liquidity", |p| p.pool, |a| a.data[49..65].fill(0)),
        ("root below the range", |p| p.pool, |a| a.data[65..81].copy_from_slice(&0xffff_ffffu128.to_le_bytes())),
        ("root above the range", |p| p.pool, |a| a.data[65..81].copy_from_slice(&(1u128 << 96).to_le_bytes())),
        ("vault A key", |p| p.pool, |a| a.data[133] ^= 1),
        ("vault B key", |p| p.pool, |a| a.data[213] ^= 1),
        ("vault program", |p| p.coin_vault, |a| a.owner = SYSTEM),
        ("vault length", |p| p.pc_vault, |a| a.data.push(0)),
        ("vault frozen", |p| p.pc_vault, |a| a.data[108] = 2),
        ("vault mint", |p| p.coin_vault, |a| a.data[0] ^= 1),
    ]
}

#[test]
fn each_thing_wrong_with_a_whirlpool_is_refused() {
    let mut w = World::new();
    let p = w.whirl("solusdc", SYSTEM);
    let price = w.init(&p, 0, WORKING).unwrap();
    w.rest();
    for (name, which, f) in wrong() {
        let at = which(&p);
        let account = w.svm.get_account(&at).unwrap();
        w.change(at, f);
        assert!(w.refresh(price, &p, None).is_err(), "{name}");
        w.svm.set_account(at, account).unwrap();
    }
    w.refresh(price, &p, None).unwrap();
    // liquidity in the high word alone is liquidity
    w.change(p.pool, |a| {
        a.data[49..57].fill(0);
        a.data[57] = 1;
    });
    w.rest();
    w.refresh(price, &p, None).unwrap();
    // fees above the vault leave nothing held: the reserve figure is what the pool holds, not its depth, which the
    // active liquidity gives (`depth.rs`)
    w.change(p.pool, |a| set(&mut a.data, 93, u64::MAX));
    w.rest();
    w.refresh(price, &p, None).unwrap();
    assert_eq!(w.seen(price).reserve, 0);
}
