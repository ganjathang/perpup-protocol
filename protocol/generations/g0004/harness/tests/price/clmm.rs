// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Raydium CLMM pools: recorded Mainnet accounts against USDC and SOL, and each refusal with one thing wrong.
use super::world::*;
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

/// The price of one whole token 0 in whole token 1, from the recorded root, in floating point.
fn by_root(w: &World, p: &Pool) -> f64 {
    let data = w.data(p.pool);
    let root = u128::from_le_bytes(data[253..269].try_into().unwrap()) as f64 / 2f64.powi(64);
    root * root * 10f64.powi(i32::from(data[233]) - i32::from(data[234]))
}

/// A vault's amount less the protocol's and the fund's fees.
fn held(w: &World, p: &Pool, mint: Address) -> u64 {
    let (vault, protocol, fund) = if mint == p.coin_mint { (p.coin_vault, 309, 1064) } else { (p.pc_vault, 317, 1072) };
    let data = w.data(p.pool);
    word(&w.data(vault), 64) - word(&data, protocol) - word(&data, fund)
}

/// A published price in USDC millionths per `10^unit` base, as whole USDC per whole base.
fn whole(spot: u64, unit: i32) -> f64 {
    spot as f64 / 1e6 / 10f64.powi(unit)
}

#[test]
fn recorded_pools_against_usdc_and_through_sol() {
    let mut w = World::new();
    let sol = w.clmm("solusdc", SYSTEM);
    assert_eq!((sol.coin_mint, sol.pc_mint), (WSOL, USDC));
    let price = w.init(&sol, 3, WORKING).unwrap();
    println!("[price] CLMM Init: {} CU, {} bytes", w.units, w.bytes);
    let want = by_root(&w, &sol);
    let seen = w.seen(price);
    assert!((whole(seen.mark, 3) / want - 1.0).abs() < 1e-5, "{} {want}", whole(seen.mark, 3));
    assert_eq!((seen.reserve, seen.burned), (held(&w, &sol, USDC), 0));
    w.rest();
    w.refresh(price, &sol, None).unwrap();
    println!("[price] CLMM Refresh: {} CU", w.units);

    let ray = w.clmm("raysol", TOKEN);
    assert_eq!(ray.coin_mint, WSOL);
    let price = w.init_hop(&ray, &sol, 3, WORKING).unwrap();
    println!("[price] two CLMM InitHop: {} CU, {} bytes", w.units, w.bytes);
    let want = want / by_root(&w, &ray);
    let seen = w.seen(price);
    assert!((whole(seen.mark, 3) / want - 1.0).abs() < 1e-4, "{} {want}", whole(seen.mark, 3));
    assert_eq!(seen.hop_reserve, held(&w, &sol, USDC));
    w.rest();
    w.refresh(price, &ray, Some(&sol)).unwrap();
    println!("[price] two CLMM RefreshHop: {} CU, {} bytes", w.units, w.bytes);
}

/// The minima: the quote that the active liquidity gives at the current price, `liquidity x root`.
#[test]
fn the_depth_is_what_the_active_liquidity_gives() {
    let mut w = World::new();
    let p = w.clmm("solusdc", SYSTEM);
    let data = w.data(p.pool);
    let wide = |at: usize| u128::from_le_bytes(data[at..at + 16].try_into().unwrap());
    let (liquidity, root) = (wide(237), wide(253));
    // both are below 2^64 and 2^63 here, so their product is a word of 128 bits
    let k = ((liquidity * root) >> 64).ilog2() as u8;
    w.init_least(&p, None, 3, (k, 0)).unwrap();
    assert!(w.init_least(&p, None, 3, (k + 1, 0)).is_err());
}

/// Each thing wrong with a CLMM pool.
pub fn wrong() -> Vec<Case> {
    vec![
        ("pool owner", |p| p.pool, |a| a.owner = SYSTEM),
        ("pool size", |p| p.pool, |a| a.data.push(0)),
        ("pool discriminator", |p| p.pool, |a| a.data[0] ^= 1),
        ("swaps stopped", |p| p.pool, |a| a.data[389] |= 16),
        ("not open", |p| p.pool, |a| set(&mut a.data, 1080, u64::MAX >> 1)),
        ("no liquidity", |p| p.pool, |a| a.data[237..253].fill(0)),
        ("root below the range", |p| p.pool, |a| a.data[253..269].copy_from_slice(&0xffff_ffffu128.to_le_bytes())),
        ("vault 0 key", |p| p.pool, |a| a.data[137] ^= 1),
        ("vault 1 key", |p| p.pool, |a| a.data[169] ^= 1),
        ("vault program", |p| p.coin_vault, |a| a.owner = SYSTEM),
        ("vault length", |p| p.pc_vault, |a| a.data.push(0)),
        ("vault frozen", |p| p.pc_vault, |a| a.data[108] = 2),
        ("vault mint", |p| p.coin_vault, |a| a.data[0] ^= 1),
        ("mint of the pool", |p| p.pool, |a| a.data[105] ^= 1),
    ]
}

#[test]
fn each_thing_wrong_with_a_clmm_pool_is_refused() {
    let mut w = World::new();
    let p = w.clmm("solusdc", SYSTEM);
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
    // every other bit of the status stops something else than swaps
    w.change(p.pool, |a| a.data[389] = !16);
    w.rest();
    w.refresh(price, &p, None).unwrap();
}
