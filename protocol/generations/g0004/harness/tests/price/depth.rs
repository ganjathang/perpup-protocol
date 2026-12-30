// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The least depth that the opener signs: what it costs to move a price now, `2^k` of the pool's quote.
use super::world::*;
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

fn floor_log2(x: u128) -> u8 {
    (127 - x.leading_zeros()) as u8
}

/// The quote that a Whirlpool's active liquidity gives at its price, `l * root / 2^64` for the second token.
fn virtual_second(w: &World, p: &Pool) -> u128 {
    let data = w.data(p.pool);
    let at = |from: usize| u128::from_le_bytes(data[from..from + 16].try_into().unwrap());
    let (liquidity, root) = (at(49), at(65));
    // both below 2^96, so the product is taken in halves
    (liquidity >> 32) * (root >> 32) + ((liquidity >> 32) * (root & 0xffff_ffff) >> 32)
        + ((liquidity & 0xffff_ffff) * (root >> 32) >> 32)
}

#[test]
fn a_reserve_pool_needs_the_quote_that_the_opener_named() {
    let mut w = World::new();
    let p = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, 1_000_000_000_000));
    let k = floor_log2(1_000_000_000_000);
    assert!(w.init_deep(&p, None, 0, (k + 1, 0)).is_err());
    assert!(w.init_deep(&p, None, 0, (64, 0)).is_err(), "an exponent above 63");
    assert!(w.init_deep(&p, None, 0, (0, 1)).is_err(), "a hop minimum without a hop");
    let price = w.init_deep(&p, None, 0, (k, 0)).unwrap();
    assert_eq!(w.data(price)[235], k);
    w.rest();
    w.refresh(price, &p, None).unwrap();
    w.reserves(&p, Reserves::of(1_000_000_000_000, (1 << k) - 1));
    w.rest();
    assert!(w.refresh(price, &p, None).is_err());
    w.reserves(&p, Reserves::of(1_000_000_000_000, 1 << k));
    w.refresh(price, &p, None).unwrap();
}

#[test]
fn a_whirlpool_needs_the_depth_of_its_active_liquidity_not_of_its_vaults() {
    let mut w = World::new();
    let p = w.whirl("solusdc", SYSTEM);
    let depth = virtual_second(&w, &p);
    let k = floor_log2(depth);
    let held = word(&w.data(p.pc_vault), 64);
    println!("[price] Whirlpool SOL/USDC: active depth {depth}, quote vault {held}");
    assert!(w.init_deep(&p, None, 0, (k + 1, 0)).is_err());
    let price = w.init_deep(&p, None, 0, (k, 0)).unwrap();
    w.rest();
    w.refresh(price, &p, None).unwrap();
    // vaults emptied: the price and the depth stand
    w.change(p.pc_vault, |a| set(&mut a.data, 64, 0));
    w.rest();
    w.refresh(price, &p, None).unwrap();
    // most of the active liquidity gone, with full vaults: no look
    w.change(p.pc_vault, |a| set(&mut a.data, 64, held));
    let liquidity = word(&w.data(p.pool), 49);
    w.change(p.pool, |a| set(&mut a.data, 49, liquidity / 4));
    w.rest();
    assert!(w.refresh(price, &p, None).is_err());
}

#[test]
fn each_pool_of_a_hop_has_its_own_minimum_in_its_own_quote() {
    let mut w = World::new();
    let base = Address::new_unique();
    let first = w.pool((base, 6), (WSOL, 9), Reserves::of(1_000_000_000_000, 4_000_000_000_000));
    let hop = w.pool((WSOL, 9), (USDC, 6), Reserves::of(8_000_000_000_000, 1_200_000_000_000));
    let (a, b) = (floor_log2(4_000_000_000_000), floor_log2(1_200_000_000_000));
    assert!(w.init_deep(&first, Some(&hop), 0, (a + 1, b)).is_err());
    assert!(w.init_deep(&first, Some(&hop), 0, (a, b + 1)).is_err());
    let price = w.init_deep(&first, Some(&hop), 0, (a, b)).unwrap();
    assert_eq!((w.data(price)[235], w.data(price)[236]), (a, b));
    w.rest();
    w.refresh(price, &first, Some(&hop)).unwrap();
    w.reserves(&hop, Reserves::of(8_000_000_000_000, (1 << b) - 1));
    w.rest();
    assert!(w.refresh(price, &first, Some(&hop)).is_err());
}
