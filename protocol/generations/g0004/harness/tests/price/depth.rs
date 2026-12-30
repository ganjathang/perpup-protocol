// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The least depth of a record, `2^k` of the pool's quote: what a look compares. `Init` records 0 only.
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
    // the product has up to 256 bits, so it is taken in halves of 64
    let half = u128::from(u64::MAX);
    let (lh, ll, rh, rl) = (liquidity >> 64, liquidity & half, root >> 64, root & half);
    ((lh * rh) << 64) + lh * rl + ll * rh + ((ll * rl) >> 64)
}

#[test]
fn init_records_no_least_depth() {
    let mut w = World::new();
    let p = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, 1_000_000_000_000));
    for depths in [(1, 0), (39, 0), (64, 0), (0, 1)] {
        assert!(w.init_deep(&p, None, 0, depths).is_err(), "{depths:?}");
    }
    let price = w.init_deep(&p, None, 0, (0, 0)).unwrap();
    assert_eq!((w.data(price)[235], w.data(price)[236]), (0, 0));
}

#[test]
fn a_reserve_pool_needs_the_quote_of_its_record() {
    let mut w = World::new();
    let p = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, 1_000_000_000_000));
    let k = floor_log2(1_000_000_000_000);
    assert!(w.init_least(&p, None, 0, (k + 1, 0)).is_err());
    let price = w.init_least(&p, None, 0, (k, 0)).unwrap();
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
    assert!(w.init_least(&p, None, 0, (k + 1, 0)).is_err());
    let price = w.init_least(&p, None, 0, (k, 0)).unwrap();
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
    let hop = w.hop_pool((WSOL, 9), (USDC, 6), Reserves::of(8_000_000_000_000, 1_200_000_000_000));
    let (a, b) = (floor_log2(4_000_000_000_000), floor_log2(1_200_000_000_000));
    assert!(w.init_least(&first, Some(&hop), 0, (a + 1, b)).is_err());
    assert!(w.init_least(&first, Some(&hop), 0, (a, b + 1)).is_err());
    let price = w.init_least(&first, Some(&hop), 0, (a, b)).unwrap();
    assert_eq!((w.data(price)[235], w.data(price)[236]), (a, b));
    w.rest();
    w.refresh(price, &first, Some(&hop)).unwrap();
    w.reserves(&hop, Reserves::of(8_000_000_000_000, (1 << b) - 1));
    w.rest();
    assert!(w.refresh(price, &first, Some(&hop)).is_err());
}

/// A Whirlpool with this liquidity and root. With `first` its quote is its first token: the recorded pool with its two
/// tokens, vaults and owed fees exchanged.
fn made(w: &mut World, first: bool, liquidity: u128, root: u128) -> Pool {
    let mut p = w.whirl("solusdc", SYSTEM);
    w.change(p.pool, |a| {
        a.data[49..65].copy_from_slice(&liquidity.to_le_bytes());
        a.data[65..81].copy_from_slice(&root.to_le_bytes());
        if first {
            for (x, y, length) in [(101, 181, 32), (133, 213, 32), (85, 93, 8)] {
                for i in 0..length {
                    a.data.swap(x + i, y + i);
                }
            }
        }
    });
    if first {
        std::mem::swap(&mut p.coin_vault, &mut p.pc_vault);
        std::mem::swap(&mut p.coin_mint, &mut p.pc_mint);
    }
    p
}

/// One unit of liquidity on both sides of a minimum, in both directions, and the two cases of the review in which a
/// cut mantissa answered wrongly.
#[test]
fn a_minimum_is_compared_exactly() {
    const Q: u128 = 1 << 64;
    let cases: [(bool, u128, u128, u8, bool); 10] = [
        // quote the second token: liquidity * root / 2^64
        (false, 1 << 40, Q, 40, true),
        (false, (1 << 40) - 1, Q, 40, false),
        (false, (1 << 40) - 1, Q, 39, true),
        (false, (1 << 39) + 1, 2 * Q - 2, 40, true),
        (false, 1 << 39, 2 * Q - 1, 40, false),
        // quote the first token: liquidity * 2^64 / root
        (true, 1 << 40, Q, 40, true),
        (true, (1 << 40) - 1, Q, 40, false),
        (true, (1 << 40) + 1, Q + 1, 40, true),
        (true, Q - 1, 2 * Q - 1, 63, false),
        (true, Q, 2 * Q - 1, 63, true),
    ];
    for (first, liquidity, root, k, deep) in cases {
        let mut w = World::new();
        let p = made(&mut w, first, liquidity, root);
        let taken = w.init_least(&p, None, 0, (k, 0));
        assert_eq!(taken.is_ok(), deep, "first {first}, liquidity {liquidity}, root {root}, k {k}: {taken:?}");
    }
}
