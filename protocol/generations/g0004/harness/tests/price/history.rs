// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! One recorded hour of Fartcoin / SOL and SOL / USDC (25 December, a call every 4 s, net reserves of both pools),
//! step by step against `sources/price/model.py`. `sources/price/history.py` writes the fixture.

use solana_address::Address;

use super::world::*;

#[test]
fn a_recorded_hour_step_by_step() {
    let all = fixture("price_history.json");
    let rows: Vec<Vec<u64>> = serde_json::from_value(all["rows"].clone()).unwrap();
    let expect: Vec<Vec<u64>> = serde_json::from_value(all["expect"].clone()).unwrap();
    let mut w = World::new();
    let base = Address::new_unique();
    // a row: slot, time, the coin and SOL of the first pool, SOL and USDC of the second
    let coin_pool = w.pool((base, 6), (WSOL, 9), Reserves::of(rows[0][2], rows[0][3]));
    let sol_pool = w.hop_pool((WSOL, 9), (USDC, 6), Reserves::of(rows[0][4], rows[0][5]));
    w.clock(rows[0][0], rows[0][1] as i64);
    let price = w.init_hop(&coin_pool, &sol_pool, 0, WORKING).unwrap();
    let (mut settled, mut published) = (0, 0);
    for (i, (row, want)) in rows[1..].iter().zip(&expect).enumerate() {
        for (at, amount) in [(coin_pool.coin_vault, row[2]), (coin_pool.pc_vault, row[3]),
            (sol_pool.coin_vault, row[4]), (sol_pool.pc_vault, row[5])] {
            w.change(at, |a| set(&mut a.data, 64, amount));
        }
        w.clock(row[0], row[1] as i64);
        w.refresh(price, &coin_pool, Some(&sol_pool)).unwrap();
        let s = w.seen(price);
        assert_eq!(vec![s.mark, s.price, s.gap, s.settled, s.run as u64], want[1..], "row {i}");
        // every look, sample or not, leaves its own price beside its slot: the coin's price in SOL, then in USDC
        let per_sol = row[3] as u128 * 1_000_000 / row[2] as u128;
        let d = w.data(price);
        assert_eq!((word(&d, 216) as u128, word(&d, 224) >> 16), (per_sol * row[5] as u128 / row[4] as u128, row[0]), "row {i}");
        settled += s.settled;
        published += (s.price != 0) as u64;
    }
    println!("[history] {} looks, published at {published}, settled at {settled}", expect.len());
    assert_eq!((expect.len(), published, settled), (899, 808, 808));
}
