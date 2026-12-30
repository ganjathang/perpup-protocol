// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Price programs with one place of a reader changed (`sources/testing/faults.mjs`): what the other cases of this suite
// expect is exactly what each of them gets wrong. Included at the root of the suite, where `harness/faults.mjs` names
// its test.

use price::world::*;

/// `harness/faults.mjs` reads from the line printed here which faults a test loads, and from `caught` which it catches.
fn changed_build(name: &str) -> World {
    println!("[changed build] {name}");
    World::with(&format!("{}/fault_{name}.so", std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory")))
}

fn caught(name: &str) {
    println!("[caught] {name}");
}

#[test]
fn faulty_readers_are_caught() {
    // an exponent of a least depth taken at `Init`: the program takes 0 only
    let mut w = changed_build("depth_zero");
    let pool = w.cpmm((solana_address::Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, 2_000_000_000_000));
    assert!(w.init_deep(&pool, None, 0, (1, 0)).is_ok());
    caught("depth_zero");

    // a creator's fee left in the reserve: another price than the right one
    let mut w = changed_build("cpmm_creator_fee");
    let pool = w.cpmm((solana_address::Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, 2_000_000_000_000));
    w.change(pool.pool, |a| set(&mut a.data, 397, 500_000_000_000));
    let price = w.init(&pool, 0, WORKING).unwrap();
    assert_ne!(w.seen(price).mark, 4_000_000);
    caught("cpmm_creator_fee");

    // the status of swaps not asked: a stopped pool is read
    let mut w = changed_build("cpmm_status");
    let pool = w.real_cpmm("near");
    w.change(pool.pool, |a| a.data[329] = 4);
    w.init(&pool, 0, WORKING).unwrap();
    caught("cpmm_status");

    // the first vault not asked: another account of the same mint gives the price
    let mut w = changed_build("cpmm_vault");
    let pool = w.real_cpmm("near");
    let other = Pool { coin_vault: solana_address::Address::new_unique(), ..pool };
    w.vault(other.coin_vault, pool.coin_mint, 1_000_000_000_000);
    w.init(&other, 0, WORKING).unwrap();
    caught("cpmm_vault");

    // the second pool read by the first one's venue: a mixed route is refused
    let mut w = changed_build("cpmm_hop_venue");
    let hop = w.real("solusdc");
    let pool = w.real_cpmm("useless");
    let price = w.init_hop(&pool, &hop, 0, WORKING).unwrap();
    w.rest();
    assert!(w.refresh(price, &pool, Some(&hop)).is_err());
    caught("cpmm_hop_venue");

    // the list of second pools not asked: a pool at any address is taken
    let mut w = changed_build("hop_list");
    let first = w.real("fart");
    let private = w.pool((WSOL, 9), (USDC, 6), Reserves::of(1_000_000_000_000, 100_000_000_000));
    w.init_hop(&first, &private, 0, WORKING).unwrap();
    caught("hop_list");

    // the Oracle's time not asked: a pool that is not yet open is read
    let mut w = changed_build("whirl_oracle");
    let pool = w.whirl("trump", solana_address::Address::new_unique());
    w.change(pool.lp_mint, |a| set(&mut a.data, 40, u64::MAX));
    w.init(&pool, 0, WORKING).unwrap();
    caught("whirl_oracle");

    // a vault not asked: another account of the same mint gives the reserve
    let mut w = changed_build("whirl_vault");
    let pool = w.whirl("solusdc", solana_address::Address::new_unique());
    let other = Pool { pc_vault: solana_address::Address::new_unique(), ..pool };
    w.vault(other.pc_vault, pool.pc_mint, 7);
    let price = w.init(&other, 0, WORKING).unwrap();
    assert!(w.seen(price).reserve <= 7);
    caught("whirl_vault");

    // a stopped CLMM pool read
    let mut w = changed_build("clmm_status");
    let pool = w.clmm("solusdc", solana_address::Address::new_unique());
    w.change(pool.pool, |a| a.data[389] = 16);
    w.init(&pool, 3, WORKING).unwrap();
    caught("clmm_status");

    // the first vault of a CLMM pool asked for by a Whirlpool's offsets
    let mut w = changed_build("clmm_vault");
    let pool = w.clmm("solusdc", solana_address::Address::new_unique());
    assert!(w.init(&pool, 3, WORKING).is_err());
    caught("clmm_vault");

    // the fund's fees left in the reserve
    let mut w = changed_build("clmm_fund");
    let pool = w.clmm("solusdc", solana_address::Address::new_unique());
    let held = word(&w.data(pool.pc_vault), 64) - word(&w.data(pool.pool), 317);
    w.change(pool.pool, |a| set(&mut a.data, 1072, 1_000_000));
    let price = w.init(&pool, 3, WORKING).unwrap();
    assert_eq!(w.seen(price).reserve, held);
    caught("clmm_fund");

    // a disabled DAMM v2 pool read
    let mut w = changed_build("damm_status");
    let pool = w.damm("cred", solana_address::Address::new_unique());
    w.change(pool.pool, |a| a.data[481] = 1);
    w.init(&pool, 3, WORKING).unwrap();
    caught("damm_status");

    // a DAMM v2 pool priced beyond the end of its range, where what is left up to the end wraps around
    let mut w = changed_build("damm_range");
    let pool = w.damm("cred", solana_address::Address::new_unique());
    w.change(pool.pool, |a| {
        let root = u128::from_le_bytes(a.data[456..472].try_into().unwrap());
        a.data[440..456].copy_from_slice(&(root - 1).to_le_bytes());
    });
    w.init(&pool, 3, WORKING).unwrap();
    caught("damm_range");

    // a DAMM v2 pool priced before it opens
    let mut w = changed_build("damm_open");
    let pool = w.damm("cred", solana_address::Address::new_unique());
    w.clock(word(&w.data(pool.pool), 472) - 1, AFTER_DAMM.1);
    w.init(&pool, 3, WORKING).unwrap();
    caught("damm_open");

    // the amount that a pool of one range keeps taken as its depth: the pool at the end of its range is read
    let mut w = changed_build("damm_depth");
    let pool = w.damm("edge", solana_address::Address::new_unique());
    w.init(&pool, 3, WORKING).unwrap();
    caught("damm_depth");

    // a kind of opening that is neither a slot nor a time read as a time
    let mut w = changed_build("damm_kind");
    let pool = w.damm("cred", solana_address::Address::new_unique());
    w.change(pool.pool, |a| a.data[480] = 2);
    w.init(&pool, 3, WORKING).unwrap();
    caught("damm_kind");

    // the protocol's fees left in the reserve
    let mut w = changed_build("whirl_owed");
    let pool = w.whirl("solusdc", solana_address::Address::new_unique());
    let held = word(&w.data(pool.pc_vault), 64);
    w.change(pool.pool, |a| set(&mut a.data, 93, 1_000_000));
    let price = w.init(&pool, 0, WORKING).unwrap();
    assert_eq!(w.seen(price).reserve, held);
    caught("whirl_owed");

    // the fees of a PumpSwap pool left in its quote
    let mut w = changed_build("pump_fees");
    let pool = w.pump("pumpusdc");
    let held = word(&w.data(pool.pc_vault), 64);
    w.change(pool.pool, |a| set(&mut a.data, 279, 1_000_000));
    let price = w.init(&pool, 3, WORKING);
    assert!(price.map_or(true, |p| w.seen(p).reserve > held - 1_000_000));
    caught("pump_fees");

    // the configuration's stop of selling not asked
    let mut w = changed_build("pump_flags");
    let pool = w.pump("pumpusdc");
    w.change(PUMP_CONFIG, |a| a.data[56] = 0x18);
    w.init(&pool, 3, WORKING).unwrap();
    caught("pump_flags");

    // the boost counted as depth
    let mut w = changed_build("pump_boost");
    let pool = w.pump("pumpusdc");
    let real = i128::from(word(&w.data(pool.pc_vault), 64));
    let k = real.ilog2() as u8 + 1;
    w.change(pool.pool, |a| {
        let virtual_ = i128::from_le_bytes(a.data[245..261].try_into().unwrap());
        a.data[245..261].copy_from_slice(&(virtual_ + 2 * real).to_le_bytes());
    });
    w.init_least(&pool, None, 3, (k, 0)).unwrap();
    caught("pump_boost");

    // another pool's bin array
    let mut w = changed_build("dlmm_array");
    let pool = w.dlmm("trump");
    w.change(pool.lp_mint, |a| a.data[24] ^= 1);
    w.init(&pool, 3, WORKING).unwrap();
    caught("dlmm_array");

    // an array that does not hold the active bin
    let mut w = changed_build("dlmm_index");
    let pool = w.dlmm("trump");
    w.change(pool.lp_mint, |a| set(&mut a.data, 8, 7));
    w.init(&pool, 3, WORKING).unwrap();
    caught("dlmm_index");

    // at the first bin of an array the active bin counted twice
    let mut w = changed_build("dlmm_edge");
    let pool = w.dlmm("trump");
    w.change(pool.pool, |a| a.data[76..80].copy_from_slice(&(-280i32).to_le_bytes()));
    w.change(pool.lp_mint, |a| {
        a.data[56..72].copy_from_slice(&[0; 16]);
        set(&mut a.data, 64, 1 << 30);
        set(&mut a.data, 72, 1 << 63);
    });
    w.init_least(&pool, None, 3, (31, 0)).unwrap();
    caught("dlmm_edge");

    // the bytes of a rewarded pool's bin counted as limit orders
    let mut w = changed_build("dlmm_orders");
    let pool = w.dlmm("trump");
    let id = i32::from_le_bytes(w.data(pool.pool)[76..80].try_into().unwrap());
    let at = 56 + 144 * id.rem_euclid(70) as usize;
    w.change(pool.pool, |a| {
        a.data[35] = 0;
        a.data[264] = 1;
    });
    w.change(pool.lp_mint, |a| {
        a.data[at..at + 16].fill(0);
        set(&mut a.data, at + 112, 1);
        a.data[at + 140] = 0;
    });
    w.init(&pool, 3, WORKING).unwrap();
    caught("dlmm_orders");

    // the minimum not asked of a later look
    let mut w = changed_build("depth");
    let pool = w.pool((solana_address::Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000, 1 << 30));
    let price = w.init_least(&pool, None, 0, (30, 0)).unwrap();
    w.reserves(&pool, Reserves::of(1_000_000, 1 << 20));
    w.rest();
    w.refresh(price, &pool, None).unwrap();
    caught("depth");
}
