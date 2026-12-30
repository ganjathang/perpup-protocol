// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! PumpSwap pools: recorded Mainnet accounts with and without a boost, and each refusal with one thing wrong.
use super::world::*;
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

/// What the quote vault holds less the protocol's and the creator's fees.
fn held(w: &World, p: &Pool) -> u64 {
    let data = w.data(p.pool);
    word(&w.data(p.pc_vault), 64) - word(&data, 271) - word(&data, 279)
}

/// `virtual_quote_reserves` plus both fees: what prices the pool beyond what it holds.
fn boost(w: &World, p: &Pool) -> i128 {
    let data = w.data(p.pool);
    i128::from_le_bytes(data[245..261].try_into().unwrap()) + i128::from(word(&data, 271)) + i128::from(word(&data, 279))
}

fn set_virtual(w: &mut World, p: &Pool, amount: i128) {
    w.change(p.pool, |a| a.data[245..261].copy_from_slice(&amount.to_le_bytes()));
}

#[test]
fn recorded_pools_against_sol_and_usdc() {
    let mut w = World::new();
    let sol = w.whirl("solusdc", SYSTEM);
    // the recorded virtual amount of an unboosted pool is what its fees take out of the quote vault
    for name in ["troll", "punch"] {
        let p = w.pump(name);
        assert_eq!(boost(&w, &p), 0, "{name}");
        let price = w.init_hop(&p, &sol, 3, WORKING).unwrap_or_else(|e| panic!("{name}: {e}"));
        println!("[price] PumpSwap InitHop beside a Whirlpool: {} CU, {} bytes", w.units, w.bytes);
        w.rest();
        w.refresh(price, &p, Some(&sol)).unwrap();
        println!("[price] PumpSwap RefreshHop: {} CU, {} bytes", w.units, w.bytes);
    }
    let p = w.pump("pumpusdc");
    assert_eq!(boost(&w, &p), 0);
    let price = w.init(&p, 3, WORKING).unwrap();
    println!("[price] PumpSwap Init: {} CU, {} bytes", w.units, w.bytes);
    let seen = w.seen(price);
    let base = word(&w.data(p.coin_vault), 64);
    assert_eq!(seen.mark, (u128::from(held(&w, &p)) * 1_000_000_000 / u128::from(base)) as u64);
    assert_eq!(seen.reserve, held(&w, &p));
    w.rest();
    w.refresh(price, &p, None).unwrap();
    println!("[price] PumpSwap Refresh: {} CU", w.units);
}

#[test]
fn a_boosted_pool_is_taken_at_what_people_pay_and_its_depth_is_the_money_held() {
    let mut w = World::new();
    let sol = w.whirl("solusdc", SYSTEM);
    for name in ["solc", "cbucks", "job"] {
        let p = w.pump(name);
        let extra = u64::try_from(boost(&w, &p)).unwrap();
        assert!(extra > 0, "{name}");
        let real = held(&w, &p);
        println!("[price] {name}: held {real}, boost {extra}");
        if p.pc_mint == USDC {
            let price = w.init(&p, 3, WORKING).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_eq!(w.seen(price).reserve, real, "{name}");
        } else {
            let price = w.init_hop(&p, &sol, 3, WORKING).unwrap_or_else(|e| panic!("{name}: {e}"));
            w.rest();
            w.refresh(price, &p, Some(&sol)).unwrap();
        }
    }
    // a minimum between the money held and the price's amount is refused: the boost is not depth
    let p = w.pump("pumpusdc");
    let (real, base) = (held(&w, &p), word(&w.data(p.coin_vault), 64));
    let k = real.ilog2() as u8 + 1;
    let virtual_ = i128::from_le_bytes(w.data(p.pool)[245..261].try_into().unwrap());
    set_virtual(&mut w, &p, virtual_ + i128::from(real));
    assert!(w.init_least(&p, None, 3, (k, 0)).is_err(), "boost counted as depth");
    let price = w.init_least(&p, None, 3, (k - 1, 0)).unwrap();
    assert_eq!(w.seen(price).reserve, real);
    assert_eq!(w.seen(price).mark, (u128::from(2 * real) * 1_000_000_000 / u128::from(base)) as u64);
}

#[test]
fn a_later_boost_prices_without_adding_to_the_reserve() {
    let mut w = World::new();
    let p = w.pump("pumpusdc");
    let price = w.init(&p, 3, WORKING).unwrap();
    let before = w.seen(price);
    let extra = held(&w, &p) / 100;
    let virtual_ = i128::from_le_bytes(w.data(p.pool)[245..261].try_into().unwrap());
    set_virtual(&mut w, &p, virtual_ + i128::from(extra));
    w.rest();
    w.refresh(price, &p, None).unwrap();
    let after = w.seen(price);
    assert_eq!(after.reserve, before.reserve);
    let base = word(&w.data(p.coin_vault), 64);
    assert_eq!(after.pending, (u128::from(held(&w, &p) + extra) * 1_000_000_000 / u128::from(base)) as u64);
    // a virtual amount that takes more than the fees is not the venue's rule
    set_virtual(&mut w, &p, virtual_ - 1);
    w.rest();
    assert!(w.refresh(price, &p, None).is_err());
    set_virtual(&mut w, &p, virtual_ + (1 << 64));
    assert!(w.refresh(price, &p, None).is_err());
}

#[test]
fn a_pool_that_somebody_extended_is_read_and_a_short_one_is_not() {
    let mut w = World::new();
    let p = w.pump("pumpusdc");
    let price = w.init(&p, 3, WORKING).unwrap();
    for length in [287, 300, 643] {
        w.change(p.pool, |a| a.data.resize(length, 0));
        w.rest();
        w.refresh(price, &p, None).unwrap_or_else(|e| panic!("{length}: {e}"));
    }
    w.change(p.pool, |a| a.data.truncate(286));
    w.rest();
    assert!(w.refresh(price, &p, None).is_err());
}

#[test]
fn only_a_stop_of_buying_or_selling_stops_the_look() {
    let mut w = World::new();
    let p = w.pump("pumpusdc");
    let price = w.init(&p, 3, WORKING).unwrap();
    for (flags, open) in [(0u8, true), (1, true), (2, true), (4, true), (7, true), (8, false), (16, false), (0x18, false)] {
        w.change(PUMP_CONFIG, |a| a.data[56] = flags);
        w.rest();
        assert_eq!(w.refresh(price, &p, None).is_ok(), open, "{flags}");
        assert_eq!(w.init(&p, 3, WORKING).is_ok(), open, "{flags}");
    }
}

/// Each thing wrong with a PumpSwap pool.
pub fn wrong() -> Vec<Case> {
    vec![
        ("pool owner", |p| p.pool, |a| a.owner = SYSTEM),
        ("pool discriminator", |p| p.pool, |a| a.data[0] ^= 1),
        ("base vault key", |p| p.pool, |a| a.data[139] ^= 1),
        ("quote vault key", |p| p.pool, |a| a.data[171] ^= 1),
        ("LP key", |p| p.pool, |a| a.data[107] ^= 1),
        ("vault program", |p| p.coin_vault, |a| a.owner = SYSTEM),
        ("vault frozen", |p| p.pc_vault, |a| a.data[108] = 2),
        ("vault mint", |p| p.coin_vault, |a| a.data[0] ^= 1),
        ("base gone", |p| p.coin_vault, |a| set(&mut a.data, 64, 0)),
        ("fees above the vault", |p| p.pool, |a| set(&mut a.data, 271, u64::MAX)),
        ("LP program", |p| p.lp_mint, |a| a.owner = SYSTEM),
        ("LP length", |p| p.lp_mint, |a| a.data.push(0)),
        ("LP not initialized", |p| p.lp_mint, |a| a.data[45] = 0),
    ]
}

#[test]
fn each_thing_wrong_with_a_pumpswap_pool_is_refused() {
    let mut w = World::new();
    let p = w.pump("pumpusdc");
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
    // another account in the shared place, with the configuration's own bytes
    let config = w.svm.get_account(&PUMP_CONFIG).unwrap();
    let other = Address::new_unique();
    w.svm.set_account(other, config).unwrap();
    let mut ix = World::refresh_ix(price, &p, None);
    ix.accounts.last_mut().unwrap().pubkey = other;
    assert!(w.send(&[ix], &[]).is_err());
}

#[test]
fn beside_a_pumpswap_pool_the_other_pool_is_a_whirlpool() {
    let mut w = World::new();
    let sol = w.whirl("solusdc", SYSTEM);
    let v4 = w.real("solusdc");
    let troll = w.pump("troll");
    w.init_hop(&troll, &sol, 3, WORKING).unwrap();
    assert!(w.init_hop(&troll, &v4, 3, WORKING).is_err());
    let cpmm = w.cpmm((WSOL, 9), (USDC, 6), Reserves::of(1_000_000_000_000, 150_000_000_000));
    assert!(w.init_hop(&troll, &cpmm, 3, WORKING).is_err());
}

#[test]
fn a_permanent_delegate_is_refused_beside_pumpswap() {
    let mut w = World::new();
    let p = w.pump("pumpusdc");
    w.init(&p, 3, WORKING).unwrap();
    w.change(p.coin_mint, |a| {
        a.data.resize(166, 0);
        a.data.truncate(166);
        a.data[165] = 1;
        a.data.extend_from_slice(&12u16.to_le_bytes());
        a.data.extend_from_slice(&32u16.to_le_bytes());
        a.data.extend_from_slice(&[7; 32]);
    });
    assert!(w.init(&p, 3, WORKING).is_err());
}
