// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! `Init` and `InitHop` on real accounts of Mainnet, and every account that must be refused.

use solana_address::Address;
use solana_instruction::AccountMeta;

use super::world::*;

/// The unit 0 price per token of a real pool, from its vault amounts.
fn ratio(quote: u64, base: u64, base_decimals: i32) -> f64 {
    quote as f64 / base as f64 * 10f64.powi(base_decimals)
}

#[test]
fn a_real_sol_usdc_pool() {
    let mut w = World::new();
    let pool = w.real("solusdc");
    let price = w.init(&pool, 0, WORKING).unwrap();
    println!("[price] create and Init: {} CU, {} bytes", w.units, w.bytes);
    let (coin, pc) = (word(&w.data(pool.coin_vault), 64), word(&w.data(pool.pc_vault), 64));
    let d = w.data(price);
    let owed = (word(&w.data(pool.pool), 192), word(&w.data(pool.pool), 200));
    let s = w.seen(price);
    assert_eq!(s.mark, ((pc - owed.1) as u128 * 1_000_000_000 / (coin - owed.0) as u128) as u64);
    assert!((s.mark as f64 / ratio(pc, coin, 9) - 1.0).abs() < 0.01);
    assert_eq!((s.price, s.publish_time, s.run, s.seeded), (0, 0, 0, false));
    assert_eq!((s.pending, s.pending_slot, s.reserve, s.hop_reserve), (s.mark, w.slot, pc - owed.1, 0));
    // the price of the first look stands beside its word, and nothing is settled yet
    assert_eq!((word(&d, 216), s.settled, s.gap), (s.mark, 0, 0));
    // the first look is at M
    assert_eq!((word(&d, 224) >> 16, word(&d, 224) & 0xFFFF), (w.slot, 0));
    // about 0.01% of the LP count is burned
    assert_eq!(s.burned, 1);
    assert_eq!(&d[41..73], WSOL.as_ref());
    assert_eq!((word(&d, 0), d[40], word(&d, 288), d[8], d[10], d[89..93].to_vec()),
        (0xcdf47e9d6323f122, 1, 3, 0, 9, vec![0xfa, 0xff, 0xff, 0xff]));
    w.rest();
    // 1 % more USDC: this look's price is above M, is kept as it is, and no price is published yet
    w.change(pool.pc_vault, |a| set(&mut a.data, 64, pc + pc / 100));
    w.refresh(price, &pool, None).unwrap();
    let after = w.data(price);
    let spot = ((pc + pc / 100 - owed.1) as u128 * 1_000_000_000 / (coin - owed.0) as u128) as u64;
    assert_eq!((word(&after, 216), word(&after, 224) >> 16, word(&after, 73)), (spot, w.slot, 0));
    assert!(spot > s.mark);
    println!("[price] SOL/USDC ${:.4}, {} CU, {} bytes", s.mark as f64 / 1e6, w.units, w.bytes);
}

#[test]
fn a_real_hop_through_wsol() {
    let mut w = World::new();
    let hop = w.real("solusdc");
    for name in ["fart", "unburned"] {
        let pool = w.real(name);
        let price = w.init_hop(&pool, &hop, 0, WORKING).unwrap();
        println!("[price] {name} create and InitHop: {} CU, {} bytes", w.units, w.bytes);
        let s = w.seen(price);
        let d = w.data(price);
        let net = |p: &Pool| {
            let data = w.data(p.pool);
            (word(&w.data(p.coin_vault), 64) - word(&data, 192), word(&w.data(p.pc_vault), 64) - word(&data, 200))
        };
        let (coin, pc) = net(&pool);
        let (sol, usdc) = net(&hop);
        // wSOL is the coin side of the Fartcoin pool and the pc side of the RAY pool
        let (in_sol, base) = if pool.coin_mint == WSOL { (coin, pc) } else { (pc, coin) };
        let per_sol = in_sol as u128 * 10u128.pow(d[10] as u32) / base as u128;
        assert_eq!(s.mark as u128, per_sol * usdc as u128 / sol as u128, "{name}");
        assert_eq!((s.reserve, s.hop_reserve), ((in_sol as u128 * usdc as u128 / sol as u128) as u64, usdc), "{name}");
        println!("[price] {name}/SOL/USDC ${:.6}, net quote reserves ${:.0} and ${:.0}, burned {} and {} bps",
            s.mark as f64 / 1e6, s.reserve as f64 / 1e6, s.hop_reserve as f64 / 1e6, s.burned, s.burned_hop);
        // the burned share is one per pool: the Fartcoin pool's LP is nearly all burned, RAY's not, SOL/USDC's not
        match name {
            "fart" => assert!(s.burned > 9_900 && s.burned_hop == 1, "{s:?}"),
            _ => assert!(s.burned < 100 && s.burned_hop == 1, "{s:?}"),
        }
        w.rest();
        w.refresh(price, &pool, Some(&hop)).unwrap();
        println!("[price] {name} RefreshHop: {} CU, {} bytes", w.units, w.bytes);
    }
}

/// A base of 6 decimals against USDC at $2.
pub fn pool(w: &mut World) -> Pool {
    w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, 2_000_000_000_000))
}

/// Every word of an AMM v4 pool and of its accounts that `Init` checks, one wrong at a time.
pub fn wrong() -> Vec<Case> {
    vec![
        ("pool of another program", |p| p.pool, |a| a.owner = Address::new_unique()),
        ("pool not initialized", |p| p.pool, |a| a.data[0] = 0),
        ("pool that may keep orders", |p| p.pool, |a| a.data[0] = 1),
        ("pool disabled", |p| p.pool, |a| a.data[0] = 2),
        ("pool waiting, not open", |p| p.pool, |a| { a.data[0] = 7; set(&mut a.data, 224, u64::MAX) }),
        ("pool of 753 bytes", |p| p.pool, |a| a.data.push(0)),
        ("another coin vault named", |p| p.pool, |a| a.data[336] ^= 1),
        ("another pc vault named", |p| p.pool, |a| a.data[368] ^= 1),
        ("vault not the token program's", |p| p.coin_vault, |a| a.owner = Address::new_unique()),
        ("vault frozen", |p| p.pc_vault, |a| a.data[108] = 2),
        ("vault of another mint", |p| p.coin_vault, |a| a.data[0] ^= 1),
        ("another LP mint named", |p| p.pool, |a| a.data[464] ^= 1),
        ("LP mint not initialized", |p| p.lp_mint, |a| a.data[45] = 0),
        ("LP mint not the token program's", |p| p.lp_mint, |a| a.owner = Address::new_unique()),
        ("base mint not the token program's", |p| p.coin_mint, |a| a.owner = Address::new_unique()),
        ("base mint not initialized", |p| p.coin_mint, |a| a.data[45] = 0),
        ("base decimals differ", |p| p.coin_mint, |a| a.data[44] = 7),
        ("quote decimals wrong", |p| p.pool, |a| set(&mut a.data, 40, 9)),
        ("empty side", |p| p.coin_vault, |a| set(&mut a.data, 64, 0)),
        ("all owed", |p| p.pool, |a| set(&mut a.data, 200, u64::MAX)),
        ("price below the range", |p| p.pc_vault, |a| set(&mut a.data, 64, 1_000)),
        ("price above the range", |p| p.coin_vault, |a| set(&mut a.data, 64, 1)),
    ]
}

#[test]
fn what_init_refuses() {
    let mut w = World::new();
    let good = pool(&mut w);
    let base = good.coin_mint;
    w.init(&good, 0, WORKING).unwrap();
    // every word of the pool and of its accounts that Init checks
    for (name, which, f) in wrong() {
        let p = pool(&mut w);
        w.change(which(&p), f);
        assert!(w.init(&p, 0, WORKING).is_err(), "{name}");
    }
    // the quote side must be USDC, the base mint one of the two sides
    let other = w.pool((Address::new_unique(), 6), (Address::new_unique(), 6), Reserves::of(1 << 40, 1 << 40));
    assert!(w.init(&other, 0, WORKING).is_err(), "quote not USDC");
    let p = pool(&mut w);
    let data = WORKING.data(0, 0);
    assert!(w.create_and(data.clone(), World::init_accounts(&p, None, USDC)).is_err(), "USDC as the base");
    assert!(w.create_and(data.clone(), World::init_accounts(&p, None, base)).is_err(), "another pool's mint");
    // the accounts of another pool in place of this pool's
    for i in 1..4 {
        let mut rest = World::init_accounts(&p, None, p.coin_mint);
        rest[i] = World::init_accounts(&good, None, base)[i].clone();
        assert!(w.create_and(data.clone(), rest).is_err(), "account {i} of another pool");
    }
    let mut short = World::init_accounts(&p, None, p.coin_mint);
    short.pop();
    assert!(w.create_and(data.clone(), short).is_err(), "an account too few");
    for unit in [-10i8, 19, 14, -7] {
        assert!(w.init(&p, unit, WORKING).is_err(), "unit {unit}");
    }
    let bad = [
        Params { rest_slots: 0, ..WORKING }, Params { gap_slots: 16, ..WORKING }, Params { cap_bps: 0, ..WORKING },
        Params { cap_bps: 1_001, ..WORKING }, Params { n_min: 0, ..WORKING }, Params { n_init: 3, ..WORKING },
        Params { floor_bps: 501, ..WORKING }, Params { conf_cap_bps: 10_001, ..WORKING },
    ];
    for params in bad {
        assert!(w.init(&p, 0, params).is_err(), "{params:?}");
    }
    for (at, byte) in [(2, 1), (7, 1)] {
        let mut data = data.clone();
        data[at] = byte;
        assert!(w.create_and(data, World::init_accounts(&p, None, p.coin_mint)).is_err(), "byte {at}");
    }
    let mut long = data.clone();
    long.push(0);
    assert!(w.create_and(long, World::init_accounts(&p, None, p.coin_mint)).is_err(), "25 bytes");
    assert!(w.create_and(vec![6], World::init_accounts(&p, None, p.coin_mint)).is_err(), "no such instruction");
}

#[test]
fn the_price_account_is_new_and_signs() {
    let mut w = World::new();
    let p = pool(&mut w);
    let price = w.init(&p, 0, WORKING).unwrap();
    let before = w.data(price);
    // a second Init, without the signature that only the creator has
    let data = WORKING.data(0, 0);
    let ix = World::ix(data.clone(), price, false, World::init_accounts(&p, None, p.coin_mint));
    assert!(w.send(&[ix], &[]).is_err());
    assert_eq!(w.data(price), before);
    for (owner, size, byte) in [(PRICE, SIZE, 1), (PRICE, SIZE + 8, 0), (Address::new_unique(), SIZE, 0)] {
        let key = solana_keypair::Keypair::new();
        let at = solana_signer::Signer::pubkey(&key);
        let mut bytes = vec![0; size];
        bytes[0] = byte;
        w.put(at, owner, bytes);
        let ix = World::ix(data.clone(), at, true, World::init_accounts(&p, None, p.coin_mint));
        assert!(w.send(&[ix], &[&key]).is_err(), "owner {owner}, {size} bytes, first byte {byte}");
    }
    let key = solana_keypair::Keypair::new();
    let at = solana_signer::Signer::pubkey(&key);
    w.put(at, PRICE, vec![0; SIZE]);
    let ix = World::ix(data, at, false, World::init_accounts(&p, None, p.coin_mint));
    assert!(w.send(&[ix], &[]).is_err(), "no signature");
}

#[test]
fn what_a_refresh_refuses() {
    let mut w = World::new();
    let (p, q) = (pool(&mut w), pool(&mut w));
    let price = w.init(&p, 0, WORKING).unwrap();
    let sol = w.hop_pool((WSOL, 9), (USDC, 6), Reserves::of(1_000_000_000_000, 100_000_000_000));
    let in_sol = w.pool((Address::new_unique(), 6), (WSOL, 9), Reserves::of(1 << 40, 1 << 40));
    let hop = w.init_hop(&in_sol, &sol, 0, WORKING).unwrap();
    w.rest();
    let before = (w.data(price), w.data(hop));
    assert!(w.refresh(price, &q, None).is_err(), "another pool");
    assert!(w.refresh(price, &in_sol, Some(&sol)).is_err(), "a hop on one pool's account");
    assert!(w.refresh(hop, &in_sol, None).is_err(), "one pool on a hop's account");
    assert!(w.refresh(hop, &in_sol, Some(&p)).is_err(), "another hop pool");
    assert!(w.refresh(hop, &p, Some(&sol)).is_err(), "another first pool");
    for i in 0..4 {
        let mut ix = World::refresh_ix(price, &p, None);
        ix.accounts[1 + i] = World::refresh_ix(price, &q, None).accounts[1 + i].clone();
        assert!(w.send(&[ix], &[]).is_err(), "account {i} of another pool");
    }
    // the shared place is not one of the pool's accounts again
    let mut ix = World::refresh_ix(price, &p, None);
    ix.accounts[5] = AccountMeta::new_readonly(p.pool, false);
    assert!(w.send(&[ix], &[]).is_err(), "an account named twice");
    let mut ix = World::refresh_ix(price, &p, None);
    ix.data.push(0);
    assert!(w.send(&[ix], &[]).is_err(), "two bytes of data");
    let mut ix = World::refresh_ix(price, &p, None);
    ix.accounts.push(AccountMeta::new_readonly(USDC, false));
    assert!(w.send(&[ix], &[]).is_err(), "an account too many");
    // a copy of the account under another program is not read
    let copy = Address::new_unique();
    w.put(copy, Address::new_unique(), before.0.clone());
    assert!(w.refresh(copy, &p, None).is_err(), "another owner");
    w.change(p.pool, |a| a.data[0] = 2);
    assert!(w.refresh(price, &p, None).is_err(), "pool disabled");
    w.change(p.pool, |a| a.data[0] = 6);
    w.change(p.pc_vault, |a| set(&mut a.data, 64, 1_000));
    assert!(w.refresh(price, &p, None).is_err(), "price below the range");
    assert_eq!((w.data(price), w.data(hop)), before);
}

/// No venue read today uses the shared place, so whatever stands there, a look writes the same.
#[test]
fn the_shared_place_is_not_read() {
    let mut w = World::new();
    let p = pool(&mut w);
    let price = w.init(&p, 0, WORKING).unwrap();
    w.rest();
    let first = w.svm.clone();
    w.refresh(price, &p, None).unwrap();
    let plain = w.data(price);
    for stranger in [USDC, p.coin_mint, Address::new_unique()] {
        w.svm = first.clone();
        let mut ix = World::refresh_ix(price, &p, None);
        ix.accounts[5] = AccountMeta::new_readonly(stranger, false);
        w.send(&[ix], &[]).unwrap();
        assert_eq!(w.data(price), plain, "{stranger}");
    }
}

#[test]
fn either_side_may_be_usdc_or_wsol() {
    let mut w = World::new();
    let base = Address::new_unique();
    // base 5 decimals against USDC on the coin side: 4 tokens per dollar
    let p = w.pool((USDC, 6), (base, 5), Reserves::of(1_000_000_000, 400_000_000));
    let price = w.create_and(WORKING.data(0, 0), World::init_accounts(&p, None, base)).unwrap();
    assert_eq!((w.seen(price).mark, w.seen(price).reserve, w.data(price)[9]), (250_000, 1_000_000_000, 1));
    // base against wSOL on the coin side, wSOL / USDC with USDC on the coin side: 0.001 SOL at $100
    let first = w.pool((WSOL, 9), (base, 5), Reserves::of(1_000_000_000_000, 100_000_000_000));
    let sol = w.hop_pool((USDC, 6), (WSOL, 9), Reserves::of(1_000_000_000_000, 10_000_000_000_000));
    let price = w.create_and(WORKING.data(1, 0), World::init_accounts(&first, Some(&sol), base)).unwrap();
    let s = w.seen(price);
    assert_eq!((s.mark, s.reserve, s.hop_reserve, w.data(price)[9]), (100_000, 100_000_000_000, 1_000_000_000_000, 3));
    // a base of USDC or wSOL through the hop is refused
    for base in [USDC, WSOL] {
        let first = w.pool((WSOL, 9), (base, 6), Reserves::of(1 << 40, 1 << 40));
        let rest = World::init_accounts(&first, Some(&sol), base);
        assert!(w.create_and(WORKING.data(1, 0), rest).is_err(), "{base}");
    }
}

/// The pools of the fixtures swap with status 6, and their open orders accounts hold nothing.
#[test]
fn the_real_pools_hold_nothing_in_open_orders() {
    let all = fixture("price_accounts.json");
    let bytes = |name: &str| {
        let text = all[name]["data"].as_str().unwrap();
        (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect::<Vec<u8>>()
    };
    for name in ["solusdc", "fart", "unburned"] {
        let pool = bytes(&format!("pool.{name}"));
        assert_eq!(word(&pool, 0), 6, "{name}");
        let orders = bytes(&format!("{name}.openOrders"));
        assert_eq!(&orders[..5], b"serum", "{name}");
        // the pool names this account, and the base and quote totals of it are zero
        let at: Address = all[format!("{name}.openOrders")]["address"].as_str().unwrap().parse().unwrap();
        assert_eq!(&pool[496..528], at.as_ref(), "{name}");
        assert_eq!((word(&orders, 85), word(&orders, 101)), (0, 0), "{name}");
    }
}

/// `InitHop` takes as its second pool only a listed wSOL / USDC pool, each on its own exchange (error 1017).
#[test]
fn a_second_pool_that_is_not_listed_is_refused() {
    let mut w = World::new();
    let first = w.real("fart");
    let reserves = || Reserves::of(1_000_000_000_000, 100_000_000_000);
    // the same pool, byte for byte, at an address that is not listed
    let private = w.pool((WSOL, 9), (USDC, 6), reserves());
    let refused = w.init_hop(&first, &private, 0, WORKING).expect_err("a pool at another address");
    assert!(refused.contains("1017"), "{refused}");
    // a listed address under another exchange
    let listed = w.hop_pool((WSOL, 9), (USDC, 6), reserves());
    let refused = w.init_hop(&first, &Pool { venue: ORCA_WHIRLPOOL, ..listed }, 0, WORKING);
    assert!(refused.is_err());
    w.init_hop(&first, &listed, 0, WORKING).expect("the listed pool");
}
