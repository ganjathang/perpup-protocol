// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Raydium CPMM pools as sources, alone and beside AMM v4 pools: real accounts of Mainnet, the model of the pool
//! arithmetic on the same cases, and every account that must be refused.

use solana_address::Address;
use solana_instruction::AccountMeta;

use super::arithmetic::{n, reserves, state, vectors};
use super::world::*;

/// What the test itself reads of a CPMM pool, apart from the program: each side is the vault less the protocol's, the
/// fund's and the creator's fees.
struct Net {
    coin: u64,
    pc: u64,
    burned: u64,
}

fn net(w: &World, p: &Pool) -> Net {
    let d = w.data(p.pool);
    let side = |vault: Address, i: usize| {
        let held: u128 = [341, 357, 397].iter().map(|at| word(&d, at + 8 * i) as u128).sum();
        (word(&w.data(vault), 64) as u128 - held) as u64
    };
    let lp = word(&d, 333) as u128;
    let supply = word(&w.data(p.lp_mint), 36) as u128;
    Net { coin: side(p.coin_vault, 0), pc: side(p.pc_vault, 1), burned: ((lp - supply.min(lp)) * 10_000 / lp) as u64 }
}

/// Net reserves of an AMM v4 pool.
fn net_v4(w: &World, p: &Pool) -> (u64, u64) {
    let d = w.data(p.pool);
    (word(&w.data(p.coin_vault), 64) - word(&d, 192), word(&w.data(p.pc_vault), 64) - word(&d, 200))
}

#[test]
fn a_real_near_usdc_pool() {
    let mut w = World::new();
    let pool = w.real_cpmm("near");
    let price = w.init(&pool, 0, WORKING).unwrap();
    println!("[price] CPMM create and Init: {} CU, {} bytes", w.units, w.bytes);
    let got = net(&w, &pool);
    // NEAR, 9 decimals, is token 0 and USDC token 1; the fees held are not nothing
    assert_eq!(pool.pc_mint, USDC);
    assert!(got.coin < word(&w.data(pool.coin_vault), 64) && got.pc < word(&w.data(pool.pc_vault), 64));
    let spot = (got.pc as u128 * 1_000_000_000 / got.coin as u128) as u64;
    let d = w.data(price);
    let s = w.seen(price);
    assert_eq!((s.mark, s.pending, s.reserve, s.hop_reserve), (spot, spot, got.pc, 0));
    assert_eq!((s.burned as u64, s.burned_hop), (got.burned, 0));
    assert_eq!((word(&d, 216), word(&d, 224) >> 16), (spot, w.slot));
    assert_eq!((d[8], d[9], d[10], d[232], d[233], d[234]), (0, 0, 9, 0, RAYDIUM_CPMM, 0));
    assert_eq!(&d[41..73], pool.coin_mint.as_ref());
    assert_eq!(&d[136..168], pool.pool.as_ref());
    w.rest();
    w.refresh(price, &pool, None).unwrap();
    println!("[price] CPMM NEAR/USDC ${:.6}, {} CU, {} bytes", s.mark as f64 / 1e6, w.units, w.bytes);
}

/// The first pool a CPMM pool against wSOL, one with a Token-2022 base, and the hop an AMM v4 pool.
#[test]
fn a_real_cpmm_pool_through_an_amm_v4_hop() {
    let mut w = World::new();
    let hop = w.real("solusdc");
    for name in ["useless", "t22"] {
        let pool = w.real_cpmm(name);
        // wSOL is token 0, so the base is the other side
        assert_eq!(pool.coin_mint, WSOL, "{name}");
        let price = w.init_hop(&pool, &hop, 0, WORKING).unwrap();
        println!("[price] {name} CPMM create and InitHop: {} CU, {} bytes", w.units, w.bytes);
        let (a, (sol, usdc)) = (net(&w, &pool), net_v4(&w, &hop));
        let d = w.data(price);
        let per_sol = a.coin as u128 * 10u128.pow(d[10] as u32) / a.pc as u128;
        let s = w.seen(price);
        assert_eq!(s.mark as u128, per_sol * usdc as u128 / sol as u128, "{name}");
        assert_eq!((s.reserve, s.hop_reserve), ((a.coin as u128 * usdc as u128 / sol as u128) as u64, usdc), "{name}");
        assert_eq!(s.burned as u64, a.burned, "{name}");
        assert_eq!((d[8], d[9], d[233], d[234]), (1, 1, RAYDIUM_CPMM, V4), "{name}");
        w.rest();
        w.refresh(price, &pool, Some(&hop)).unwrap();
        println!("[price] {name} CPMM RefreshHop: {} CU, {} bytes", w.units, w.bytes);
    }
    // the second is a Token-2022 coin with a Token-2022 vault
    let pool = w.real_cpmm("t22");
    assert_eq!(w.svm.get_account(&pool.pc_mint).unwrap().owner, TOKEN_2022);
    assert_eq!(w.svm.get_account(&pool.pc_vault).unwrap().owner, TOKEN_2022);
}

#[test]
fn an_amm_v4_pool_through_a_cpmm_hop_and_two_cpmm_pools() {
    let mut w = World::new();
    let hop = w.cpmm((WSOL, 9), (USDC, 6), Reserves::of(1_000_000_000_000, 100_000_000_000));
    let first = w.real("fart");
    let price = w.init_hop(&first, &hop, 0, WORKING).unwrap();
    let d = w.data(price);
    assert_eq!((d[233], d[234]), (V4, RAYDIUM_CPMM));
    let (coin, pc) = net_v4(&w, &first);
    let per_sol = coin as u128 * 10u128.pow(d[10] as u32) / pc as u128;
    assert_eq!(w.seen(price).mark as u128, per_sol * 100_000_000_000 / 1_000_000_000_000);
    w.rest();
    w.refresh(price, &first, Some(&hop)).unwrap();
    let two = w.real_cpmm("useless");
    let price = w.init_hop(&two, &hop, 0, WORKING).unwrap();
    assert_eq!((w.data(price)[233], w.data(price)[234]), (RAYDIUM_CPMM, RAYDIUM_CPMM));
    w.rest();
    w.refresh(price, &two, Some(&hop)).unwrap();
    println!("[price] two CPMM pools RefreshHop: {} CU, {} bytes", w.units, w.bytes);
}

/// The pool cases of the model, whose reserves and owed sums are those of either venue, with a CPMM pool as the first,
/// the second or both.
#[test]
fn cpmm_looks_match_the_model() {
    let mut w = World::new();
    let all = vectors();
    let (mut accepted, mut refused) = (0, 0);
    for (i, case) in all["pool"].as_array().unwrap().iter().enumerate() {
        let hop = !case["hop"].is_null();
        let venues = if hop { [(1, 0), (0, 1), (1, 1)][i % 3] } else { (1, 0) };
        let make = |w: &mut World, venue, r| match venue {
            0 => w.pool((Address::new_unique(), 0), (Address::new_unique(), 0), r),
            _ => w.cpmm((Address::new_unique(), 0), (Address::new_unique(), 0), r),
        };
        let pool = make(&mut w, venues.0, reserves(&case["pool"]));
        let second = hop.then(|| make(&mut w, venues.1, reserves(&case["hop"])));
        let price = Address::new_unique();
        let mut data = state(case, hop as u8, &pool, second.as_ref());
        (data[233], data[234]) = (pool.venue, second.map_or(0, |p| p.venue));
        w.put(price, PRICE, data.clone());
        w.clock(n(&case["slot"]), n(&case["time"]) as i64);
        let result = w.refresh(price, &pool, second.as_ref());
        let expect = &case["expect"];
        if expect.is_null() {
            assert!(result.is_err(), "case {i} must be refused: {case}");
            assert_eq!(w.data(price), data, "case {i}");
            refused += 1;
            continue;
        }
        result.unwrap_or_else(|e| panic!("case {i}: {e}: {case}"));
        let got = w.seen(price);
        for (value, name) in [(got.mark, "mark"), (got.pending, "pending"), (got.price, "price"), (got.conf, "conf"),
            (got.gap, "gap"), (got.reserve, "reserve"), (got.hop_reserve, "hopReserve"), (got.burned as u64, "burned"),
            (got.burned_hop as u64, "burnedHop"), (got.settled, "settled"), (got.calm, "calm")] {
            assert_eq!(value, n(&expect[name]), "case {i} {name}: {case}");
        }
        accepted += 1;
    }
    println!("[price] CPMM looks against the model: {accepted} run, {refused} refused");
    assert!(accepted > 400 && refused > 100);
}

/// A base of 6 decimals against USDC at $2 in a CPMM pool.
fn pool(w: &mut World) -> Pool {
    let mut r = Reserves::of(1_000_000_000_300, 2_000_000_000_300);
    (r.owed_coin, r.owed_pc) = (300, 300);
    w.cpmm((Address::new_unique(), 6), (USDC, 6), r)
}

#[test]
fn a_cpmm_pool_prices_without_what_it_holds_for_others() {
    let mut w = World::new();
    let p = pool(&mut w);
    let price = w.init(&p, 0, WORKING).unwrap();
    assert_eq!((w.seen(price).mark, w.seen(price).reserve), (2_000_000, 2_000_000_000_000));
    // every one of the six sums counts
    for (at, i) in [(341, 0), (357, 0), (397, 0), (349, 1), (365, 1), (405, 1)] {
        let p = pool(&mut w);
        w.change(p.pool, |a| set(&mut a.data, at, 500_000_000_100));
        let price = w.init(&p, 0, WORKING).unwrap();
        let got = net(&w, &p);
        assert_eq!(w.seen(price).mark, (got.pc as u128 * 1_000_000 / got.coin as u128) as u64, "{at}");
        assert_eq!(if i == 0 { got.coin } else { got.pc }, if i == 0 { 500_000_000_000 } else { 1_500_000_000_000 });
    }
}

#[test]
fn what_init_refuses_of_a_cpmm_pool() {
    let mut w = World::new();
    let good = pool(&mut w);
    let base = good.coin_mint;
    w.init(&good, 0, WORKING).unwrap();
    type Break = Box<dyn Fn(&mut World, &Pool)>;
    let at = |which: fn(&Pool) -> Address, f: fn(&mut solana_account::Account)| -> Break {
        Box::new(move |w: &mut World, p: &Pool| w.change(which(p), f))
    };
    let cases: Vec<(&str, Break)> = vec![
        ("pool of another program", at(|p| p.pool, |a| a.owner = Address::new_unique())),
        ("pool of AMM v4", at(|p| p.pool, |a| a.owner = RAYDIUM)),
        ("another account of the program", at(|p| p.pool, |a| a.data[0] ^= 1)),
        ("pool of 636 bytes", at(|p| p.pool, |a| { a.data.pop(); })),
        ("pool of 638 bytes", at(|p| p.pool, |a| a.data.push(0))),
        ("swaps stopped", at(|p| p.pool, |a| a.data[329] = 4)),
        ("all stopped", at(|p| p.pool, |a| a.data[329] = 7)),
        ("not open yet", at(|p| p.pool, |a| set(&mut a.data, 373, u64::MAX))),
        ("another vault 0 named", at(|p| p.pool, |a| a.data[72] ^= 1)),
        ("another vault 1 named", at(|p| p.pool, |a| a.data[104] ^= 1)),
        ("another program of vault 0", at(|p| p.pool, |a| a.data[232..264].copy_from_slice(TOKEN_2022.as_ref()))),
        ("another program of vault 1", at(|p| p.pool, |a| a.data[264..296].copy_from_slice(TOKEN_2022.as_ref()))),
        ("vault frozen", at(|p| p.pc_vault, |a| a.data[108] = 2)),
        ("vault not initialized", at(|p| p.coin_vault, |a| a.data[108] = 0)),
        ("vault of 164 bytes", at(|p| p.coin_vault, |a| { a.data.pop(); })),
        ("vault of another mint", at(|p| p.coin_vault, |a| a.data[0] ^= 1)),
        ("other vault of another mint", at(|p| p.pc_vault, |a| a.data[0] ^= 1)),
        ("another LP mint named", at(|p| p.pool, |a| a.data[136] ^= 1)),
        ("LP mint not initialized", at(|p| p.lp_mint, |a| a.data[45] = 0)),
        ("LP mint of Token-2022", at(|p| p.lp_mint, |a| a.owner = TOKEN_2022)),
        ("LP mint of 83 bytes", at(|p| p.lp_mint, |a| a.data.push(0))),
        ("another mint 0 named", at(|p| p.pool, |a| a.data[168] ^= 1)),
        ("base mint of another program", at(|p| p.coin_mint, |a| a.owner = Address::new_unique())),
        ("base mint not initialized", at(|p| p.coin_mint, |a| a.data[45] = 0)),
        ("classic base mint of 83 bytes", at(|p| p.coin_mint, |a| a.data.push(0))),
        ("base decimals differ", at(|p| p.coin_mint, |a| a.data[44] = 7)),
        ("base decimals of the pool differ", at(|p| p.pool, |a| a.data[331] = 7)),
        ("quote decimals wrong", at(|p| p.pool, |a| a.data[332] = 9)),
        ("empty side", at(|p| p.coin_vault, |a| set(&mut a.data, 64, 0))),
        ("all held for others", at(|p| p.coin_vault, |a| set(&mut a.data, 64, 300))),
        ("more held than there is", at(|p| p.pool, |a| set(&mut a.data, 405, u64::MAX))),
        ("the sums wrap a word", at(|p| p.pool, |a| { set(&mut a.data, 341, u64::MAX); set(&mut a.data, 357, 2) })),
    ];
    for (name, breaks) in &cases {
        let p = pool(&mut w);
        breaks(&mut w, &p);
        assert!(w.init(&p, 0, WORKING).is_err(), "{name}");
    }
    // deposits and withdrawals stopped do not stop swaps; an open time of now is open
    let p = pool(&mut w);
    let now = w.time as u64;
    w.change(p.pool, |a| { a.data[329] = 3; set(&mut a.data, 373, now) });
    w.init(&p, 0, WORKING).unwrap();
    // the vault of a Token-2022 account may be longer than 165 bytes
    let p = w.cpmm_of((Address::new_unique(), 6), TOKEN_2022, (USDC, 6), TOKEN, Reserves::of(1 << 40, 1 << 41));
    w.change(p.coin_vault, |a| { a.data.resize(182, 0); a.data[165] = 2 });
    w.change(p.coin_mint, |a| { a.data.resize(200, 0); a.data[165] = 1 });
    let price = w.init(&p, 0, WORKING).unwrap();
    assert_eq!(w.seen(price).mark, 2_000_000);
    // a vault of a third program, named by the pool, is not read
    let other = Address::new_unique();
    let p = w.cpmm_of((Address::new_unique(), 6), other, (USDC, 6), TOKEN, Reserves::of(1 << 40, 1 << 41));
    w.change(p.coin_mint, |a| a.owner = TOKEN);
    assert!(w.init(&p, 0, WORKING).is_err(), "vault of a third program");
    // the quote side must be USDC, the base mint one of the two sides
    let p = pool(&mut w);
    let data = World::venue_data(WORKING, 0, &p, None);
    assert!(w.create_and(data.clone(), World::init_accounts(&p, None, USDC)).is_err(), "USDC as the base");
    assert!(w.create_and(data.clone(), World::init_accounts(&p, None, base)).is_err(), "another pool's mint");
    for i in 1..4 {
        let mut rest = World::init_accounts(&p, None, p.coin_mint);
        rest[i] = World::init_accounts(&good, None, base)[i].clone();
        assert!(w.create_and(data.clone(), rest).is_err(), "account {i} of another pool");
    }
}

#[test]
fn the_venue_is_the_pools_own() {
    let mut w = World::new();
    let cpmm = pool(&mut w);
    let v4 = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1 << 40, 1 << 41));
    for (p, other) in [(&cpmm, V4), (&v4, RAYDIUM_CPMM), (&cpmm, 2), (&v4, 2), (&cpmm, 255)] {
        let mut data = World::venue_data(WORKING, 0, p, None);
        data[2] = other;
        assert!(w.create_and(data, World::init_accounts(p, None, p.coin_mint)).is_err(), "venue {other}");
    }
    // one pool has no hop venue
    let mut data = World::venue_data(WORKING, 0, &cpmm, None);
    data[3] = RAYDIUM_CPMM;
    assert!(w.create_and(data, World::init_accounts(&cpmm, None, cpmm.coin_mint)).is_err(), "hop venue of one pool");
    // byte 4 is kept for a least active depth that no venue has yet; the bytes after it are zeros
    for i in 4..8 {
        let mut data = World::venue_data(WORKING, 0, &cpmm, None);
        data[i] = 1;
        assert!(w.create_and(data, World::init_accounts(&cpmm, None, cpmm.coin_mint)).is_err(), "byte {i}");
    }
    // the v4 base mint may not be one of Token-2022
    w.change(v4.coin_mint, |a| a.owner = TOKEN_2022);
    assert!(w.init(&v4, 0, WORKING).is_err(), "v4 with a Token-2022 base mint");
    // a refresh reads the pool as the record says, whatever the accounts are
    let price = w.init(&cpmm, 0, WORKING).unwrap();
    w.rest();
    let before = w.data(price);
    assert_eq!(before[233], RAYDIUM_CPMM);
    for byte in [V4, 2] {
        w.change(price, |a| a.data[233] = byte);
        assert!(w.refresh(price, &cpmm, None).is_err(), "venue {byte} in the record");
        w.change(price, |a| a.data[233] = RAYDIUM_CPMM);
    }
    assert_eq!(w.data(price), before);
    w.change(cpmm.pool, |a| a.data[329] = 4);
    assert!(w.refresh(price, &cpmm, None).is_err(), "swaps stopped");
    w.change(cpmm.pool, |a| a.data[329] = 0);
    let mut ix = World::refresh_ix(price, &cpmm, None);
    ix.accounts.push(AccountMeta::new_readonly(USDC, false));
    assert!(w.send(&[ix], &[]).is_err(), "an account too many");
    w.refresh(price, &cpmm, None).unwrap();
}

#[test]
fn either_side_of_a_cpmm_pool_may_be_usdc_or_wsol() {
    let mut w = World::new();
    let base = Address::new_unique();
    let p = w.cpmm((USDC, 6), (base, 5), Reserves::of(1_000_000_000, 400_000_000));
    let price = w.create_and(World::venue_data(WORKING, 0, &p, None), World::init_accounts(&p, None, base)).unwrap();
    assert_eq!((w.seen(price).mark, w.seen(price).reserve, w.data(price)[9]), (250_000, 1_000_000_000, 1));
    let first = w.cpmm((WSOL, 9), (base, 5), Reserves::of(1_000_000_000_000, 100_000_000_000));
    let sol = w.cpmm((USDC, 6), (WSOL, 9), Reserves::of(1_000_000_000_000, 10_000_000_000_000));
    let data = World::venue_data(WORKING, 0, &first, Some(&sol));
    let rest = World::init_accounts(&first, Some(&sol), base);
    let price = w.create_and(data, rest).unwrap();
    let s = w.seen(price);
    assert_eq!((s.mark, s.reserve, s.hop_reserve, w.data(price)[9]), (100_000, 100_000_000_000, 1_000_000_000_000, 3));
}

/// The base side of a CPMM pool, its mint in the form of Token-2022 with `data`, and the vault and the pool told so.
fn with_mint(w: &mut World, data: &[u8]) -> Pool {
    let p = w.cpmm((Address::new_unique(), 6), (USDC, 6), Reserves::of(1 << 40, 1 << 41));
    let mut data = data.to_vec();
    data[44] = 6;
    w.change(p.coin_mint, |a| {
        a.data = data.clone();
        a.owner = TOKEN_2022;
        a.lamports = 1_000_000_000;
    });
    w.change(p.coin_vault, |a| a.owner = TOKEN_2022);
    w.change(p.pool, |a| a.data[232..264].copy_from_slice(TOKEN_2022.as_ref()));
    p
}

fn mint_of(name: &str) -> Vec<u8> {
    let text = fixture("price_accounts.json")[name]["data"].as_str().unwrap().to_string();
    (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect()
}

#[test]
fn a_permanent_delegate_is_refused() {
    let mut w = World::new();
    // two real mints of Token-2022: one with metadata alone, and PYUSD, which names a permanent delegate
    let metadata = mint_of("t22.mintPc");
    let delegate = mint_of("pyusd.mint");
    let p = with_mint(&mut w, &metadata);
    w.init(&p, 0, WORKING).unwrap();
    println!("[price] CPMM create and Init, Token-2022 base mint: {} CU", w.units);
    let p = with_mint(&mut w, &delegate);
    assert!(w.init(&p, 0, WORKING).is_err(), "PYUSD");
    // the same mint with the entry renamed is taken: nothing else of it is refused
    let mut renamed = delegate.clone();
    let mut at = 166;
    while u16::from_le_bytes([renamed[at], renamed[at + 1]]) != 12 {
        at += 4 + u16::from_le_bytes([renamed[at + 2], renamed[at + 3]]) as usize;
    }
    renamed[at] = 200;
    let p = with_mint(&mut w, &renamed);
    w.init(&p, 0, WORKING).unwrap();
    // wherever the entry stands: as the 8th, and behind more entries than are walked
    for before in [0, 7, 8, 30] {
        let mut data = metadata[..166].to_vec();
        for _ in 0..before {
            data.extend_from_slice(&[3, 0, 0, 0]);
        }
        data.extend_from_slice(&[12, 0, 0, 0]);
        let p = with_mint(&mut w, &data);
        assert!(w.init(&p, 0, WORKING).is_err(), "behind {before}");
    }
    for (entries, taken) in [(0, true), (8, true), (9, false)] {
        let mut data = metadata[..166].to_vec();
        for _ in 0..entries {
            data.extend_from_slice(&[3, 0, 0, 0]);
        }
        let p = with_mint(&mut w, &data);
        assert_eq!(w.init(&p, 0, WORKING).is_ok(), taken, "{entries} entries");
    }
}

#[test]
fn a_longer_account_of_token_2022_is_named_by_its_type() {
    let mut w = World::new();
    let metadata = mint_of("t22.mintPc");
    // byte 165 of the mint says token account, or the mint ends between the two lengths
    let mut wrong = metadata.clone();
    wrong[165] = 2;
    let p = with_mint(&mut w, &wrong);
    assert!(w.init(&p, 0, WORKING).is_err(), "mint typed as an account");
    let p = with_mint(&mut w, &metadata[..100]);
    assert!(w.init(&p, 0, WORKING).is_err(), "mint of 100 bytes");
    // the vault: of Token-2022 longer with type 2, of SPL Token exactly 165
    let p = with_mint(&mut w, &metadata);
    let price = w.init(&p, 0, WORKING).unwrap();
    w.rest();
    let vault = w.svm.get_account(&p.coin_vault).unwrap();
    w.change(p.coin_vault, |a| {
        a.data.resize(170, 0);
        a.data[165] = 1;
        a.lamports = 1_000_000_000;
    });
    assert!(w.refresh(price, &p, None).is_err(), "vault typed as a mint");
    w.change(p.coin_vault, |a| a.data[165] = 2);
    w.refresh(price, &p, None).unwrap();
    w.svm.set_account(p.coin_vault, vault).unwrap();
    w.change(p.pc_vault, |a| {
        a.data.resize(170, 0);
        a.data[165] = 2;
        a.lamports = 1_000_000_000;
    });
    assert!(w.refresh(price, &p, None).is_err(), "a longer vault of SPL Token");
    // the base mint is of the program that the pool names for its side
    let mut w = World::new();
    let p = with_mint(&mut w, &metadata);
    w.change(p.coin_mint, |a| {
        a.owner = TOKEN;
        a.data.truncate(82);
    });
    assert!(w.init(&p, 0, WORKING).is_err(), "mint of the other token program");
}
