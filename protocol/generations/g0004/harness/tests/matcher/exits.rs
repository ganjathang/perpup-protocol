// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Leaving: fills that reduce the pool, closes of a taker above the capacity, and claims that are not true.

use solana_instruction::{AccountMeta, Instruction};

use crate::world::{buy, sell, Owner, Settings, World, CORE, FORWARD, MARK, ONE, STALENESS, WORKING};

/// 20 basis points of a mark of 1.
const SPREAD: u64 = 2_000;

/// Young price, old price and wind-down, with the pool above its capacity: what reduces the pool is filled.
#[test]
fn reducing_fills_are_always_quoted() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(5_000 * ONE);
    let bob = w.owner(5_000 * ONE);
    w.fill(&ann, buy(100 * ONE)).unwrap();
    // the pool takes money out and now holds more than its capacity
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    w.refresh(pool.portfolio);
    w.withdraw(&pool, 1_000 * ONE);
    assert!(w.money(pool.portfolio) / 15 < 100 * ONE);

    let error = w.fill(&bob, buy(ONE)).unwrap_err();
    assert!(error.contains("Custom(114)"), "{error}");
    let young = w.fill(&ann, sell(10 * ONE)).unwrap();
    assert_eq!((young.qty, young.price), (10 * ONE, MARK - SPREAD));

    w.wait(STALENESS + 1);
    let old = w.fill(&ann, sell(10 * ONE)).unwrap();
    assert_eq!((old.qty, old.price), (10 * ONE, MARK), "at an old price both pay the mark");
    let error = w.fill(&bob, buy(ONE)).unwrap_err();
    assert!(error.contains("Custom(106)"), "{error}");

    let wind_down = w.core(vec![14], vec![AccountMeta::new(w.markets[0], false)]);
    w.send(&[wind_down], &[]).unwrap();
    let last = w.fill(&ann, sell(1_000 * ONE)).unwrap();
    assert_eq!((last.qty, last.price), (80 * ONE, MARK), "cut at flat");
    assert_eq!(w.position(pool.portfolio), 0);
}

/// Two accounts of one person open against each other with `[11]`, and one of them hands its side to the pool with a
/// close that Core enforces. The pool takes up to `maxOi`, at the price of the line with the steeper slope above the
/// capacity: 222.25 basis points on average for two capacities, against 21.5 for an opening up to the capacity.
#[test]
fn the_two_account_attack_has_its_price() {
    let mut open = World::new(1_500 * ONE, WORKING);
    let ann = open.owner(5_000 * ONE);
    let direct = open.fill(&ann, sell(1_000 * ONE)).unwrap();
    assert_eq!((direct.qty, direct.price), (100 * ONE, MARK - 2_150));

    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, 200 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let handed = w.fill(&a, sell(200 * ONE).closing()).unwrap();
    assert_eq!((handed.qty, handed.price), (200 * ONE, MARK - 22_225));
    assert_eq!(w.position(w.pool.portfolio), 200 * ONE as i64);
    let c = w.owner(5_000 * ONE);
    let pair = w.trade_ix(&c, &a, ONE);
    w.send(&[pair], &[&c.key, &a.key]).unwrap();
    let error = w.fill(&c, sell(ONE).closing()).unwrap_err();
    assert!(error.contains("Custom(114)"), "nothing past maxOi: {error}");
    println!("pair: 200 contracts into a flat pool at {} below the mark, cost {} of 200 notional",
        MARK - handed.price, 200 * (MARK - handed.price));
}

/// What closing into a pool at its capacity costs somebody who does hold the other side.
#[test]
fn an_honest_close_at_the_capacity() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    w.fill(&a, sell(100 * ONE)).unwrap();
    let pair = w.trade_ix(&b, &a, 10 * ONE);
    w.send(&[pair], &[&b.key, &a.key]).unwrap();
    // `b` is long 10 and leaves through the pool, which is long 100
    let left = w.fill(&b, sell(10 * ONE).closing()).unwrap();
    println!("honest close of a tenth at the capacity: {} below the mark", MARK - left.price);
    // 63 bps at a capacity of exactly 100; the spread of the first fill has raised it by a little
    assert!(left.qty == 10 * ONE && (5_000..=6_300).contains(&(MARK - left.price)), "{left:?}");
}

/// With capacity 0 (here: no depth risk left) nothing opens and nothing is added by a verified close either.
#[test]
fn capacity_zero_adds_nothing() {
    let mut w = World::new(1_500 * ONE, Settings { depth: 0, ..WORKING });
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, 40 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    for ask in [sell(40 * ONE), sell(40 * ONE).closing()] {
        let error = w.fill(&a, ask).unwrap_err();
        assert!(error.contains("Custom(114)"), "{error}");
    }
}

/// At twenty times the price of `Init` a handover of two capacities of that time takes only twice the capacity
/// of today: two fifteenths of the pool's money as notional.
#[test]
fn a_handover_after_a_rise_takes_twice_the_capacity() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(50_000 * ONE), w.owner(50_000 * ONE));
    w.wait(1);
    w.price(w.markets[0], 20 * MARK);
    let pair = w.trade_ix(&a, &b, 200 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let handed = w.fill(&a, sell(200 * ONE).closing()).unwrap();
    assert_eq!(handed.qty, 10 * ONE);
    assert_eq!(w.position(w.pool.portfolio), 10 * ONE as i64);
}

/// Saying "only reduce" without a position to reduce: the matcher answers for a close, and Core refuses the fill.
#[test]
fn a_false_claim_is_refused_by_core() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(5_000 * ONE);
    let error = w.fill(&ann, buy(150 * ONE).closing()).unwrap_err();
    // the matcher answered for the 150 it was asked; the refusal is Core's
    assert_eq!(w.matcher_units().len(), 1);
    assert!(w.logs.iter().any(|l| l == &format!("Program {} success", crate::world::MATCHER)), "{:?}", w.logs);
    assert!(error.contains("InvalidArgument"), "{error}");
    assert_eq!(w.position(w.pool.portfolio), 0);
}

/// Through another program nothing of the claim can be read, so the capacity applies, whatever that program's own
/// data says.
#[test]
fn a_call_through_another_program_stays_inside_the_capacity() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, 200 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let inner = w.fill_ix(&a, sell(200 * ONE).closing());
    let holder = solana_address::Address::new_unique();
    crate::world::put(&mut w.svm, holder, CORE, inner.data.clone());
    let mut accounts = vec![AccountMeta::new_readonly(CORE, false), AccountMeta::new_readonly(holder, false)];
    accounts.extend(inner.accounts.clone());
    // the forwarder's own data is the very same trade
    let through = Instruction { program_id: FORWARD, accounts, data: inner.data };
    w.send(&[through], &[&a.key]).unwrap();
    assert_eq!(w.answer().qty, 100 * ONE);
    assert_eq!(w.position(w.pool.portfolio), 100 * ONE as i64);
}
