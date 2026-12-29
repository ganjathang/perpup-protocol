// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Leaving: fills that reduce the pool, closes that add to it, and claims that are not true.

use solana_instruction::{AccountMeta, Instruction};

use crate::world::{buy, sell, LOWEST_FEE, Owner, Settings, World, CORE, FORWARD, MARK, ONE, STALENESS, WORKING};

/// 30 basis points of a mark of 1.
const SPREAD: u64 = 3_000;

/// Young price, old price and wind-down, with the pool above its limit: what reduces the pool is filled.
#[test]
fn reducing_fills_are_always_quoted() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(5_000 * ONE);
    let bob = w.owner(5_000 * ONE);
    w.fill(&ann, buy(100 * ONE)).unwrap();
    // the pool takes money out and now holds more than twice its capacity
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    w.refresh(pool.portfolio);
    w.withdraw(&pool, 1_000 * ONE);
    assert!(2 * w.money(pool.portfolio) / 15 < 100 * ONE);

    // the market has room, so the matcher quotes, on the steep part of the line
    let more = w.fill(&bob, buy(ONE)).unwrap();
    assert!(more.qty == ONE && more.price > MARK + SPREAD, "{more:?}");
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
    assert_eq!((last.qty, last.price), (81 * ONE, MARK), "cut at flat");
    assert_eq!(w.position(pool.portfolio), 0);
}

/// Two accounts of one person open against each other with `[11]`, and one of them hands its side to the pool with a
/// close that Core enforces. The pool takes what an opening gets, at the price of an opening, and then nothing: two
/// capacities at 232.25 basis points on average, against 31.5 for the first of them.
#[test]
fn a_handover_gets_the_room_and_the_price_of_an_opening() {
    let mut open = World::new(1_500 * ONE, WORKING);
    let ann = open.owner(5_000 * ONE);
    let direct = open.fill(&ann, sell(1_000 * ONE)).unwrap();
    assert_eq!((direct.qty, direct.price), (200 * ONE, MARK - 23_225));

    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, 200 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    assert_eq!(w.fill(&a, sell(200 * ONE).closing()).unwrap(), direct);
    assert_eq!(w.position(w.pool.portfolio), 200 * ONE as i64);
    let c = w.owner(5_000 * ONE);
    let pair = w.trade_ix(&c, &a, ONE);
    w.send(&[pair], &[&c.key, &a.key]).unwrap();
    for ask in [sell(ONE).closing(), sell(ONE)] {
        let error = w.fill(&c, ask).unwrap_err();
        assert!(error.contains("Custom(114)"), "nothing past maxOi: {error}");
    }
}

/// Somebody who holds the other side leaves through a pool at its capacity on the steep part of the line, and through a
/// full pool not at all. Room comes back when others take the position off the pool.
#[test]
fn an_honest_close_at_the_capacity() {
    let mut w = World::new(1_500 * ONE, LOWEST_FEE);
    let (a, b, c) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    w.fill(&a, sell(100 * ONE)).unwrap();
    let pair = w.trade_ix(&b, &a, 10 * ONE);
    w.send(&[pair], &[&b.key, &a.key]).unwrap();
    let start = w.svm.clone();
    // `b` is long 10 and the pool is long 100: just under 30 + 3 + 800 / 20 basis points, as the booked spread has raised
    // the capacity a little
    let left = w.fill(&b, sell(10 * ONE).closing()).unwrap();
    assert_eq!((left.qty, left.price), (10 * ONE, MARK - 7_288));

    w.svm = start;
    w.fill(&a, sell(100 * ONE)).unwrap();
    for ask in [sell(10 * ONE).closing(), sell(10 * ONE)] {
        let error = w.fill(&b, ask).unwrap_err();
        assert!(error.contains("Custom(114)"), "{error}");
    }
    w.fill(&c, buy(20 * ONE)).unwrap();
    let left = w.fill(&b, sell(10 * ONE).closing()).unwrap();
    // the line between 180 and 190 with the capacity a little above 100: just under 30 + 3 + 800 * 0.85
    assert_eq!((left.qty, left.price), (10 * ONE, MARK - 70_858));
}

/// With capacity 0 (here: no depth risk) the steep line starts at the first contract, for an opening and a close alike.
#[test]
fn with_capacity_zero_the_steep_line_starts_at_once() {
    let mut w = World::new(1_500 * ONE, Settings { depth: 0, ..WORKING });
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, 40 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let start = w.svm.clone();
    for ask in [sell(40 * ONE), sell(40 * ONE).closing()] {
        w.svm = start.clone();
        // 30 + 3 + 800 * 0.2 basis points
        let got = w.fill(&a, ask).unwrap();
        assert_eq!((got.qty, got.price), (40 * ONE, MARK - 19_300));
    }
}

/// At twenty times the price of `Init` the room is still the market's ceiling: the pool takes the whole handover where it
/// can post the margin.
#[test]
fn a_handover_after_a_rise_takes_the_markets_ceiling() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(50_000 * ONE), w.owner(50_000 * ONE));
    w.wait(1);
    w.price(w.markets[0], 20 * MARK);
    let pair = w.trade_ix(&a, &b, 200 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let handed = w.fill(&a, sell(200 * ONE).closing()).unwrap();
    assert_eq!(handed.qty, 200 * ONE);
    assert_eq!(w.position(w.pool.portfolio), 200 * ONE as i64);
}

/// Saying "only reduce" without a position to reduce: the matcher answers as for any fill, and Core refuses it.
#[test]
fn a_false_claim_is_refused_by_core() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(5_000 * ONE);
    let error = w.fill(&ann, buy(150 * ONE).closing()).unwrap_err();
    // the matcher answered; the refusal is Core's
    assert_eq!(w.matcher_units().len(), 1);
    assert!(w.logs.iter().any(|l| l == &format!("Program {} success", crate::world::MATCHER)), "{:?}", w.logs);
    assert!(error.contains("InvalidArgument"), "{error}");
    assert_eq!(w.position(w.pool.portfolio), 0);
}

/// Through another program the fill is the same as from Core's own instruction.
#[test]
fn a_call_through_another_program_is_quoted_the_same() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, 200 * ONE);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let start = w.svm.clone();
    let direct = w.fill(&a, sell(200 * ONE).closing()).unwrap();
    w.svm = start;
    let inner = w.fill_ix(&a, sell(200 * ONE).closing());
    let holder = solana_address::Address::new_unique();
    crate::world::put(&mut w.svm, holder, CORE, inner.data.clone());
    let mut accounts = vec![AccountMeta::new_readonly(CORE, false), AccountMeta::new_readonly(holder, false)];
    accounts.extend(inner.accounts.clone());
    // the forwarder's own data is the very same trade
    let through = Instruction { program_id: FORWARD, accounts, data: inner.data };
    let settle = w.refresh_ix(a.portfolio);
    w.send(&[settle, through], &[&a.key]).unwrap();
    assert_eq!(w.answer(), direct);
    assert_eq!(direct.qty, 200 * ONE);
    assert_eq!(w.position(w.pool.portfolio), 200 * ONE as i64);
}
