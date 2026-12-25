// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Cutting a fill into pieces, and trading ahead of a price that is known.

use crate::world::{buy, sell, Ask, Owner, World, MARK, MAX_MOVE_BPS, ONE, WORKING};

/// What `pieces` equal fills of `units` pay together, in price times contracts.
fn paid(pieces: u64, units: u64, ask: fn(u64) -> Ask, closing: bool) -> u128 {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (ann, bob) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    if closing {
        let pair = w.trade_ix(&ann, &bob, units);
        w.send(&[pair], &[&ann.key, &bob.key]).unwrap();
    }
    let mut sum = 0;
    for _ in 0..pieces {
        let one = if closing { ask(units / pieces).closing() } else { ask(units / pieces) };
        let quote = w.fill(&ann, one).unwrap();
        assert_eq!(quote.qty, units / pieces);
        let distance = quote.price.abs_diff(MARK);
        sum += u128::from(distance) * u128::from(quote.qty);
    }
    sum
}

/// The rule saves a splitter less than a tick per contract at one mark and capacity. In trades, the spread of the
/// first piece is booked before the second is quoted, so the capacity grows a little: that is worth up to about 0.7
/// basis points here (100 ticks are one), and only above the capacity, where the line is steep.
#[test]
fn splitting_saves_nearly_nothing() {
    let cases: [(&str, u64, fn(u64) -> Ask, bool, u128); 2] = [
        ("open 100", 100 * ONE, buy, false, 1),
        ("close 200 across the capacity", 200 * ONE, sell, true, 100),
    ];
    for (label, units, ask, closing, ticks) in cases {
        let one = paid(1, units, ask, closing);
        for pieces in [2, 100] {
            let split = paid(pieces, units, ask, closing);
            println!("{label}: {one} in one fill, {split} in {pieces}");
            assert!(split + ticks * u128::from(units) > one, "{label}: {pieces} pieces save {}", one - split);
        }
    }
}

/// A trader who knows that the mark goes up by `steps` largest steps buys the capacity, lets it step and sells back.
/// The pool loses at most its position times the move, and the trader keeps at most the move less two half-spreads and
/// the fees of the market. Returns the move and the trader's gain, in basis points of the position.
fn ahead_of(steps: u64, pieces: u64) -> (i64, i64) {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(1_000 * ONE);
    let start = w.worth(ann.portfolio);
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    // the crank is late: the whole position is loaded before the first step, in several fills
    for _ in 0..pieces {
        w.fill(&ann, buy(100 * ONE / pieces)).unwrap();
    }
    let held = w.position(pool.portfolio).unsigned_abs();
    let before = w.worth(pool.portfolio);
    let target = (0..steps).fold(MARK, |m, _| m + m * MAX_MOVE_BPS / 10_000);
    w.move_to(target);
    w.refresh(ann.portfolio);
    w.refresh(pool.portfolio);
    let lost = before.saturating_sub(w.money(pool.portfolio));
    assert!(u128::from(lost) <= u128::from(held) * u128::from(target - MARK) / u128::from(ONE) + 1, "lost {lost}");
    w.fill(&ann, sell(held)).unwrap();
    for _ in 0..2 {
        for p in [ann.portfolio, pool.portfolio] {
            if !w.held(p).is_empty() {
                w.refresh(p);
            }
        }
    }
    let gain = w.worth(ann.portfolio) as i64 - start as i64;
    let notional = (held / ONE * MARK) as i64;
    ((target - MARK) as i64 * 10_000 / MARK as i64, gain * 10_000 / notional)
}

#[test]
fn a_known_price_gains_at_most_the_move_less_the_spread() {
    for (label, steps, pieces) in [("one step", 1, 1), ("four steps", 4, 1), ("late crank, ten fills", 1, 10)] {
        let (move_bps, gain_bps) = ahead_of(steps, pieces);
        println!("{label}: the mark moves {move_bps} bps, the trader gains {gain_bps} bps of the position");
        assert!(gain_bps <= move_bps - 2 * WORKING.half_spread as i64, "{label}");
    }
}
