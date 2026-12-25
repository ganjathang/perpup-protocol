// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Cutting a fill into pieces, and trading ahead of a price that is known.

use crate::world::{buy, sell, Owner, Quote, Settings, World, MARK, MAX_MOVE_BPS, ONE, WORKING};

/// What a quote asks beyond the mark, in price times contracts.
fn cost(quote: Quote) -> u128 {
    u128::from(quote.price.abs_diff(MARK)) * u128::from(quote.qty)
}

/// A pool of `money` that starts with the capacity this money gives at the mark, and `maxOi` twice that.
fn graduated(money: u64) -> Settings {
    let base = money / 15;
    Settings { base_capacity: base, max_oi: 2 * base, ..WORKING }
}

/// What the fills of `parts` pay together, in price times contracts, after another trader has brought the pool to hold
/// `held`. With `closing`, the taker may only reduce what it holds.
fn paid_in(money: u64, held: u64, parts: &[u64], closing: bool) -> u128 {
    let mut w = World::new(money, graduated(money));
    let (ann, bob, carl) = (w.owner(10 * money), w.owner(10 * money), w.owner(10 * money));
    if held > 0 {
        w.fill(&carl, sell(held)).unwrap();
    }
    if closing {
        let pair = w.trade_ix(&ann, &bob, parts.iter().sum());
        w.send(&[pair], &[&ann.key, &bob.key]).unwrap();
    }
    let mut sum = 0;
    for &units in parts {
        let ask = if closing { sell(units).closing() } else { buy(units) };
        let quote = w.fill(&ann, ask).unwrap();
        assert_eq!(quote.qty, units);
        sum += cost(quote);
    }
    sum
}

fn paid(pieces: u64, units: u64, closing: bool) -> u128 {
    paid_in(1_500 * ONE, 0, &vec![units / pieces; pieces as usize], closing)
}

/// What a splitter may save against one fill, when all pieces are of one kind, no price is cut off, no side was cut and
/// only the splitter's spread changes the pool's money.
///
/// The spread of earlier pieces is money of the pool, so it raises the capacity by at most `paid / (15 * mark)`. Per
/// contract of capacity, the prices of all positions up to `maxOi = 2 * C0` fall together by at most `2 s + k / 2`.
/// What is saved is therefore at most `(4 s + k) / 300000` of what the splitter paid. Rounding adds: a price tick per
/// contract of the one fill, one atom of capacity, which is `15 * mark` millionths of money, and one millionth of money
/// that Core's booking of a piece can add to the pool.
fn within_the_share(label: &str, one: u128, split: u128, pieces: u128, units: u128) {
    let (share, of) = (u128::from(4 * WORKING.slope + WORKING.skew), 300_000);
    let rounded_money = (pieces + 15) * u128::from(MARK);
    let saved = one.saturating_sub(split);
    assert!(saved * of <= share * (split + rounded_money) + of * units, "{label}: saves {saved} of {split}");
}

/// Cutting a fill saves at most about 1.1 percent of what was paid, with the working values.
#[test]
fn splitting_returns_a_small_share_of_what_was_paid() {
    for (label, units, closing) in [("open 100", 100 * ONE, false), ("close 200 across the capacity", 200 * ONE, true)] {
        let one = paid(1, units, closing);
        for pieces in [2, 100] {
            let split = paid(pieces, units, closing);
            within_the_share(label, one, split, pieces.into(), units.into());
        }
    }
    let (one, split) = (beyond_a_small_capacity(1), beyond_a_small_capacity(100));
    within_the_share("close beyond a small capacity", one, split, 100, u128::from(150 * ONE));
    let (one, split) = (round_trips(1), round_trips(100));
    let million = u128::from(ONE);
    within_the_share("100 round trips", one * million, split * million, 10_000, u128::from(100 * 400 * ONE));
}

/// The same for sizes, starting positions and cuts drawn at random, for pools from 500 to 50,000 of money.
#[test]
fn random_splits_return_a_small_share_of_what_was_paid() {
    let mut state = 0x5eed_u64;
    let mut below = move |n: u64| {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % n
    };
    let mut most = 0;
    for case in 0..60 {
        let money = [500, 1_500, 50_000][case % 3] * ONE;
        let base = money / 15;
        let closing = case % 2 == 0;
        let held = if closing { below(base / 2) } else { 0 };
        let room = if closing { 2 * base - held } else { base };
        let mut left = room / 4 + below(room - room / 4);
        let units = left;
        let pieces = 2 + below(30);
        let mut parts = vec![];
        for more in (1..pieces).rev() {
            let part = 1 + below(2 * left / (more + 1));
            parts.push(part);
            left -= part;
        }
        parts.push(left);
        let one = paid_in(money, held, &[units], closing);
        let split = paid_in(money, held, &parts, closing);
        within_the_share(&format!("case {case}"), one, split, pieces.into(), units.into());
        most = most.max(one.saturating_sub(split) * 1_000_000 / split);
    }
    println!("the largest saving is {most} millionths of what was paid");
}

/// What splitting is worth above the capacity, to the atom of price times contracts.
#[test]
fn a_close_above_the_capacity_in_pieces() {
    let close = |pieces| paid(pieces, 200 * ONE, true);
    assert_eq!([close(1), close(2), close(100)], [4_445_000_000_000, 4_444_100_000_000, 4_431_532_000_000]);
}

/// The pool holds 50 contracts long with money for a capacity of 5, and a taker who only reduces sells it 150 more.
fn beyond_a_small_capacity(pieces: u64) -> u128 {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (ann, bob, carl) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    w.fill(&carl, sell(50 * ONE)).unwrap();
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    w.refresh(pool.portfolio);
    let spare = w.money(pool.portfolio) - 75 * ONE;
    w.withdraw(&pool, spare);
    let pair = w.trade_ix(&ann, &bob, 150 * ONE);
    w.send(&[pair], &[&ann.key, &bob.key]).unwrap();
    (0..pieces).map(|_| cost(w.fill(&ann, sell(150 * ONE / pieces).closing()).unwrap())).sum()
}

#[test]
fn a_close_far_beyond_the_capacity_in_pieces() {
    let (one, split) = (beyond_a_small_capacity(1), beyond_a_small_capacity(100));
    assert_eq!([one, split], [14_745_000_000_000, 14_699_391_000_000]);
}

/// A taker closes 200 contracts into the pool in `pieces` and takes them back in one fill, 100 times at one mark.
/// Returns what the taker paid beyond the mark, in money.
fn round_trips(pieces: u64) -> u128 {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (ann, bob) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&ann, &bob, 200 * ONE);
    w.send(&[pair], &[&ann.key, &bob.key]).unwrap();
    let mut sum = 0;
    for _ in 0..100 {
        for _ in 0..pieces {
            sum += cost(w.fill(&ann, sell(200 * ONE / pieces).closing()).unwrap());
        }
        sum += cost(w.fill(&ann, buy(200 * ONE)).unwrap());
    }
    sum / u128::from(ONE)
}

#[test]
fn round_trips_in_pieces_at_one_mark() {
    let (one, split) = (round_trips(1), round_trips(100));
    assert_eq!([one, split], [362_263_000, 361_723_344]);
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

/// Core's highest price.
const MAX_PRICE: u64 = 1_000_000_000_000;

/// A pool with a capacity of `base` position atoms at `mark` takes on atom by atom: openings by a taker who buys or
/// sells, up to the capacity, or closes of a taker who only reduces, up to `2 * base`. Its booked money must not fall
/// through any of them. An opening without room for its spread below the highest price is refused.
fn atom_by_atom(mark: u64, base: u64, buys: bool, closing: bool) {
    let settings = Settings { base_capacity: base, max_oi: 2 * base, ..WORKING };
    let money = (15 * u128::from(base) * u128::from(mark)).div_ceil(u128::from(ONE)) as u64;
    let mut w = World::at(mark, money, settings);
    let (ann, bob) = (w.owner(100 * money), w.owner(100 * money));
    let pool = w.pool.portfolio;
    if closing {
        let (buyer, seller) = if buys { (&bob, &ann) } else { (&ann, &bob) };
        let pair = w.trade_ix(buyer, seller, 2 * base);
        w.send(&[pair], &[&ann.key, &bob.key]).unwrap();
    }
    let paid_in = w.worth(ann.portfolio);
    let way = format!("mark {mark}, capacity {base}, buys {buys}, closing {closing}");
    for piece in 0..if closing { 2 * base } else { base } {
        let before = w.money(pool);
        let ask = if buys { buy(1) } else { sell(1) };
        let got = w.fill(&ann, if closing { ask.closing() } else { ask });
        if buys && !closing && mark == MAX_PRICE {
            assert!(got.expect_err(&way).contains("Custom(130)"), "{way}");
            assert_eq!(w.money(pool), before, "{way}");
            return;
        }
        got.expect(&way);
        let after = w.money(pool);
        assert!(after >= before, "{way}, piece {piece}: {before} to {after}");
    }
    assert!(w.worth(ann.portfolio) < paid_in, "{way}: the splitter paid nothing");
}

#[test]
fn dust_pieces_never_take_money_from_the_pool() {
    // the highest price, and one with 30 bps of room below it
    for mark in [MAX_PRICE, MAX_PRICE / 1_003 * 1_000] {
        for base in [1, 2, 5, 20] {
            for (buys, closing) in [(true, false), (false, false), (false, true), (true, true)] {
                // a close that the price limit cuts costs the pool its fee
                if !(buys && closing && mark == MAX_PRICE) {
                    atom_by_atom(mark, base, buys, closing);
                }
            }
        }
    }
}
