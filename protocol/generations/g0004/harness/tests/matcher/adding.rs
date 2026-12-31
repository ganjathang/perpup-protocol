// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The price of a fill that adds: the worst for the taker of the mark, the follower and the look of the slot.

use crate::world::{buy, sell, Ask, Owner, World, MARK, ONE, WORKING};

/// 50 basis points of a mark of 1.
const FAR: u64 = 5_000;

/// Both directions, an opening and a close that adds, for two accounts and several fills of one slot.
#[test]
fn an_addition_is_priced_at_the_worst_of_three_recorded_prices() {
    for buys in [true, false] {
        let mut w = World::new(1_500 * ONE, WORKING);
        let (ann, bob) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
        // `cat` holds the side that a fill of this direction closes, against `dan`
        let (cat, dan) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
        let pair = if buys { w.trade_ix(&dan, &cat, 10 * ONE) } else { w.trade_ix(&cat, &dan, 10 * ONE) };
        w.send(&[pair], &[&cat.key, &dan.key]).unwrap();
        let ask = |units| -> Ask { if buys { buy(units) } else { sell(units) } };
        let further = |price: u64| if buys { price + FAR } else { price - FAR };
        let worse = further(MARK);
        let better = if buys { MARK - FAR } else { MARK + FAR };
        let fills: [(&Owner, Ask); 3] = [(&ann, ask(10 * ONE)), (&bob, ask(10 * ONE)), (&cat, ask(10 * ONE).closing())];
        let plain: Vec<u64> = fills.iter().map(|(who, ask)| w.quoted(who, ask.clone()).unwrap()).collect();
        for (follower, look, moved) in [(worse, MARK, true), (MARK, worse, true), (worse, worse, true),
            (worse, better, true), (better, worse, true), (better, better, false), (0, 0, false)] {
            w.follow(follower);
            w.look(look, 0);
            for ((who, ask), plain) in fills.iter().zip(&plain) {
                let expected = if moved { further(*plain) } else { *plain };
                assert_eq!(w.quoted(who, ask.clone()), Ok(expected), "buys {buys}: follower {follower}, look {look}");
            }
        }
        // a look of an earlier slot is not one of the three; the follower of the check is
        w.follow(MARK);
        w.look(worse, 1);
        assert_eq!(w.quoted(&ann, ask(10 * ONE)), Ok(plain[0]), "buys {buys}");
        // several fills of one slot, each on the same three prices and kept
        w.follow(worse);
        w.look(MARK, 0);
        let first = w.fill(&ann, ask(10 * ONE)).unwrap().price;
        let second = w.fill(&bob, ask(10 * ONE)).unwrap().price;
        assert_eq!(first, further(plain[0]), "buys {buys}");
        assert!(if buys { second >= first } else { second <= first }, "the second starts where the first ended");
    }
}

/// Wider than Core's band is refused, for either recorded price. A fill that reduces reads neither the follower nor, for
/// this, a new look.
#[test]
fn beyond_the_band_an_addition_is_refused_and_a_reduction_is_not() {
    let (mut w, ann) = World::with_a_position();
    let bob = w.owner(5_000 * ONE);
    let before = w.closing_price(&ann).unwrap();
    for (follower, look) in [(MARK * 12 / 10, MARK), (MARK, MARK * 12 / 10)] {
        w.follow(follower);
        w.look(look, 0);
        let error = w.quoted(&bob, buy(ONE)).unwrap_err();
        assert!(error.contains("Custom(130)"), "{error}");
    }
    w.look(0, 0);
    w.follow(MARK / 2);
    assert_eq!(w.closing_price(&ann), Ok(before));
    // a follower above the highest price counts for nothing
    w.follow(u64::MAX);
    assert!(w.quoted(&bob, buy(ONE)).is_ok());
}
