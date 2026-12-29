// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The sampling rules one by one, on a pool of the test's own whose price it sets before each look.

use solana_address::Address;

use super::world::*;

/// Everything but the reserve, which follows the pool's quote side at every look.
fn but_reserve(s: Seen) -> Seen {
    Seen { reserve: 0, ..s }
}

/// A base of 6 decimals with 1,000,000 tokens against USDC, so that `pc` is the price times a million.
struct Coin {
    w: World,
    pool: Pool,
    price: Address,
}

const P: u64 = 1_000_000;

impl Coin {
    fn new(params: Params) -> Self {
        let mut w = World::new();
        let pool = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, P * 1_000_000));
        let price = w.init(&pool, 0, params).unwrap();
        Coin { w, pool, price }
    }

    /// A look at `spot`, `slots` after the last one and `seconds` of the clock after it.
    fn look_at(&mut self, slots: u64, seconds: i64, spot: u64) -> Seen {
        self.w.clock(self.w.slot + slots, self.w.time + seconds);
        let at = self.pool.pc_vault;
        self.w.change(at, |a| set(&mut a.data, 64, spot * 1_000_000));
        self.w.refresh(self.price, &self.pool, None).unwrap();
        self.w.seen(self.price)
    }

    /// A sample: 16 slots and 7 seconds after the pending look.
    fn sample(&mut self, spot: u64) -> Seen {
        self.look_at(16, 7, spot)
    }
}

const SMALL: Params = Params { n_min: 2, n_init: 3, ..WORKING };

/// The word of the last look: its slot, and its distance from `M` in basis points.
fn look(c: &Coin) -> (u64, u64) {
    let word = word(&c.w.data(c.price), 224);
    (word >> 16, word & 0xFFFF)
}

#[test]
fn every_look_publishes_its_own_distance_from_m() {
    let mut c = Coin::new(SMALL);
    // no sample: the pending look is at M and the published gap is 0, the look shows the pool anyway
    let s = c.look_at(1, 0, 2 * P);
    assert_eq!((s.gap, s.mark, look(&c)), (0, P, (c.w.slot, 10_000)));
    // below M, rounded up
    c.look_at(1, 0, P - 1);
    assert_eq!(look(&c), (c.w.slot, 1));
    // a sample the cap cuts: the distance is from M after the look
    let s = c.sample(3 * P);
    assert_eq!(look(&c), (c.w.slot, (3 * P - s.mark) * 10_000 / s.mark + u64::from((3 * P - s.mark) * 10_000 % s.mark != 0)));
    // farther than the field holds
    c.look_at(1, 0, 100 * P);
    assert_eq!(look(&c), (c.w.slot, 0xFFFF));
    c.look_at(1, 0, c.w.seen(c.price).mark);
    assert_eq!(look(&c), (c.w.slot, 0));
}

#[test]
fn a_look_before_the_rest_moves_only_the_value_towards_m() {
    let mut c = Coin::new(SMALL);
    let first = c.w.seen(c.price);
    assert_eq!((first.mark, first.pending), (P, P));
    // the pending look is at M: nothing is closer, not even M's other side
    let s = c.look_at(1, 0, 2 * P);
    assert_eq!(but_reserve(s), but_reserve(first));
    // a sample at 3 * P is clamped, and 3 * P becomes pending with its own time
    let s = c.sample(3 * P);
    assert_eq!((s.mark, s.pending, s.pending_slot, s.run), (P, 3 * P, c.w.slot, 1));
    let kept = (s.pending_slot, s.pending_time);
    // nearer replaces the value, the time stays
    let s = c.look_at(3, 1, P + 7_000);
    assert_eq!((s.pending, s.pending_slot, s.pending_time, s.mark), (P + 7_000, kept.0, kept.1, P));
    // farther changes nothing, and of two at the same distance the lower one stays
    for spot in [P + 8_000, P + 7_000] {
        let s = c.look_at(1, 0, spot);
        assert_eq!((s.pending, s.pending_slot, s.pending_time), (P + 7_000, kept.0, kept.1), "{spot}");
    }
    let s = c.look_at(1, 0, P - 7_000);
    assert_eq!((s.pending, s.pending_slot), (P - 7_000, kept.0));
    let s = c.look_at(1, 0, P + 7_000);
    assert_eq!(s.pending, P - 7_000);
    // the interval ends where it would have ended; the two sides of M give M
    let s = c.look_at(9, 6, P + 9_000);
    assert_eq!(c.w.slot - kept.0, 16);
    assert_eq!((s.mark, s.pending, s.pending_slot, s.run), (P, P + 9_000, c.w.slot, 2));
}

#[test]
fn a_sample_takes_the_closer_look_and_m_between_two_sides() {
    let mut c = Coin::new(SMALL);
    c.sample(P + 3_000);
    // min of +3,000 and +2,000
    assert_eq!(c.sample(P + 2_000).mark, P + 2_000);
    // pending +2,000, look -9,000: opposite sides of M = P + 2,000 gives M
    let mut c = Coin::new(SMALL);
    c.sample(P + 3_000);
    let s = c.sample(P - 9_000);
    assert_eq!((s.mark, s.pending, s.run), (P, P - 9_000, 2));
}

#[test]
fn the_interval_needs_slots_and_seconds() {
    let mut c = Coin::new(SMALL);
    for (slots, seconds, samples) in [(15, 4, false), (16, 3, false), (16, 4, true), (200 - 50, 60, true)] {
        let before = c.w.seen(c.price);
        let s = c.look_at(slots, seconds, P);
        assert_eq!(s.pending_slot != before.pending_slot, samples, "{slots} slots, {seconds} s");
        if !samples {
            // the same interval goes on: undo the wait
            c.w.clock(before.pending_slot, before.pending_time as i64);
        }
    }
    // a clock that went back never completes a sample
    let before = c.w.seen(c.price);
    assert_eq!(c.look_at(40, -10, P + 100).pending_slot, before.pending_slot);
}

#[test]
fn warm_up_needs_samples_without_a_cut() {
    let mut c = Coin::new(SMALL);
    let mut at = P;
    // every sample here is cut: the run stays 0 and M follows by the step
    c.sample(2 * P);
    for _ in 0..5 {
        let s = c.sample(2 * P);
        at += at * 50 / 10_000;
        assert_eq!((s.mark, s.run, s.seeded, s.price), (at, 0, false, 0));
    }
    // the market stands where M is: three samples without a cut seed the account, and the third publishes
    for (run, seeded) in [(1, false), (2, false), (3, true)] {
        let s = c.sample(at);
        assert_eq!((s.mark, s.run, s.seeded), (at, run, seeded));
        let published = if seeded { (at, c.w.time as u64, c.w.slot) } else { (0, 0, 0) };
        assert_eq!((s.price, s.publish_time, s.posted_slot), published);
    }
}

#[test]
fn publication_confidence_and_silence() {
    let mut c = Coin::new(SMALL);
    let s: Vec<Seen> = (0..3).map(|_| c.sample(P)).collect();
    assert_eq!((s[0].price, s[1].price, s[2].price, s[2].run, s[2].seeded), (0, 0, P, 3, true));
    // the floor of 5 basis points
    assert_eq!(s[2].conf, 500);
    // seeded, a cut does not reset the run; the confidence says how far the look is, at most 5 percent
    c.sample(2 * P);
    let s = c.sample(2 * P);
    assert_eq!((s.price, s.run, s.conf), (P + 5_000, 5, s.price * 500 / 10_000));
    let s = c.sample(2 * P);
    assert!(s.price == s.mark && s.run == 6);
    // 150 slots are not silence, 151 are
    let published = s;
    let s = c.look_at(150, 60, published.mark);
    assert_eq!((s.run, s.publish_time), (7, c.w.time as u64));
    let published = s;
    let s = c.look_at(151, 60, published.mark + 100);
    assert_eq!((s.run, s.seeded, s.mark, s.pending), (0, true, published.mark, published.mark + 100));
    assert_eq!((s.price, s.publish_time, s.pending_slot), (published.price, published.publish_time, c.w.slot));
    // the first sample of the new run is below nMin, the second publishes
    let s = c.sample(published.mark);
    assert_eq!((s.run, s.publish_time), (1, published.publish_time));
    let s = c.sample(published.mark);
    assert_eq!((s.run, s.publish_time), (2, c.w.time as u64));
}

#[test]
fn silence_resets_the_warm_up_too() {
    let mut c = Coin::new(SMALL);
    c.sample(P);
    c.sample(P);
    let s = c.look_at(151, 60, P);
    assert_eq!((s.run, s.seeded), (0, false));
}

#[test]
fn two_looks_in_one_transaction_are_one() {
    let mut c = Coin::new(SMALL);
    c.w.wait(16);
    let ix = World::refresh_ix(c.price, &c.pool, None);
    c.w.send(&[ix.clone(), ix], &[]).unwrap();
    assert_eq!(c.w.seen(c.price).run, 1);
}

#[test]
fn reserves_and_burned_share_are_written_at_every_look() {
    let mut c = Coin::new(SMALL);
    let pool = c.pool;
    c.w.reserves(&pool, Reserves { coin: 2_000_000, pc: 2_000_000, owed_coin: 1_000_000, owed_pc: 1_000_000, lp: 1_000, supply: 10 });
    c.w.wait(1);
    c.w.refresh(c.price, &pool, None).unwrap();
    let s = c.w.seen(c.price);
    assert_eq!((s.reserve, s.hop_reserve, s.burned, s.burned_hop, s.pending_slot), (1_000_000, 0, 9_900, 0, 1_000));
}

#[test]
fn a_new_account_is_settled_after_eight_calm_samples() {
    let mut c = Coin::new(SMALL);
    for i in 1..=8u64 {
        let s = c.sample(P);
        assert_eq!((s.run as u64, s.calm, s.span, s.settled, s.gap), (i, i, 16 * i, (i == 8) as u64, 0), "{i}");
    }
}

fn quiet() -> Coin {
    let mut c = Coin::new(SMALL);
    for _ in 0..8 {
        c.sample(P);
    }
    c
}

#[test]
fn a_move_that_two_looks_show_unsettles_and_eight_calm_samples_settle_again() {
    let mut c = quiet();
    // the first look at the new price proves nothing: the sample takes the pending value
    let s = c.sample(P + 30_000);
    assert_eq!((s.mark, s.gap, s.settled), (P, 0, 1));
    // the second does: M takes one step, the gap is what remains, and the price is still published, confidence capped
    let s = c.sample(P + 30_000);
    assert_eq!((s.mark, s.gap, s.settled, s.calm), (P + 5_000, 25_000, 0, 0));
    assert_eq!((s.price, s.conf, s.publish_time), (P + 5_000, 25_000, c.w.time as u64));
    // one step each: the gap is 25,000, 19,975 and 14,925, then within 1 percent of M
    let mut calm = 0;
    for i in 0..20 {
        let s = c.sample(P + 30_000);
        calm = if s.gap <= s.mark / 100 { calm + 1 } else { 0 };
        assert_eq!((s.calm, s.settled, s.price), (calm, (calm >= 8) as u64, s.mark), "{i}");
        if calm == 8 {
            assert_eq!(i, 9);
            return;
        }
    }
    panic!("never settled");
}

#[test]
fn the_gap_limit_is_one_percent_of_m() {
    // M takes its step to 1,005,000, one percent of which is 10,050
    for (spot, gap, settled) in [(1_015_050, 10_050, 1), (1_015_051, 10_051, 0)] {
        let mut c = quiet();
        c.sample(spot);
        let s = c.sample(spot);
        assert_eq!((s.mark, s.gap, s.settled), (1_005_000, gap, settled));
    }
}

#[test]
fn a_long_time_without_a_sample_unsettles() {
    // beyond the account's gapSlots the run restarts and the gap is the look's own
    let mut c = quiet();
    let s = c.look_at(151, 60, P - 100_000);
    assert_eq!((s.mark, s.gap, s.settled, s.calm, s.run, s.span), (P, 100_000, 0, 0, 0, 0));
    // and with a longer gapSlots the flag still goes after the compiled 150 slots
    let mut c = Coin::new(Params { gap_slots: 400, ..SMALL });
    for _ in 0..8 {
        c.sample(P);
    }
    let s = c.look_at(150, 60, P);
    assert_eq!((s.settled, s.run), (1, 9));
    let s = c.look_at(151, 60, P);
    assert_eq!((s.settled, s.run), (0, 10));
}

#[test]
fn an_outlying_look_is_replaced_by_the_next_one() {
    let mut c = quiet();
    for _ in 0..20 {
        // one outlying look right at the sample, then one ordinary look within the interval
        let s = c.sample(P + 300_000);
        assert_eq!((s.settled, s.mark), (1, P));
        let s = c.look_at(8, 3, P);
        assert_eq!((s.settled, s.pending), (1, P));
        c.w.clock(s.pending_slot, s.pending_time as i64);
    }
}

#[test]
fn looks_of_one_observer_are_taken_as_given() {
    let mut c = quiet();
    c.sample(P + 30_000);
    assert_eq!(c.sample(P + 30_000).settled, 0);
}

/// Two calls in one slot in both orders.
fn both_orders(c: &mut Coin, slots: u64, first: u64, second: u64) -> (Seen, Seen) {
    let start = c.w.data(c.price);
    let (slot, time) = (c.w.slot, c.w.time);
    let mut run = |a: u64, b: u64| {
        c.w.svm.set_account(c.price, {
            let mut account = c.w.svm.get_account(&c.price).unwrap();
            account.data = start.clone();
            account
        }).unwrap();
        c.w.clock(slot, time);
        c.look_at(slots, slots as i64, a);
        c.look_at(0, 0, b)
    };
    (run(first, second), run(second, first))
}

#[test]
fn calls_of_one_slot_in_the_other_order() {
    // the pending value is 1 percent above M, the looks are at the pending value and at M
    let mut c = Coin::new(SMALL);
    c.sample(P + 10_000);
    let (a, b) = both_orders(&mut c, 16, P + 10_000, P);
    assert_eq!((a.mark, b.mark), (P + 5_000, P));
    // random pending values and looks: within the interval the order changes nothing; at its end M differs by at most
    // the smaller of the pending value's distance and one step
    let mut seed = 0x2545_F491_4F6C_DD1Du64;
    let mut any = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        P - 20_000 + seed % 40_001
    };
    let mut differed = 0;
    for i in 0..300u64 {
        let mut c = Coin::new(SMALL);
        c.sample(any());
        let before = c.w.seen(c.price);
        let slots = [1, 16, 151][(i % 3) as usize];
        let (one, other) = (any(), if i % 5 == 0 { 2 * before.mark - before.pending } else { any() });
        let (a, b) = both_orders(&mut c, slots, one, other);
        if slots == 16 {
            let bound = before.pending.abs_diff(before.mark).min(before.mark * 50 / 10_000);
            assert!(a.mark.abs_diff(b.mark) <= bound, "{i}: {before:?} {one} {other} {a:?} {b:?}");
            differed += (a.mark != b.mark) as u32;
        } else {
            assert_eq!((a.mark, a.pending, a.run, a.settled), (b.mark, b.pending, b.run, b.settled), "{i}");
        }
    }
    assert!(differed > 10, "{differed}");
}
