// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The sampling rules one by one, on a pool of the test's own whose price it sets before each look.

use solana_address::Address;

use super::world::*;

/// Everything but the depth, which follows the pool's quote side at every look.
fn but_depth(s: Seen) -> Seen {
    Seen { depth: 0, ..s }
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

#[test]
fn a_look_before_the_rest_moves_only_the_value_towards_m() {
    let mut c = Coin::new(SMALL);
    let first = c.w.seen(c.price);
    assert_eq!((first.mark, first.pending), (P, P));
    // the pending look is at M: nothing is closer, not even M's other side
    let s = c.look_at(1, 0, 2 * P);
    assert_eq!(but_depth(s), but_depth(first));
    // a sample at 3 * P is clamped, and 3 * P becomes pending with its own time
    let s = c.sample(3 * P);
    assert_eq!((s.mark, s.pending, s.pending_slot, s.run), (P, 3 * P, c.w.slot, 1));
    let kept = (s.pending_slot, s.pending_time);
    // nearer replaces the value, the time stays
    let s = c.look_at(3, 1, P + 7_000);
    assert_eq!((s.pending, s.pending_slot, s.pending_time, s.mark), (P + 7_000, kept.0, kept.1, P));
    // farther changes nothing, the same distance on the other side neither
    for spot in [P + 8_000, P - 7_000] {
        let s = c.look_at(1, 0, spot);
        assert_eq!((s.pending, s.pending_slot, s.pending_time), (P + 7_000, kept.0, kept.1), "{spot}");
    }
    // the interval ends where it would have ended
    let s = c.look_at(11, 6, P + 9_000);
    assert_eq!(c.w.slot - kept.0, 16);
    assert_eq!((s.mark, s.pending, s.pending_slot, s.run), (P + 5_000, P + 9_000, c.w.slot, 0));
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
fn depth_and_burned_share_are_written_at_every_look() {
    let mut c = Coin::new(SMALL);
    let pool = c.pool;
    c.w.reserves(&pool, Reserves { coin: 2_000_000, pc: 2_000_000, owed_coin: 1_000_000, owed_pc: 1_000_000, lp: 1_000, supply: 10 });
    c.w.wait(1);
    c.w.refresh(c.price, &pool, None).unwrap();
    let s = c.w.seen(c.price);
    assert_eq!((s.depth, s.burned, s.burned_hop, s.pending_slot), (1_000_000, 9_900, 0, 1_000));
}
