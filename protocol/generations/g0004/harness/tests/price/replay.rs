// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Replays with the working values: what the price does while the pool moves. A look every 4 slots unless stated, the
//! clock at `PERPUP_SLOT_MS` a slot (`slot_ms`). The reserves are synthetic; `history.rs` has a recorded hour. A sample
//! needs 16 slots and 4 whole seconds, so what is expected follows from the speed: `Model` has the rule of a sample once
//! more, every look is held to it, and the steps of `M` to the closed form `(1 ± 0.005)^n` besides.

use generation_4_harness::{seconds_of, slot_ms, slots_in};
use solana_address::Address;

use super::world::*;

const P: u64 = 1_000_000;

/// The sampling rule of a seeded account, without restarts but the one asked for.
struct Model {
    mark: u64,
    pending: u64,
    slot: u64,
    time: i64,
    gap: u64,
    calm: u64,
    settled: u64,
    /// The slots of the samples, and `M` after each.
    samples: Vec<u64>,
    marks: Vec<u64>,
    /// The slots of the look that first took the flag and of the one that first gave it back.
    lost: u64,
    back: u64,
}

impl Model {
    fn of(s: Seen) -> Self {
        Model { mark: s.mark, pending: s.pending, slot: s.pending_slot, time: s.pending_time as i64, gap: s.gap,
            calm: s.calm, settled: s.settled, samples: Vec::new(), marks: Vec::new(),
            lost: 0, back: 0 }
    }

    /// The first look after a silence: it starts a run again.
    fn restart(&mut self, slot: u64, time: i64, spot: u64) {
        (self.slot, self.time, self.pending) = (slot, time, spot);
        (self.gap, self.calm, self.settled) = (spot.abs_diff(self.mark), 0, 0);
    }

    fn look(&mut self, slot: u64, time: i64, spot: u64) {
        let m = self.mark;
        let closer = [self.pending, spot].into_iter().min_by_key(|v| (v.abs_diff(m), *v)).unwrap();
        let sample = slot - self.slot >= u64::from(WORKING.rest_slots) && time - self.time >= i64::from(WORKING.rest_seconds);
        if sample {
            let two_sides = (self.pending > m && spot < m) || (self.pending < m && spot > m);
            let value = if two_sides { m } else { closer };
            let most = m * u64::from(WORKING.cap_bps) / 10_000;
            self.mark = value.clamp(m - most, m + most);
            (self.gap, self.pending, self.slot, self.time) = (value.abs_diff(self.mark), spot, slot, time);
            self.samples.push(slot);
            self.marks.push(self.mark);
        } else {
            self.pending = closer;
        }
        let was = self.settled;
        if self.gap > self.mark / 100 {
            (self.calm, self.settled) = (0, 0);
        } else if sample {
            self.calm += 1;
            if self.calm >= 8 {
                self.settled = 1;
            }
        }
        if was == 1 && self.settled == 0 && self.lost == 0 {
            self.lost = slot;
        }
        if was == 0 && self.settled == 1 && self.back == 0 {
            self.back = slot;
        }
    }
}

/// `M` after `n` full steps from 1.0.
fn after(n: usize, up: bool) -> u64 {
    (0..n).fold(P, |m, _| if up { m + m / 200 } else { m - m / 200 })
}

struct Run {
    w: World,
    pool: Pool,
    price: Address,
    start: u64,
    model: Model,
}

/// The most slots between two samples of an account that is looked at every 4: the first look by which the slots and
/// the seconds of the rest have both passed.
fn between_samples() -> u64 {
    u64::from(WORKING.rest_slots).max(slots_in(WORKING.rest_seconds.into())).next_multiple_of(4)
}

impl Run {
    /// A warmed up account at a price of 1.
    fn warm() -> Self {
        let mut w = World::new();
        let pool = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, P * 1_000_000));
        let price = w.init(&pool, 0, WORKING).unwrap();
        let model = Model::of(w.seen(price));
        let mut run = Run { w, pool, price, start: 0, model };
        // 90 samples seed the account; the sample more is for the one that the start was not ready for
        for _ in 0..91 * between_samples() / 4 {
            run.w.wait(4);
            run.set(P);
            run.w.refresh(run.price, &run.pool, None).unwrap();
        }
        let s = run.w.seen(price);
        assert!(s.seeded && s.price == P && s.settled == 1);
        run.model = Model::of(s);
        run.start = run.w.slot;
        run
    }

    /// The slots from the start to the `n`th sample since it.
    fn sample(&self, n: usize) -> u64 {
        self.model.samples[n - 1] - self.start
    }

    fn set(&mut self, spot: u64) {
        let at = self.pool.pc_vault;
        self.w.change(at, |a| set(&mut a.data, 64, spot * 1_000_000));
    }

    fn look(&mut self, slots: u64, spot: u64) -> Seen {
        self.w.wait(slots);
        self.set(spot);
        self.w.refresh(self.price, &self.pool, None).unwrap();
        self.model.look(self.w.slot, self.w.time, spot);
        let s = self.w.seen(self.price);
        assert_eq!((s.mark, s.gap, s.settled, s.pending_slot), (self.model.mark, self.model.gap, self.model.settled, self.model.slot),
            "the look at slot +{}", self.w.slot - self.start);
        s
    }

    /// The slots from the start to the loss of the flag and to its return.
    fn flag(&self) -> (u64, u64) {
        (self.model.lost - self.start, self.model.back - self.start)
    }

    fn line(&self, spot: u64) -> String {
        let s = self.w.seen(self.price);
        let age = self.w.slot - s.posted_slot;
        format!("  slot +{:5}  pool {:.4}  published {:.4} ± {:.4}  gap {:.4}  settled {}  age {age} slots",
            self.w.slot - self.start, spot as f64 / 1e6, s.price as f64 / 1e6, s.conf as f64 / 1e6, s.gap as f64 / 1e6,
            s.settled)
    }
}

/// `M` after `n` full steps from 1.0, against the closed form; each step rounds its length down.
fn steps(m: u64, n: i32, up: bool) {
    let exact = P as f64 * if up { 1.005f64 } else { 0.995 }.powi(n);
    assert!((m as f64 - exact).abs() <= n as f64, "{m} is not {n} steps: {exact}");
}

#[test]
fn a_sample_needs_the_slots_and_the_seconds() {
    let mut r = Run::warm();
    // a look in every slot: how many slots lie between one sample and the next, over 40 of them
    let mut between = Vec::new();
    for _ in 0..41 {
        let (slot, time) = (r.model.slot, r.model.time);
        while r.model.slot == slot {
            r.look(1, P);
        }
        let n = r.model.slot - slot;
        assert!(n >= 16 && r.model.time - time >= 4, "{n}");
        // a slot earlier one of the two was still missing
        assert!(n == 16 || r.model.time - time == 4 && seconds_of(r.model.slot - 1) - seconds_of(slot) < 4, "{n}");
        between.push(n);
    }
    // the first interval began before this loop
    between.remove(0);
    let (least, most) = (*between.iter().min().unwrap(), *between.iter().max().unwrap());
    println!("[replay] {} ms a slot: a sample every {least} to {most} slots", slot_ms());
    assert!(least >= 16 && most <= 16.max(slots_in(4) + 1), "{between:?}");
}

#[test]
fn silence_and_recovery() {
    let mut r = Run::warm();
    println!("[replay] silence of 1,000 slots, the pool 10% lower afterwards");
    let spot = P * 9 / 10;
    r.w.wait(1_000);
    r.set(spot);
    r.w.refresh(r.price, &r.pool, None).unwrap();
    r.model.restart(r.w.slot, r.w.time, spot);
    r.model.samples.clear();
    r.model.marks.clear();
    println!("{}", r.line(spot));
    let s = r.w.seen(r.price);
    assert_eq!((s.settled, s.gap, s.price, s.run), (0, 100_000, P, 0));
    let (mut first, mut settled) = (None, None);
    // 27 samples are needed, and two more to spare
    for _ in 0..29 * between_samples() / 4 {
        let s = r.look(4, spot);
        let at = r.w.slot - r.start - 1_000;
        if first.is_none() && s.posted_slot == r.w.slot {
            first = Some((at, s.price, s.gap, s.settled));
            println!("{}   first publication", r.line(spot));
        }
        if settled.is_none() && s.settled == 1 {
            settled = Some((at, s.price, s.gap));
            println!("{}   settled again", r.line(spot));
        }
    }
    println!("{}", r.line(spot));
    // the first publication is the fourth sample: four steps from the old M, not the pool
    let sample = |n| r.sample(n) - 1_000;
    assert_eq!(first, Some((sample(4), 980_150, 80_150, 0)));
    assert_eq!(after(4, false), 980_150);
    steps(980_150, 4, false);
    // the 20th sample is the first within 1 percent, the 27th the eighth in a row
    assert_eq!(settled, Some((sample(27), 900_000, 0)));
}

/// What a fall of 20 percent does: the first slot at which the flag goes, the slot at which the published price is
/// within 0.1 percent of the end, the widest gap above the pool and the slot at which the flag is back.
#[derive(Debug, PartialEq)]
struct Fall {
    unsettled: u64,
    reached: u64,
    widest_bps: u64,
    settled: u64,
}

/// A linear fall of 20 percent over `slots`, then the price stands.
fn fall(label: &str, seconds: u64) -> (Fall, Run, u64) {
    let slots = slots_in(seconds);
    let mut r = Run::warm();
    println!("[replay] a fall of 20% in {label} ({slots} slots of {} ms)", slot_ms());
    let (mut reached, mut widest, mut unsettled, mut settled) = (0, 0, 0, 0);
    let mut at = 0;
    // the 51st sample is the last that a fall is measured by
    while at < slots + 55 * between_samples() {
        at += 4;
        let spot = P - P / 5 * at.min(slots) / slots;
        let s = r.look(4, spot);
        widest = widest.max((s.price.saturating_sub(spot)) * 10_000 / spot);
        if at % (slots / 4).max(1) < 4 && at <= slots || at > slots && (at - slots) % 250 < 4 {
            println!("{}", r.line(spot));
        }
        if reached == 0 && at >= slots && s.price <= P * 8 / 10 * 1_001 / 1_000 {
            reached = at;
        }
        if unsettled == 0 && s.settled == 0 {
            unsettled = at;
        }
        if unsettled != 0 && settled == 0 && s.settled == 1 {
            settled = at;
        }
    }
    let out = Fall { unsettled, reached, widest_bps: widest, settled };
    println!("  {out:?}");
    assert_eq!(r.w.seen(r.price).price, P * 8 / 10);
    (out, r, slots)
}

#[test]
fn a_fall_of_20_percent_in_30_seconds() {
    // the step of 50 basis points per sample holds the price back: the first sample sees the pool of before, 45 full
    // steps reach the end, the 44th is the first within 1 percent and the 51st the eighth such in a row
    let (out, r, slots) = fall("30 seconds", 30);
    // at each look, M as the rule has it from the samples so far, over the pool of that look
    let widest_bps = (1..=(slots + 1_500).div_ceil(4)).map(|look| {
        let at = 4 * look;
        let taken = r.model.samples.iter().filter(|&&s| s - r.start <= at).count();
        let mark = taken.checked_sub(1).map_or(P, |last| r.model.marks[last]);
        let spot = P - P / 5 * at.min(slots) / slots;
        mark.saturating_sub(spot) * 10_000 / spot
    }).max().unwrap();
    assert_eq!(out, Fall { unsettled: r.flag().0, reached: r.sample(46), widest_bps, settled: r.sample(51) });
    assert_eq!(r.flag(), (out.unsettled, out.settled));
}

#[test]
fn a_fall_of_20_percent_in_10_minutes() {
    let (out, r, slots) = fall("10 minutes", 600);
    // M follows the pool a sample behind and never needs its cap, so the flag stays
    assert_eq!((out.unsettled, out.settled), (0, 0));
    let spot = |slot: u64| P - P / 5 * (slot - r.start).min(slots) / slots;
    let reached = r.model.samples.windows(2).find(|w| spot(w[0]) <= P * 8 / 10 * 1_001 / 1_000).unwrap()[1];
    assert_eq!(out.reached, reached - r.start);
    // A sample takes the look closest to M, which in a fall is the oldest: M stands on the pool of the sample before
    // the last one. So the gap is widest at the last look before a sample: what the pool fell since two samples back
    let widest = |w: &[u64]| (spot(w[0]) - spot(w[2] - 4)) * 10_000 / spot(w[2] - 4);
    let samples: Vec<u64> = std::iter::once(r.start).chain(r.model.samples.iter().copied()).collect();
    assert_eq!(out.widest_bps, samples.windows(3).map(widest).max().unwrap(), "{out:?}");
    let known = [(150, 32), (216, 32), (400, 46), (600, 69)];
    if let Some(&(_, bps)) = known.iter().find(|&&(ms, _)| ms == slot_ms()) {
        assert_eq!(out.widest_bps, bps);
    }
}

#[test]
fn a_price_30_percent_up_at_some_looks() {
    let mut r = Run::warm();
    println!("[replay] the pool 30% up at every second look, for 2,000 slots");
    let mut most = P;
    for i in 0..500u64 {
        let spot = if i % 2 == 0 { P * 13 / 10 } else { P };
        most = most.max(r.look(4, spot).price);
    }
    println!("{}\n  highest published: {:.4}", r.line(P), most as f64 / 1e6);
    assert_eq!(most, P);
    println!("[replay] every look finds the pool 30% up, twice an interval");
    let mut r = Run::warm();
    let mut most = P;
    for _ in 0..250u64 {
        most = most.max(r.look(8, P * 13 / 10).price);
    }
    println!("{}\n  highest published: {:.4}", r.line(P * 13 / 10), most as f64 / 1e6);
    assert_eq!(most, P * 13 / 10);
}

#[test]
fn a_price_30_percent_up_for_two_minutes() {
    let mut r = Run::warm();
    let up = slots_in(120);
    println!("[replay] the pool 30% up for 2 minutes ({up} slots), then back");
    let (mut most, mut unsettled, mut settled) = (P, 0, 0);
    // the slots of the samples, from the rest alone: the slots and the whole seconds that have to pass
    let (mut last, mut since, mut samples) = (r.model.slot, r.model.time - r.w.time, Vec::new());
    for at in (4..=up + slots_in(240)).step_by(4) {
        let slot = r.start + at;
        let time = seconds_of(slot) - seconds_of(r.start);
        if slot - last >= u64::from(WORKING.rest_slots) && time - since >= i64::from(WORKING.rest_seconds) {
            (last, since) = (slot, time);
            samples.push(at);
        }
        let spot = if at <= up { P * 13 / 10 } else { P };
        let s = r.look(4, spot);
        most = most.max(s.price);
        if unsettled == 0 && s.settled == 0 {
            unsettled = at;
        }
        if unsettled != 0 && settled == 0 && s.settled == 1 {
            settled = at;
        }
        if at % 100 == 0 {
            println!("{}", r.line(spot));
        }
    }
    println!("  highest published: {most}, unsettled at +{unsettled}, settled at +{settled}");
    // every sample but the first, which sees the pool of before, moves M up until the pool is back
    let steps_up = r.model.samples.iter().filter(|&&s| s - r.start <= up).count() - 1;
    let top = after(steps_up, true);
    // The first sample after it leaves M where it has a look on either side: where the price of before is the closer
    // one, or where that sample is the first look back. Then down until the gap is within 1 percent of M, and the
    // flag returns with the eighth such sample in a row
    let held = usize::from(P * 13 / 10 - top < top - P || samples[steps_up + 1] <= up + 4);
    let down = (1..).find(|&n| {
        let m = (0..n).fold(top, |m, _| m - m / 200);
        m - P <= m / 100
    }).unwrap();
    let back = samples[steps_up + held + down + 7];
    assert_eq!((most, unsettled, settled), (top, r.flag().0, back));
    assert_eq!(r.flag().1, back);
    steps(most, steps_up as i32, true);
    assert_eq!(r.w.seen(r.price).price, P);
}
