// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Replays with the working values: what the price does while the pool moves. A look every 4 slots unless stated, the
//! clock at 400 ms a slot. The reserves are synthetic; `history.rs` has a recorded hour. Expected values are literal,
//! and the steps of `M` are held to the closed form `(1 ± 0.005)^n` besides.

use solana_address::Address;

use super::world::*;

const P: u64 = 1_000_000;

struct Run {
    w: World,
    pool: Pool,
    price: Address,
    start: u64,
}

impl Run {
    /// A warmed up account at a price of 1.
    fn warm() -> Self {
        let mut w = World::new();
        let pool = w.pool((Address::new_unique(), 6), (USDC, 6), Reserves::of(1_000_000_000_000, P * 1_000_000));
        let price = w.init(&pool, 0, WORKING).unwrap();
        let mut run = Run { w, pool, price, start: 0 };
        for _ in 0..400 {
            run.look(4, P);
        }
        assert!(run.w.seen(price).seeded && run.w.seen(price).price == P);
        run.start = run.w.slot;
        run
    }

    fn set(&mut self, spot: u64) {
        let at = self.pool.pc_vault;
        self.w.change(at, |a| set(&mut a.data, 64, spot * 1_000_000));
    }

    fn look(&mut self, slots: u64, spot: u64) -> Seen {
        self.w.wait(slots);
        self.set(spot);
        self.w.refresh(self.price, &self.pool, None).unwrap();
        self.w.seen(self.price)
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
fn silence_and_recovery() {
    let mut r = Run::warm();
    println!("[replay] silence of 1,000 slots, the pool 10% lower afterwards");
    let spot = P * 9 / 10;
    r.w.wait(1_000);
    r.set(spot);
    r.w.refresh(r.price, &r.pool, None).unwrap();
    println!("{}", r.line(spot));
    let s = r.w.seen(r.price);
    assert_eq!((s.settled, s.gap, s.price, s.run), (0, 100_000, P, 0));
    let (mut first, mut settled) = (None, None);
    for _ in 0..200 {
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
    assert_eq!(first, Some((64, 980_150, 80_150, 0)));
    steps(980_150, 4, false);
    // the 20th sample is the first within 1 percent, the 27th the eighth in a row
    assert_eq!(settled, Some((432, 900_000, 0)));
    assert_eq!(432, 27 * 16);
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
fn fall(label: &str, slots: u64) -> Fall {
    let mut r = Run::warm();
    println!("[replay] a fall of 20% in {label}");
    let (mut reached, mut widest, mut unsettled, mut settled) = (0, 0, 0, 0);
    let mut at = 0;
    while at < slots + 1_500 {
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
    out
}

#[test]
fn a_fall_of_20_percent_in_30_seconds() {
    // the step of 50 basis points per 16 slots holds the price back for 46 samples
    let expect = Fall { unsettled: 32, reached: 736, widest_bps: 2_313, settled: 816 };
    assert_eq!(fall("30 seconds (75 slots)", 75), expect);
}

#[test]
fn a_fall_of_20_percent_in_10_minutes() {
    let expect = Fall { unsettled: 0, reached: 1_520, widest_bps: 46, settled: 0 };
    assert_eq!(fall("10 minutes (1,500 slots)", 1_500), expect);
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
    println!("[replay] the pool 30% up for 300 slots (2 minutes), then back");
    let (mut most, mut unsettled, mut settled) = (P, 0, 0);
    for at in (4..=900u64).step_by(4) {
        let spot = if at <= 300 { P * 13 / 10 } else { P };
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
    // 17 samples move M up before the pool is back
    assert_eq!((most, unsettled, settled), (1_088_478, 32, 656));
    steps(most, 17, true);
    assert_eq!(r.w.seen(r.price).price, P);
}
