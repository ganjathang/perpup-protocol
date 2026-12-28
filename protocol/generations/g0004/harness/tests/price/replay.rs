// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Replays with the working values: what the price does while the pool moves. A look every 4 slots unless stated, the
//! clock at 400 ms a slot.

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
        format!("  slot +{:5}  pool {:.4}  published {:.4} ± {:.4}  age {age} slots", self.w.slot - self.start,
            spot as f64 / 1e6, s.price as f64 / 1e6, s.conf as f64 / 1e6)
    }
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
    let mut first = 0;
    for _ in 0..200 {
        let s = r.look(4, spot);
        if first == 0 && s.posted_slot == r.w.slot {
            first = r.w.slot - r.start - 1_000;
            println!("{}   first publication", r.line(spot));
        }
    }
    println!("{}", r.line(spot));
    let s = r.w.seen(r.price);
    // nMin = 4 samples of 16 slots after the gap
    assert_eq!((first, s.price), (64, spot));
}

/// A linear fall of 20 percent over `slots`, then the price stands.
fn fall(label: &str, slots: u64) -> (u64, u64) {
    let mut r = Run::warm();
    println!("[replay] a fall of 20% in {label}");
    let (mut reached, mut widest) = (0, 0);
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
    }
    println!("  within 0.1% of the end after {reached} slots; widest gap above the pool {widest} bps");
    assert_eq!(r.w.seen(r.price).price, P * 8 / 10);
    (reached, widest)
}

#[test]
fn a_fall_of_20_percent_in_30_seconds() {
    let (reached, widest) = fall("30 seconds (75 slots)", 75);
    // the step of 50 basis points per 16 slots holds the price back for about 45 samples
    assert!(reached > 500 && reached < 900 && widest > 1_500);
}

#[test]
fn a_fall_of_20_percent_in_10_minutes() {
    let (reached, widest) = fall("10 minutes (1,500 slots)", 1_500);
    assert!(reached >= 1_500 && widest < 300, "{reached} {widest}");
}

#[test]
fn repeated_pushes() {
    let mut r = Run::warm();
    println!("[replay] a push of +30% in every second look, for 2,000 slots");
    let mut most = P;
    for i in 0..500u64 {
        let spot = if i % 2 == 0 { P * 13 / 10 } else { P };
        most = most.max(r.look(4, spot).price);
    }
    println!("{}\n  highest published: {:.4}", r.line(P), most as f64 / 1e6);
    assert_eq!(most, P);
    println!("[replay] the same, but only the pushed state is ever looked at, twice an interval");
    let mut r = Run::warm();
    let mut most = P;
    for _ in 0..250u64 {
        most = most.max(r.look(8, P * 13 / 10).price);
    }
    println!("{}\n  highest published: {:.4}", r.line(P * 13 / 10), most as f64 / 1e6);
    assert!(most > P * 12 / 10);
}

#[test]
fn one_long_push() {
    let mut r = Run::warm();
    println!("[replay] +30% held for 300 slots (2 minutes), then back");
    let mut most = P;
    for at in (4..=900u64).step_by(4) {
        let spot = if at <= 300 { P * 13 / 10 } else { P };
        most = most.max(r.look(4, spot).price);
        if at % 100 == 0 {
            println!("{}", r.line(spot));
        }
    }
    println!("  highest published: {:.4}", most as f64 / 1e6);
    assert!(most > P && most < P * 111 / 100);
    assert_eq!(r.w.seen(r.price).price, P);
}
