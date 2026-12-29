// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Shares change hands while the published price still follows the exchange pool: whoever leaves or joins on the way does so
// at the worse of mark and look, so that it gains nothing over waiting for the mark. Real looks of real swaps price it all.

const SHOWN: u64 = 50_000_000;
/// What rounding may leave between two ways to the same end, in quote atoms.
const DUST: u64 = 100;
/// Where a price account says that its source stands still enough for deposits.
const SETTLED: usize = 296;

/// A market on the price program's own price, with two holders of half of the shares each.
#[derive(Clone)]
struct Holders { w: World, p: Pool, rp: RealPool }

impl Holders {
    /// Uma holds all that the market takes: the pool is short where she buys, and long where she sells.
    fn full(buys: bool) -> Self { Self::full_on(false, buys) }
    fn full_on(two: bool, buys: bool) -> Self {
        let (mut w, p, rp) = World::real_graduated_on(two);
        w.trader("uma", 20_000 * USDC);
        let (a, c) = (w.held(&p, "alice"), w.held(&p, "carol"));
        let half = (a + c) / 2;
        let (from, to) = if a > c { ("alice", "carol") } else { ("carol", "alice") };
        let transfer = ix_token_transfer(from, w.shares(&p, from), w.shares(&p, to), a.max(c) - half);
        w.must(&[transfer], &[&wallet(from)]);
        let mut world = Self { w, p, rp };
        let mut quantity = world.w.u(p.market, 248);
        while !world.w.real_fill(&p, &rp, "uma", buys, quantity, true).accepted { quantity = quantity * 9 / 10; }
        assert_eq!(world.w.position(&p, p.portfolio).map(|l| (l.side == 2, l.raw)), Some((buys, quantity)));
        world
    }
    /// Swaps bring the exchange pool to `price`.
    fn shows(&mut self, price: u64) {
        let k = COIN_RESERVE as f64 * PC_RESERVE as f64;
        let pc = (k * price as f64 / 1e7).sqrt();
        self.w.set_vaults(&self.rp, self.p.site.mint, (k / pc) as u64, pc as u64);
    }
    fn brings(&self) -> Vec<Instruction> { self.w.current(&self.p, &self.rp).to_vec() }
    /// The next sample, brought to the market where it publishes.
    fn sample(&mut self) {
        self.w.pass(between_looks());
        let ixs = [vec![compute_limit(1_400_000)], self.brings()].concat();
        if !send(&mut self.w, &[], &ixs).accepted {
            let look = self.w.ix_look(&self.rp);
            self.w.must(&[look], &[]);
        }
    }
    /// Samples until the mark is what the exchange pool shows and the source takes deposits again.
    fn arrives(&mut self) {
        for _ in 0..600 {
            self.sample();
            let look = self.w.u(self.rp.price, 216);
            if self.w.mark(&self.p).abs_diff(look) <= 1 && self.w.u(self.rp.price, 73).abs_diff(look) <= 1 && self.w.u(self.rp.price, SETTLED) == 1 { return; }
        }
        panic!("the mark does not arrive");
    }
    /// The next sample, the refresh and the execution in one transaction.
    fn executes(&mut self, request: Address) {
        self.w.pass(between_looks());
        self.executes_now(request);
    }
    fn executes_now(&mut self, request: Address) {
        let mut ixs = [vec![compute_limit(1_400_000)], self.brings()].concat();
        if self.w.position(&self.p, self.p.portfolio).is_some() { ixs.push(self.w.ix_refresh(&self.p, self.p.portfolio)); }
        ixs.push(self.w.ix_execute(&self.p, request));
        let out = send(&mut self.w, &[], &ixs);
        assert!(out.accepted, "{} from {}", out.error, out.program);
    }
    fn nonce(&self) -> u32 { u32::try_from(self.w.now().0).unwrap() }
    fn leaves(&mut self, user: &'static str) {
        let held = self.w.held(&self.p, user);
        if held == 0 { return; }
        let request = self.w.requests_redemption(&self.p, &Redemption { nonce: self.nonce(), ..redemption(user, held) });
        self.executes(request);
    }
    fn joins(&mut self, user: &'static str, amount: u64) {
        let request = self.w.requests_deposit(&self.p, &Deposit { nonce: self.nonce(), max_loss: MAX, ..deposit(user, amount) });
        self.executes(request);
    }
    /// The mark arrives, Uma closes, and the holders leave in this order with all that they have.
    fn ends(&mut self, holders: &[&'static str]) {
        self.arrives();
        let (p, rp) = (self.p, self.rp);
        let (buys, held) = self.w.position(&p, portfolio_of("uma")).map(|l| (l.side == 2, l.raw)).unwrap();
        let out = self.w.real_fill(&p, &rp, "uma", buys, held, false);
        assert!(out.accepted, "{} from {}", out.error, out.program);
        for portfolio in [p.portfolio, portfolio_of("uma"), p.portfolio] { self.w.refresh(&p, portfolio); }
        for user in holders {
            self.leaves(user);
            assert_eq!(self.w.held(&p, user), 0, "{user}");
        }
    }
    fn cash(&self, user: &str) -> u64 { self.w.tokens(quote_of(user)) }
}

/// The price that costs the pool `bps` where `costs`, and brings it as much otherwise.
fn moved(pool_short: bool, costs: bool, bps: u64) -> u64 {
    if pool_short == costs { SHOWN + SHOWN * bps / 10_000 } else { SHOWN - SHOWN * bps / 10_000 }
}

#[test]
fn who_leaves_before_the_mark_arrives_gets_no_more_than_who_stays() {
    for short in [true, false] {
        let start = Holders::full(short);
        for (bps, late) in [(200, 0), (1_000, 0), (1_000, 1), (1_000, 3), (3_000, 0)] {
            let ends = |leaves: bool| {
                let mut run = start.clone();
                run.shows(moved(short, true, bps));
                for _ in 0..late { run.sample(); }
                let held = run.w.held(&run.p, "alice");
                if leaves { run.leaves("alice"); }
                let left = held - run.w.held(&run.p, "alice");
                run.ends(&["alice", "carol"]);
                (run.cash("alice"), run.cash("carol"), left)
            };
            let (stays, goes) = (ends(false), ends(true));
            let case = format!("short {short}, {bps} bps, {late} samples late: {stays:?} against {goes:?}");
            assert!(goes.2 > 0, "{case}");
            assert!(goes.0 <= stays.0 + DUST, "{case}");
            assert!(goes.1 + DUST >= stays.1, "{case}");
        }
    }
}

#[test]
fn who_joins_before_the_mark_arrives_gets_no_more_than_who_waits_for_it() {
    for short in [true, false] {
        let mut start = Holders::full(short);
        start.w.trader("mallory", 1_000 * USDC);
        let mint = start.w.share_mint(&start.p);
        start.w.share_account("mallory", mint);
        for bps in [200, 1_000, 3_000] {
            for amount in [100 * USDC, 5_000 * USDC] {
                let ends = |waits: bool| {
                    let mut run = start.clone();
                    run.shows(moved(short, false, bps));
                    if waits { run.arrives(); }
                    run.joins("mallory", amount);
                    assert!(run.w.held(&run.p, "mallory") > 0);
                    run.ends(&["mallory", "alice", "carol"]);
                    (run.cash("mallory"), run.cash("alice"))
                };
                let (waited, early) = (ends(true), ends(false));
                let case = format!("short {short}, {bps} bps, {amount}: {waited:?} against {early:?}");
                assert!(early.0 <= waited.0 + DUST, "{case}");
                assert!(early.1 + DUST >= waited.1, "{case}");
            }
        }
    }
}

/// Every execution makes its own look, so what somebody else has looked at in the same slot does not change the payment.
#[test]
fn the_look_of_the_execution_prices_it_and_not_an_earlier_one_of_the_slot() {
    let mut start = Holders::full(true);
    let part = start.w.held(&start.p, "alice") / 10;
    let request = start.w.requests_redemption(&start.p, &Redemption { nonce: 1, ..redemption("alice", part) });
    let costs = moved(true, true, 1_000);
    start.shows(costs);
    start.w.pass(between_looks());
    let paid = |other: Option<u64>| {
        let mut run = start.clone();
        if let Some(price) = other {
            run.shows(price);
            let look = run.w.ix_look(&run.rp);
            run.w.must(&[look], &[]);
            run.shows(costs);
        }
        let (cash, held) = (run.cash("alice"), run.w.held(&run.p, "alice"));
        run.executes_now(request);
        assert_eq!(run.w.held(&run.p, "alice"), held, "all of it is paid");
        run.cash("alice") - cash
    };
    let alone = paid(None);
    for price in [SHOWN, costs, moved(true, false, 1_000)] {
        let behind = paid(Some(price));
        assert!(behind.abs_diff(alone) <= 1, "{behind} behind a look at {price}, {alone} alone");
    }
}

/// The look, the record, the market at its new mark and the execution go in one transaction, for a price of one pool and of two.
#[test]
fn a_look_and_the_execution_it_prices_fit_one_transaction() {
    for two in [false, true] {
        let mut start = Holders::full_on(two, true);
        start.w.trader("mallory", 1_000 * USDC);
        let mint = start.w.share_mint(&start.p);
        start.w.share_account("mallory", mint);
        let part = start.w.held(&start.p, "alice") / 10;
        let leaves = start.w.requests_redemption(&start.p, &Redemption { nonce: 1, ..redemption("alice", part) });
        let joins = start.w.requests_deposit(&start.p, &Deposit { nonce: 2, max_loss: MAX, ..deposit("mallory", 100 * USDC) });
        start.w.pass(between_looks());
        for (what, request) in [("redemption", leaves), ("deposit", joins)] {
            let mut run = start.clone();
            let ixs = [vec![compute_limit(1_400_000)], run.brings(), vec![run.w.ix_execute(&run.p, request)]].concat();
            let out = send(&mut run.w, &[], &ixs);
            measured_real(&format!("{what} at a look, {} pool route", if two { "two" } else { "one" }), &out);
        }
    }
}
