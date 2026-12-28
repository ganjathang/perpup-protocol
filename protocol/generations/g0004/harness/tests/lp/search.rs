// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Random orders of trades, prices and settlements of up to three traders, who may be one person. A seed gives the whole
// run. After every step the money of the traders and of the pool is read from the accounts, at the mark and with the fees
// that wait. What a new price changes is kept apart from what a step at one price changes.
//
// HARNESS_SEARCH=<first seed>,<seeds>,<steps>,<threads> searches more than a run of the suites does.

const SEARCH: [u64; 4] = [1, 100, 60, 2];
const PEOPLE: [&str; 3] = ["tom", "uma", "vic"];
/// The prices of a run stay within a factor of four.
const PRICES: std::ops::RangeInclusive<u64> = 25_000_000..=99_990_000;
/// Amounts are counted in parts of a fee's split, so that nothing is rounded.
const PARTS: i128 = 10_000;

impl Draw {
    fn of<T: Copy>(&mut self, all: &[T]) -> T { all[self.below(all.len() as u64) as usize] }
}

/// What everybody has, in `PARTS`: the traders together, the pool with its part of the waiting fees.
#[derive(Clone, Copy, Debug)]
struct Standing { traders: i128, pool: i128, fees: u64 }

/// What a run came to, all of it at one price: new prices are left out.
#[derive(Clone, Copy, Debug)]
struct Found { seed: u64, steps: u64, refused: u64, flat: u64, liquidations: u64, takeovers: u64, crossed: u64, ended: bool, marks: (u64, u64), wound_down: bool,
    /// The most that one step gave the traders, and the least that one gave the pool.
    best_step: i128, worst_step: i128,
    /// The least that the pool had gained at any time, and whenever nobody had a position; the most that the traders had.
    pool_low: i128, pool_flat: i128, traders_high: i128,
    /// The same at the end of the run, when everybody has closed.
    pool_end: i128, traders_end: i128 }

struct Searcher<'a> { world: World, p: Pool, draw: Draw, people: &'a [&'static str], found: Found, pool: i128, traders: i128, opened: bool, bps: u16 }

impl Searcher<'_> {
    fn standing(&self) -> Standing {
        // Who owes more than they hold cannot lose more.
        let traders = self.people.iter().map(|u| self.world.marked(&self.p, portfolio_of(u)).max(0)).sum::<i128>() * PARTS;
        let fees = self.world.u(self.p.market, mkt::REWARD);
        let waits = i128::from(fees) * 8_000 + i128::from(self.world.u(self.p.key, pol::FEE_CARRY));
        Standing { traders, pool: self.world.marked(&self.p, self.p.portfolio) * PARTS + waits, fees }
    }
    fn active(&self) -> bool { self.world.status(&self.p) == 0 }
    fn flat(&self) -> bool {
        self.people.iter().map(|u| portfolio_of(u)).chain([self.p.portfolio]).all(|k| self.world.contracts(&self.p, k) == 0)
    }
    fn refreshes(&self, users: &[&str]) -> Vec<Instruction> {
        let all = std::iter::once(self.p.portfolio).chain(users.iter().map(|u| portfolio_of(u)));
        all.filter(|k| self.world.position(&self.p, *k).is_some()).map(|k| self.world.ix_refresh(&self.p, k)).collect()
    }
    /// Sends a step at one price and counts what it changed. A refused one changes nothing.
    fn step(&mut self, what: &str, signers: &[&str], ixs: &[Instruction]) -> bool {
        let before = self.standing();
        let keys: Vec<Keypair> = signers.iter().map(|u| wallet(u)).collect();
        let out = send(&mut self.world, &keys.iter().collect::<Vec<_>>(), &[&[compute_limit(1_400_000)][..], ixs].concat());
        self.found.steps += 1;
        if !out.accepted {
            assert!(out.error.starts_with("InstructionError") && out.program != "ComputeBudget", "seed {}: {what}: {}", self.found.seed, out.error);
            self.found.refused += 1;
            return false;
        }
        let after = self.standing();
        let (traders, pool) = (after.traders - before.traders, after.pool - before.pool);
        self.traders += traders;
        self.pool += pool;
        let at = format!("seed {}, {} basis points, step {}, {what}", self.found.seed, self.bps, self.found.steps);
        assert!(traders <= 0, "{at}: the traders have {traders} parts more at one price");
        // The pool pays the fee for what it takes over and has four fifths of it back.
        let fees = after.fees.saturating_sub(before.fees);
        assert!(pool >= -2_000 * i128::from(fees), "{at}: the pool has {} parts less, {fees} of fees", -pool);
        let f = &mut self.found;
        (f.best_step, f.worst_step) = (f.best_step.max(traders), f.worst_step.min(pool));
        (f.pool_low, f.traders_high) = (f.pool_low.min(self.pool), f.traders_high.max(self.traders));
        self.opened |= fees > 0;
        if self.opened && self.flat() {
            self.found.flat += 1;
            self.found.pool_flat = self.found.pool_flat.min(self.pool);
            assert!(self.pool >= 0, "{at}: all positions are closed and the pool has {} parts less", -self.pool);
        }
        true
    }
    fn quantity(&mut self, whole: u64) -> u64 {
        let base = self.world.capacity(&self.p);
        let n = match self.draw.below(8) {
            0 => 1 + self.draw.below(40),
            1 => 1 + self.draw.below(20_000),
            2 | 3 => whole,
            4 => base * 3,
            5 => whole / (2 + self.draw.below(9)),
            _ => 1 + self.draw.below(base),
        };
        n.max(1)
    }
    fn trades(&mut self, user: &'static str, closes: bool) {
        let k = portfolio_of(user);
        let held = self.world.contracts(&self.p, k);
        let side = self.world.position(&self.p, k).map_or(0, |l| l.side);
        if closes && held == 0 { return; }
        // An order against an own position without the flag turns it around.
        let buys = if closes { side == 2 } else { self.draw.below(2) == 0 };
        let quantity = if held > 0 { self.quantity(held) } else { let base = self.world.capacity(&self.p); self.quantity(base) };
        // Core refuses to close more than there is.
        let quantity = if closes { quantity.min(held) } else { quantity };
        let mut ixs = self.refreshes(&[user]);
        ixs.push(self.world.ix_trade(&self.p, user, buys, closes, quantity));
        self.step(&format!("{user} {} {quantity}", if closes { "closes" } else if buys { "buys" } else { "sells" }), &[user], &ixs);
    }
    /// Both sides of a trade without the pool, at the mark or up to its fiftieth beside it.
    fn crosses(&mut self) {
        let (a, b) = (self.draw.of(self.people), self.draw.of(self.people));
        if a == b { return; }
        let base = self.world.capacity(&self.p);
        let quantity = self.quantity(base);
        let mut ixs = self.refreshes(&[a, b]);
        let mut pair = self.world.ix_pair(&self.p, a, b, quantity);
        let (mark, price) = (self.world.mark(&self.p), self.draw.of(&[0, 98, 99, 101, 102]));
        let at = pair.data.len() - 8;
        pair.data[at..].copy_from_slice(&(mark / 100 * price).to_le_bytes());
        ixs.push(pair);
        if self.step(&format!("{a} buys {quantity} of {b} at {price} percent"), &[a, b], &ixs) { self.found.crossed += 1; }
    }
    /// New prices, most of a run's in one direction. The mark follows each as far as Core lets it, 75 basis points.
    fn moves(&mut self) {
        let up = (self.draw.below(6) == 0) != (self.found.seed % 4 == 0);
        for _ in 0..self.draw.of(&[1, 1, 4, 16, 50]) {
            let shown = self.world.u(self.p.price(), 73);
            let by = shown * self.draw.of(&[1, 10, 75, 500]) / 10_000;
            let price = (if up { shown + by } else { shown - by }).clamp(*PRICES.start(), *PRICES.end()) / 10 * 10;
            self.world.next_round(&self.p, price);
            self.world.crank(&self.p);
        }
        self.found.marks = (self.found.marks.0.min(self.world.mark(&self.p)), self.found.marks.1.max(self.world.mark(&self.p)));
    }
    fn liquidates(&mut self) {
        for user in self.people {
            if !self.active() || self.world.marked(&self.p, portfolio_of(user)) >= 0 { continue; }
            let ix = core_ix(vec![12], vec![r(dex()), w(portfolio_of(user)), w(self.p.market)]);
            if self.step(&format!("{user} is liquidated"), &[], &[ix]) { self.found.liquidations += 1; }
        }
    }
    /// Somebody else takes what may be taken of a position whose money no longer covers its maintenance margin.
    fn takes(&mut self) {
        for loser in self.people {
            let k = portfolio_of(loser);
            let least = part(self.world.contracts(&self.p, k), self.world.mark(&self.p), 1_000_000) / 6;
            let money = self.world.marked(&self.p, k);
            let taker = self.draw.of(self.people);
            if !self.active() || taker == *loser || money < 0 || money >= least.into() { continue; }
            let ixs = self.world.ix_take(&self.p, loser, taker);
            if self.step(&format!("{taker} takes over from {loser}"), &[taker], &ixs) { self.found.takeovers += 1; }
        }
    }
    fn settle(&mut self) { let ix = self.world.ix_settle_fees(&self.p); self.step("SettleFees", &[], &[ix]); }

    fn run(mut self, steps: u64) -> Found {
        // No new price in every other run; the fees are settled after each step, now and then, or not before the end.
        let (prices, settles) = (self.found.seed % 2 == 0, self.draw.below(3));
        for _ in 0..steps {
            if !self.active() { break; }
            let user = self.draw.of(self.people);
            match self.draw.below(16) {
                0..=5 => self.trades(user, false),
                6..=10 => self.trades(user, true),
                11 => self.crosses(),
                _ if prices => self.moves(),
                _ => self.trades(user, true),
            }
            self.liquidates();
            self.takes();
            if self.active() && (settles == 0 || settles == 1 && self.draw.below(6) == 0) { self.settle(); }
        }
        // Everybody closes; the pool takes over in as many orders as it needs.
        for _ in 0..12 {
            if !self.active() || self.flat() { break; }
            for user in self.people {
                if !self.active() || self.world.contracts(&self.p, portfolio_of(user)) == 0 { continue; }
                let held = self.world.contracts(&self.p, portfolio_of(user));
                let buys = self.world.position(&self.p, portfolio_of(user)).unwrap().side == 2;
                let mut ixs = self.refreshes(&[user]);
                ixs.push(self.world.ix_trade(&self.p, user, buys, true, held));
                self.step(&format!("{user} closes {held} at the end"), &[user], &ixs);
            }
            self.liquidates();
        }
        if self.active() { self.settle(); }
        self.found.ended = self.flat();
        self.found.wound_down = !self.active();
        (self.found.pool_end, self.found.traders_end) = (self.pool, self.traders);
        assert!(self.world.sim.conserves(quote()));
        self.found
    }
}

fn searcher(start: &World, p: Pool, bps: u16, seed: u64) -> Searcher<'static> {
    let mut world = start.clone();
    let mut draw = Draw((seed << 16 | u64::from(bps)).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let people = &PEOPLE[..2 + draw.below(2) as usize];
    for user in people { let money = draw.of(&[5, 14, 40, 1_000, 100_000]); world.trader(user, money * USDC); }
    let found = Found { seed, steps: 0, refused: 0, flat: 0, liquidations: 0, takeovers: 0, crossed: 0, ended: false, marks: (u64::MAX, 0), wound_down: false, best_step: i128::MIN, worst_step: 0,
        pool_low: 0, pool_flat: i128::MAX, traders_high: 0, pool_end: 0, traders_end: 0 };
    Searcher { world, p, draw, people, found, pool: 0, traders: 0, opened: false, bps }
}

/// The search sees one unit that a step gives a trader.
#[test]
#[should_panic(expected = "the traders have 10000 parts more at one price")]
fn a_unit_for_a_trader_stops_the_search() {
    let (world, p) = World::graduated_at(1_000, 0);
    let mut search = searcher(&world, p, 1_000, 1);
    let gift = ix_collateral("bob", portfolio_of("tom"), 1);
    search.step("a unit for Tom", &["bob"], &[gift]);
}

/// At one price no step gives the traders anything, whoever they are. A step costs the pool at most the fifth of its own
/// fee that goes to the treasury, and whenever all positions are closed the pool has not lost.
#[test]
fn no_order_of_trades_pays_the_traders_at_one_price() {
    let named = std::env::var("HARNESS_SEARCH").ok();
    let [first, seeds, steps, threads] = named.map_or(SEARCH, |text| {
        let numbers: Vec<u64> = text.split(',').map(|n| n.parse().expect("HARNESS_SEARCH is four numbers")).collect();
        numbers.try_into().expect("HARNESS_SEARCH is four numbers")
    });
    for bps in FEES {
        let starts = [0, 3 * TARGET].map(|extra| World::graduated_at(bps, extra));
        let found: Vec<Found> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads).map(|n| {
                let starts = starts.clone();
                scope.spawn(move || (first..first + seeds).filter(|seed| seed % threads == n)
                    .map(|seed| { let (world, p) = &starts[usize::from(seed % 4 == 3)]; searcher(world, *p, bps, seed).run(steps) }).collect::<Vec<_>>())
            }).collect();
            workers.into_iter().flat_map(|w| w.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
        });
        let count = |of: fn(&Found) -> u64| found.iter().map(of).sum::<u64>();
        println!("[search] {bps} basis points, seeds {first} to {}: {} steps, {} refused, {} times all closed, {} liquidations, {} takeovers, {} trades without the pool, {} runs closed at the end",
            first + seeds - 1, count(|f| f.steps), count(|f| f.refused), count(|f| f.flat), count(|f| f.liquidations), count(|f| f.takeovers),
            count(|f| f.crossed), count(|f| f.ended.into()));
        println!("[search]   marks from {} to {}, {} markets wound down", found.iter().map(|f| f.marks.0).min().unwrap(), found.iter().map(|f| f.marks.1).max().unwrap(),
            count(|f| f.wound_down.into()));
        let units = |n: i128| n as f64 / PARTS as f64;
        let least = |of: fn(&Found) -> i128| found.iter().map(|f| (of(f), f.seed)).min().unwrap();
        for (what, (n, seed)) in [("the pool's worst step", least(|f| f.worst_step)), ("the pool's lowest gain at any time", least(|f| f.pool_low)),
            ("the pool's lowest gain with all closed", least(|f| f.pool_flat)), ("the pool's lowest gain at the end", least(|f| if f.ended { f.pool_end } else { i128::MAX })),
            ("the traders' smallest loss in a step", least(|f| -f.best_step)), ("the traders' smallest loss at the end", least(|f| -f.traders_end))] {
            println!("[search]   {what}: {:.4} (seed {seed})", units(n));
        }
        assert!(count(|f| f.steps) - count(|f| f.refused) > seeds * steps / 4 && count(|f| f.flat) > 0, "the runs do too little");
    }
}
