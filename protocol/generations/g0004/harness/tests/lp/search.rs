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
#[derive(Clone, Copy, Debug, PartialEq)]
struct Standing { traders: i128, pool: i128, fees: u64 }

/// What a run came to, all of it at one price: new prices are left out.
#[derive(Clone, Copy, Debug)]
struct Found { seed: u64, steps: u64, refused: u64, flat: u64, moved: u64, liquidations: u64, takeovers: u64, crossed: u64, ended: bool, marks: (u64, u64), wound_down: bool,
    /// The most that one step gave the traders, and the least that one gave the pool.
    best_step: i128, worst_step: i128,
    /// The least that the pool had gained at any time; the most that the traders had.
    pool_low: i128, traders_high: i128,
    /// The least that the pool gained from one time without positions to the next, with one price all the way and with others,
    /// and the least that those who only have shares gained, with one price.
    pool_flat: i128, pool_moved: i128, others_flat: i128,
    /// Steps with shares, and what came of them; runs that ended with every share paid out.
    share_steps: u64, deposits: u64, redemptions: u64, checked: u64, full: u64, parts: u64, returned: u64, left: u64, paid: (u64, u64),
    /// Requests executed, and those that were not compared because they were deposits.
    executed: u64, deposit_skips: u64,
    /// Openings of a squeeze that were taken, and refused ones.
    squeeze_added: u64, squeeze_refused: u64,
    /// The same at the end of the run, when everybody has closed.
    pool_end: i128, traders_end: i128 }

struct Searcher<'a> { world: World, p: Pool, draw: Draw, people: &'a [&'static str], shares: Shares, found: Found, pool: i128, traders: i128, since: Interval, bps: u16,
    /// All money of the run, what `outside` had taken out of it more than the pool shows, and a fault that a test plants.
    all: i128, astray: i128, planted: Option<Planted>,
    /// The market winds down before everybody leaves.
    winds: bool }

/// The time since nobody had a position: what the pool had gained by then, the money behind all shares and their number,
/// whether a fee was paid since, whether the mark moved while somebody had a position, and what the deposits since may have
/// cost the others by rounding.
#[derive(Clone, Copy, Default)]
struct Interval { pool: i128, base: i128, total: i128, opened: bool, moved: bool, rounding: i128 }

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
    fn at(&self, what: &str) -> String { format!("seed {}, {} basis points, step {}, {what}", self.found.seed, self.bps, self.found.steps) }
    /// Sends a step. A refused one changes nothing.
    fn sends(&mut self, what: &str, signers: &[&str], ixs: &[Instruction]) -> bool {
        let keys: Vec<Keypair> = signers.iter().map(|u| if *u == "opener" { opener() } else { wallet(u) }).collect();
        let out = send(&mut self.world, &keys.iter().collect::<Vec<_>>(), &[&[compute_limit(1_400_000)][..], ixs].concat());
        self.found.steps += 1;
        if out.accepted { return true; }
        assert!(out.error.starts_with("InstructionError") && out.program != "ComputeBudget", "{}: {}", self.at(what), out.error);
        self.found.refused += 1;
        false
    }
    /// A step of trades at one price, and what it changed.
    fn step(&mut self, what: &str, signers: &[&str], ixs: &[Instruction]) -> bool {
        let (before, own) = (self.standing(), self.wealth());
        let (debts, buffer) = (self.debts(), self.world.u(self.p.market, mkt::BUFFER));
        if !self.sends(what, signers, ixs) { return false; }
        let after = self.standing();
        let (traders, pool) = (after.traders - before.traders, after.pool - before.pool);
        self.traders += traders;
        self.pool += pool;
        let at = self.at(what);
        assert!(traders <= 0, "{at}: the traders have {traders} parts more at one price");
        // Also with what their shares gain by it.
        assert!(self.wealth() - own <= 1, "{at}: the traders have {} parts more, with their shares", self.wealth() - own);
        // The pool pays the fee for what it takes over and has four fifths of it back.
        let fees = after.fees.saturating_sub(before.fees);
        assert!(pool >= -2_000 * i128::from(fees), "{at}: the pool has {} parts less, {fees} of fees", -pool);
        let f = &mut self.found;
        (f.best_step, f.worst_step) = (f.best_step.max(traders), f.worst_step.min(pool));
        (f.pool_low, f.traders_high) = (f.pool_low.min(self.pool), f.traders_high.max(self.traders));
        // A debt that a liquidation clears is paid by the buffer. What it cannot pay ends the market: until the claims are paid,
        // the pool still shows its whole gain.
        let buffer = buffer - self.world.u(self.p.market, mkt::BUFFER);
        let uncovered = debts - self.debts() - i128::from(buffer);
        assert!(uncovered == 0 || uncovered > 0 && !self.active() && self.world.u(self.p.market, mkt::BUFFER) == 0, "{at}: {uncovered} of a debt are not covered");
        self.astray -= uncovered * PARTS;
        self.nothing_goes_astray(&at);
        self.since.opened |= fees > 0;
        if self.since.opened && self.flat() { self.closes_the_interval(&at); }
        true
    }
    /// Nobody has a position: the pool must not have lost since the last time, whatever it gained before, and neither must
    /// a share of those who only have shares, but for the rounding of the deposits since. Their money is what the others did
    /// not get, so it does not come from the pool's own accounts.
    fn closes_the_interval(&mut self, at: &str) {
        let gained = self.pool - self.since.pool;
        let (base, total, held) = (self.all - self.outside() - self.astray, i128::from(self.world.total(&self.p)), self.others());
        // What a share lost, times both numbers of shares.
        let lost = self.since.base * total - base * self.since.total;
        if self.since.moved {
            self.found.moved += 1;
            self.found.pool_moved = self.found.pool_moved.min(gained);
        } else {
            self.found.flat += 1;
            self.found.pool_flat = self.found.pool_flat.min(gained);
            assert!(gained >= 0, "{at}: all positions are closed and the pool has {} parts less than the last time", -gained);
            self.found.others_flat = self.found.others_flat.min(-(lost / self.since.total * held / total));
            assert!(lost <= 0 || lost.checked_mul(held).is_some_and(|l| l <= self.since.rounding * self.since.total * total),
                "{at}: all positions are closed and the others' shares are worth {} parts less, {} by rounding", lost / total * held / self.since.total, self.since.rounding);
        }
        assert!(self.pool >= 0, "{at}: all positions are closed and the pool has {} parts less than at first", -self.pool);
        self.since = Interval { pool: self.pool, base, total, ..Interval::default() };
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
        self.world.mark_checked(&self.p);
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
    /// A round with `price`, as far as the FEED takes it from the one that is `shown`. While the mark stays, nobody's money
    /// changes.
    fn new_price(&mut self, price: u64, shown: u64) {
        let (mark, before) = (self.world.mark(&self.p), self.standing());
        let open = self.people.iter().map(|u| portfolio_of(u)).chain([self.p.portfolio]).filter(|k| self.world.contracts(&self.p, *k) > 0).count() as i128;
        self.world.next_round(&self.p, price.clamp(shown - shown / 5, shown + shown / 5) / 10 * 10);
        self.world.crank(&self.p);
        if self.world.mark(&self.p) != mark { self.since.moved |= !self.flat(); } else {
            assert_eq!(self.standing(), before, "{}", self.at("a round at the mark"));
        }
        // Core rounds each position by less than an atom against its owner.
        let astray = self.all - self.outside() - self.base();
        assert!((astray - self.astray).abs() <= open * PARTS, "{}: {} parts astray", self.at("a new price"), astray - self.astray);
        self.astray = astray;
        self.found.marks = (self.found.marks.0.min(self.world.mark(&self.p)), self.found.marks.1.max(self.world.mark(&self.p)));
    }
    /// New prices, most of a run's in one direction. The mark follows each as far as Core lets it, 75 basis points.
    fn moves(&mut self) {
        let up = (self.draw.below(6) == 0) != (self.found.seed % 4 == 0);
        for _ in 0..self.draw.of(&[1, 1, 4, 16, 50]) {
            let shown = self.world.u(self.p.price(), 73);
            let by = shown * self.draw.of(&[1, 10, 75, 500]) / 10_000;
            let price = (if up { shown + by } else { shown - by }).clamp(*PRICES.start(), *PRICES.end());
            self.new_price(price, shown);
        }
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
        // In two of three the traders also deposit and redeem.
        let (prices, settles, shares) = (self.found.seed % 2 == 0, self.draw.below(3), self.draw.below(3) > 0);
        for _ in 0..steps {
            if !self.active() { break; }
            if shares && self.draw.below(20) == 0 {
                self.squeezes(prices);
                if self.active() && (settles == 0 || settles == 1 && self.draw.below(6) == 0) { self.settle(); }
                continue;
            }
            if shares && self.draw.below(4) == 0 {
                match self.draw.below(8) {
                    0..=3 => { self.requests(); if self.draw.below(2) == 0 { self.executes(); } }
                    _ => self.executes(),
                }
                continue;
            }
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
                self.world.mark_checked(&self.p);
                let mut ixs = self.refreshes(&[user]);
                ixs.push(self.world.ix_trade(&self.p, user, buys, true, held));
                self.step(&format!("{user} closes {held} at the end"), &[user], &ixs);
            }
            self.liquidates();
        }
        if self.active() { self.settle(); }
        if self.winds && self.active() { self.world.wind_down(&self.p); }
        self.found.ended = self.flat();
        self.found.wound_down = !self.active();
        (self.found.pool_end, self.found.traders_end) = (self.pool, self.traders);
        self.everybody_leaves();
        assert!(self.world.sim.conserves(quote()));
        self.found
    }
}

fn searcher(start: &World, p: Pool, bps: u16, seed: u64) -> Searcher<'static> {
    let mut world = start.clone();
    let mut draw = Draw((seed << 16 | u64::from(bps)).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let people = &PEOPLE[..2 + draw.below(2) as usize];
    // Before anybody trades, everything in Core's vault is behind the shares.
    let paid = i128::from(world.tokens(vault())) * PARTS;
    for user in people { let money = draw.of(&[5, 14, 40, 1_000, 100_000]); world.trader(user, money * USDC); world.share_account(user, world.share_mint(&p)); }
    let found = Found { seed, steps: 0, refused: 0, flat: 0, moved: 0, liquidations: 0, takeovers: 0, crossed: 0, ended: false, marks: (u64::MAX, 0), wound_down: false, best_step: i128::MIN, worst_step: 0,
        pool_low: 0, pool_flat: i128::MAX, pool_moved: i128::MAX, others_flat: i128::MAX, share_steps: 0, deposits: 0, redemptions: 0, checked: 0, full: 0, parts: 0, returned: 0, left: 0, executed: 0, deposit_skips: 0, squeeze_added: 0, squeeze_refused: 0, paid: (0, 0), traders_high: 0, pool_end: 0, traders_end: 0 };
    let mut search = Searcher { world, p, draw, people, shares: Shares::default(), found, pool: 0, traders: 0, since: Interval::default(), bps, all: 0, astray: 0, planted: None, winds: false };
    search.all = paid + search.outside();
    (search.since.base, search.since.total) = (paid, i128::from(search.world.total(&p)));
    assert_eq!(search.base(), paid);
    search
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

/// What the pool gained before does not hide a loss since.
#[test]
#[should_panic(expected = "the pool has 1 parts less than the last time")]
fn an_earlier_gain_hides_no_loss() {
    let (world, p) = World::graduated_at(1_000, 0);
    let mut search = searcher(&world, p, 1_000, 1);
    (search.pool, search.since.pool) = (999_999, 1_000_000);
    search.closes_the_interval("a loss of one part");
}

/// At one price no step gives the traders anything, whoever they are. A step costs the pool at most the fifth of its own
/// fee that goes to the treasury, and from one time without positions to the next it has not lost. No step with shares
/// makes the other shares worth less, and at the end every share is paid out.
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
        println!("[search] {bps} basis points, seeds {first} to {}: {} steps, {} refused, {} times all closed at one price and {} at several, {} liquidations, {} takeovers, {} trades without the pool, {} runs closed at the end",
            first + seeds - 1, count(|f| f.steps), count(|f| f.refused), count(|f| f.flat), count(|f| f.moved), count(|f| f.liquidations), count(|f| f.takeovers),
            count(|f| f.crossed), count(|f| f.ended.into()));
        println!("[search]   marks from {} to {}, {} markets wound down", found.iter().map(|f| f.marks.0).min().unwrap(), found.iter().map(|f| f.marks.1).max().unwrap(),
            count(|f| f.wound_down.into()));
        println!("[search]   {} steps with shares: {} deposits, {} redemptions, {} requests held against the rule; {} runs with every share paid out; {} payments to holders after a close and {} after a wind-down as calculated",
            count(|f| f.share_steps), count(|f| f.deposits), count(|f| f.redemptions), count(|f| f.checked), count(|f| f.left), count(|f| f.paid.0), count(|f| f.paid.1));
        println!("[coverage] squeeze openings: {} taken, {} refused", count(|f| f.squeeze_added), count(|f| f.squeeze_refused));
        assert!(seeds < SEARCH[1] || steps < SEARCH[2] || count(|f| f.squeeze_added) > 0, "{bps} basis points: no squeeze opened against the pool");
        println!("[coverage] redemptions: {} paid in full, {} in part, {} returned", count(|f| f.full), count(|f| f.parts), count(|f| f.returned));
        assert!(seeds < SEARCH[1] || steps < SEARCH[2] || count(|f| f.parts) > 0, "{bps} basis points: no redemption was paid in part");
        println!("[coverage] {} requests executed: {} compared with the rule, {} not compared, all of them deposits",
            count(|f| f.executed), count(|f| f.checked), count(|f| f.deposit_skips));
        assert_eq!(count(|f| f.executed), count(|f| f.checked) + count(|f| f.deposit_skips), "a comparison was skipped without a reason");
        let units = |n: i128| n as f64 / PARTS as f64;
        let least = |of: fn(&Found) -> i128| found.iter().map(|f| (of(f), f.seed)).min().unwrap();
        for (what, (n, seed)) in [("the pool's worst step", least(|f| f.worst_step)), ("the pool's lowest gain at any time", least(|f| f.pool_low)),
            ("the pool's lowest gain between two times without positions, at one price", least(|f| f.pool_flat)),
            ("the same of all who only have shares", least(|f| f.others_flat)), ("the pool's with new prices between", least(|f| f.pool_moved)), ("the pool's lowest gain at the end", least(|f| if f.ended { f.pool_end } else { i128::MAX })),
            ("the traders' smallest loss in a step", least(|f| -f.best_step)), ("the traders' smallest loss at the end", least(|f| -f.traders_end))] {
            println!("[search]   {what}: {:.4} (seed {seed})", units(n));
        }
        assert!(count(|f| f.steps) - count(|f| f.refused) > seeds * steps / 4 && count(|f| f.flat) > 0 && count(|f| f.deposits) > 0 && count(|f| f.redemptions) > 0 && count(|f| f.checked) > 0 && count(|f| f.left) == seeds, "the runs do too little");
    }
}
