// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The books of a run, kept beside the programs: two markets with their pools, three traders and the holders of the first
//! pool. They start from what was paid in and from the trading fee, and every step is worked out from the rules of Core,
//! of the matcher and of the Wrapper. No account is read here, so what the books end with is an expectation of its own.
//!
//! Positions are contracts in millionths, money and prices millionths.

use std::collections::BTreeMap;

use crate::model::{fee, Line};

const ONE: u128 = 1_000_000;
const BPS: u64 = 10_000;
/// Margins of a market: initial and maintenance, and the least margin of a position.
const IM_BPS: u64 = 3_334;
const MM_BPS: u64 = 1_667;
const LEAST_MARGIN: u64 = 10_000;
/// The pool's part of every fee, and how often its initial margin has to stay in it.
const POOL_FEE_BPS: u64 = 8_000;
const MARGINS_KEPT: u64 = 5;
/// The buffer that a curve fills first, in basis points of its reserve; the fee of a purchase; its opening ratio of shares to
/// money; the protocol's part of the fees that the buffer leaves, and the cap of the pot in opening prices: each a fifth.
const BUFFER_BPS: u64 = 80;
const CURVE_FEE_BPS: u64 = 95;
const VIRTUAL_MONEY: u64 = 19;
const VIRTUAL_SHARES: u64 = 4_000;
const FIFTH: u64 = 5;
/// A fifteenth of the pool's money is its first capacity.
const INVENTORY: u128 = 15;

pub const LONG: usize = 0;
pub const SHORT: usize = 1;
/// The purses of the two pools stand behind those of the traders.
pub const TRADERS: usize = 3;

fn down(a: u64, b: u64, c: u64) -> u64 { if c == 0 { 0 } else { u64::try_from(u128::from(a) * u128::from(b) / u128::from(c)).unwrap() } }
fn up(a: u64, b: u64, c: u64) -> u64 { u64::try_from((u128::from(a) * u128::from(b)).div_ceil(u128::from(c))).unwrap() }

/// A position: its side, its units, the mark it was last settled at, the gain it is owed, both margins and the money
/// locked for it.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Leg { pub side: usize, pub units: u64, pub mark: u64, pub unpaid: u64, pub mm: u64, pub im: u64, pub lock: u64 }
impl Leg {
    fn gone(&self) -> bool { self.units == 0 && self.unpaid == 0 && self.lock == 0 }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Purse { pub free: u64, pub legs: [Leg; 2] }
impl Purse {
    pub fn locked(&self) -> u64 { self.legs.iter().map(|l| l.lock).sum() }
    fn im(&self) -> u64 { self.legs.iter().map(|l| l.im).sum() }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Phase { Active, WindsDown, Resolved }

#[derive(Clone, Copy)]
pub struct Market {
    pub mark: u64, pub phase: Phase, pub contracts: [u64; 2], pub units: [u64; 2],
    /// What losers have paid and winners have not got, and all that winners are owed.
    pub cash: u64, pub owed: u64,
    pub buffer: u64, pub rewards: u64, pub carry: u64,
    ratio: (u64, u64), pub line: Line,
}
impl Market {
    fn cut(&self, side: usize) -> bool { self.units[side] > self.contracts[side] }
    fn worth(&self, side: usize, units: u64) -> u64 { if self.cut(side) { down(units, self.contracts[side], self.units[side]) } else { units } }
    /// The margin of `units` on `side` at the rate `bps`.
    fn margin(&self, side: usize, units: u64, bps: u64) -> u64 {
        if units == 0 { return 0; }
        let contracts = if self.cut(side) { up(units, self.contracts[side], self.units[side]) } else { units };
        let extra = if self.cut(side) && contracts > 0 { (contracts - 1) / 2_000_000 + 1 } else { 0 };
        (fee(contracts, self.mark, bps) + extra).max(LEAST_MARGIN)
    }
    fn set_margins(&self, leg: &mut Leg) {
        (leg.mm, leg.im) = (self.margin(leg.side, leg.units, MM_BPS), self.margin(leg.side, leg.units, IM_BPS));
    }
    /// The price difference since the last settlement is booked: a gain is owed, a loss is taken from the unpaid gain and
    /// then from the lock. Returns what is still to be paid of the loss.
    fn settle(&mut self, leg: &mut Leg) -> u64 {
        if leg.units == 0 { return 0; }
        let (rose, move_) = (self.mark >= leg.mark, self.mark.abs_diff(leg.mark));
        leg.mark = self.mark;
        if rose == (leg.side == LONG) {
            let won = down(leg.units, move_, 1_000_000);
            leg.unpaid += won;
            self.owed += won;
            return 0;
        }
        let lost = up(leg.units, move_, 1_000_000);
        let from_gain = lost.min(leg.unpaid);
        let from_lock = (lost - from_gain).min(leg.lock);
        (leg.unpaid, leg.lock) = (leg.unpaid - from_gain, leg.lock - from_lock);
        self.owed -= from_gain;
        self.cash += from_lock;
        lost - from_gain - from_lock
    }
    /// What the market pays now of the gain `unpaid`; `in_part` where it cannot pay all that it owes.
    fn pays(&mut self, unpaid: u64, in_part: bool) -> u64 {
        let paid = match self.phase {
            Phase::Active if self.owed <= self.cash => unpaid,
            Phase::Active if in_part => self.cash.saturating_sub(self.owed - unpaid),
            _ => 0,
        };
        (self.owed, self.cash) = (self.owed - paid, self.cash - paid);
        paid
    }
    /// What is left in a resolved market once no gain is.
    fn hand_on(&mut self) {
        if self.owed == 0 { self.rewards += std::mem::take(&mut self.cash); }
    }
}

/// One holder of the first pool.
#[derive(Clone, Copy, Debug, Default)]
pub struct Holder { pub free: u64, pub asked: u64, pub locked: u64, pub settled: u64, pub owed: u64, pub paid: u64 }

#[derive(Clone)]
pub struct Books {
    bps: u64,
    pub markets: [Market; 2],
    /// Tom, Sue and Vera, then the two pools.
    pub purses: [Purse; 5],
    pub withdrawn: [u64; TRADERS],
    /// Alice, Bob and Carol.
    pub holders: [Holder; 3],
    /// Whose shares are locked, in the order of the lots.
    lots: Vec<usize>,
    /// The treasury's fees in the escrow of each pool, and what it was paid.
    pub treasury: [u64; 2],
    pub treasury_paid: u64,
    /// Of each payment of shares, by the holder who sent the step: their part of the unpaid gain and of the buffer, which
    /// they do not get.
    pub forgone: Vec<(usize, u64, u64)>,
}

impl Books {
    /// Both pools as their graduation leaves them, from the net amounts of the purchases of each curve. `depth` is the depth
    /// risk.
    pub fn graduated(target: u64, mark: u64, depth: u64, bps: u64, purchases: [u64; 3], paid_in: [u64; TRADERS]) -> Self {
        let (mut money, mut shares, mut reserve, mut issued) = (VIRTUAL_MONEY * target, VIRTUAL_SHARES * target, 0, 0);
        // The curve's counters: the buffer, the holders' pot, what the pot could not hold, and the carry of the fifths.
        let (mut buffer, mut pot, mut pool_part, mut carry) = (0, 0, 0, 0);
        let holders = purchases.map(|wanted| {
            let net = wanted.min(target - reserve);
            let minted = down(net, shares, money + net);
            // The buyer pays into the pot what the new shares take part in, and the fee is shared out after that.
            if issued > 0 { pot += up(pot, minted, issued); }
            (money, shares, reserve, issued) = (money + net, shares - minted, reserve + net, issued + minted);
            let fee = up(net, CURVE_FEE_BPS, BPS);
            let filled = fee.min(down(reserve, BUFFER_BPS, BPS) - buffer);
            buffer += filled;
            let shared = fee - filled + carry;
            carry = shared % FIFTH;
            pot += fee - filled - shared / FIFTH;
            let kept = pot.min(down(issued, VIRTUAL_MONEY, VIRTUAL_SHARES * FIFTH));
            pool_part += std::mem::replace(&mut pot, kept) - kept;
            Holder { free: minted, ..Holder::default() }
        });
        assert_eq!(reserve, target, "the curve is full");
        // The handover: pot and pool part join the capital, which stays within the supply; the buffer gets the rest.
        let extra = (pot + pool_part).min(issued - target);
        let (capital, buffer) = (target + extra, buffer + pot + pool_part - extra);
        let base = u64::try_from(u128::from(capital.min(depth)) * ONE / (INVENTORY * u128::from(mark))).unwrap();
        let line = Line { depth, half_spread: 20, skew: 3, slope: 800, max_oi: 2 * base, base };
        let market = Market { mark, phase: Phase::Active, contracts: [0; 2], units: [0; 2], cash: 0, owed: 0, buffer,
            rewards: 0, carry: 0, ratio: (0, 0), line };
        let purse = |free| Purse { free, legs: [Leg::default(); 2] };
        let [tom, sue, vera] = paid_in.map(purse);
        Books { bps, markets: [market; 2], purses: [tom, sue, vera, purse(capital), purse(capital)], withdrawn: [0; 3], holders, lots: vec![],
            treasury: [0; 2], treasury_paid: 0, forgone: vec![] }
    }

    // Core

    /// A new mark. Core counts what it does to one unit, which is the price difference only while no side is cut.
    pub fn moves_to(&mut self, m: usize, mark: u64) {
        let market = &mut self.markets[m];
        assert!(!market.cut(LONG) && !market.cut(SHORT), "a side is cut");
        market.mark = mark;
    }
    /// The portfolio is brought up to date: every position is settled, the free money pays the debts, and what is left
    /// fills the locks.
    pub fn refresh(&mut self, who: usize) {
        let debt = self.settled(who);
        let purse = &mut self.purses[who];
        assert!(debt.iter().sum::<u64>() <= purse.free, "a position is broke");
        for (m, debt) in debt.into_iter().enumerate() {
            purse.free -= debt;
            self.markets[m].cash += debt;
        }
        for leg in &mut purse.legs {
            let more = purse.free.min(leg.mm - leg.lock.min(leg.mm));
            (leg.lock, purse.free) = (leg.lock + more, purse.free - more);
        }
        self.tidy(who);
    }
    /// Settles every position, frees what is above its margin and what the market pays. Returns the debts.
    fn settled(&mut self, who: usize) -> [u64; 2] {
        let purse = &mut self.purses[who];
        std::array::from_fn(|m| {
            let (market, leg) = (&mut self.markets[m], &mut purse.legs[m]);
            let debt = market.settle(leg);
            market.set_margins(leg);
            let lock = leg.lock.min(leg.mm);
            let paid = market.pays(leg.unpaid, true);
            purse.free += leg.lock - lock + paid;
            (leg.lock, leg.unpaid) = (lock, leg.unpaid - paid);
            debt
        })
    }
    fn tidy(&mut self, who: usize) {
        for leg in &mut self.purses[who].legs { if leg.gone() { *leg = Leg::default(); } }
    }
    /// The positions whose loss the free money does not cover are closed. The buffer pays, and the other side gives up as
    /// many contracts. The runs have one such position in a portfolio with no other.
    pub fn liquidate(&mut self, who: usize, m: usize) {
        let debt = self.settled(who)[m];
        let purse = &mut self.purses[who];
        let market = &mut self.markets[m];
        let from_buffer = debt.checked_sub(purse.free).filter(|d| *d > 0).expect("a broke position").min(market.buffer);
        market.cash += purse.free + from_buffer;
        market.buffer -= from_buffer;
        purse.free = 0;
        let (side, units) = (purse.legs[m].side, purse.legs[m].units);
        let closed = market.worth(side, units);
        market.contracts[side] -= closed;
        market.units[side] -= units;
        market.contracts[1 - side] -= closed;
        assert!(market.buffer > 0 && market.contracts[1 - side] * 1_000 >= market.units[1 - side], "the market goes on");
        purse.legs[m] = Leg::default();
    }
    /// The contracts that a position stands for.
    pub fn contracts(&self, who: usize, m: usize) -> u64 {
        let leg = &self.purses[who].legs[m];
        self.markets[m].worth(leg.side, leg.units)
    }
    /// One order of `who` against the pool of `m`: `quantity` contracts, or what the pool takes of them. Returns the
    /// contracts and the distance from the mark in money.
    pub fn trade(&mut self, who: usize, m: usize, buys: bool, quantity: u64) -> (u64, u64) {
        let pool = TRADERS + m;
        let mark = self.markets[m].mark;
        let line = self.markets[m].line;
        let side = if buys { LONG } else { SHORT };
        let held = self.contracts(pool, m);
        let money = self.purses[pool].free + self.purses[pool].locked();
        let less = held > 0 && self.purses[pool].legs[m].side == side;
        let quantity = quantity.min(if less { held } else { line.limit(money, mark).saturating_sub(held) });
        assert!(quantity > 0, "the pool takes nothing");
        let distance = if less { up(mark, line.half_spread, BPS) } else { line.distance(mark, line.knee(money, mark), held, quantity) };
        let cost = up(quantity, distance, 1_000_000);

        // Both losses are booked before the gains, which are paid in full or not at all.
        let mut taken = [who, pool].map(|k| {
            let mut leg = self.purses[k].legs[m];
            let debt = self.markets[m].settle(&mut leg);
            self.markets[m].cash += debt;
            (leg, debt)
        });
        let gains = taken.map(|(leg, _)| leg.unpaid);
        let mut paid = self.markets[m].pays(gains.iter().sum(), false);
        let locks = [who, pool].map(|k| self.purses[k].legs[m].lock);
        // The buyer closes a short, the seller a long, as far as they hold one; the rest is opened.
        let (buyer, seller) = if buys { (0, 1) } else { (1, 0) };
        let holds = |x: usize, side: usize| if taken[x].0.side == side { self.markets[m].worth(side, taken[x].0.units) } else { 0 };
        let off = [(buyer, SHORT), (seller, LONG)].map(|(x, side)| (x, side, holds(x, side).min(quantity), holds(x, side)));
        let before = self.markets[m];
        let mut removed = [(0, 0); 2];
        for (x, side, contracts, all) in off {
            let units = if contracts == all { taken[x].0.units * u64::from(all > 0) } else { up(contracts, before.units[side], before.contracts[side]) };
            removed[side] = (contracts, units);
            taken[x].0.units -= units;
        }
        let mut fees = [0; 2];
        for (x, side) in [(buyer, LONG), (seller, SHORT)] {
            let opened = quantity - off.iter().find(|o| o.0 == x).unwrap().2;
            fees[x] = fee(opened, mark, self.bps);
            let units = if before.cut(side) { down(opened, before.units[side], before.contracts[side]) } else { opened };
            let market = &mut self.markets[m];
            market.contracts[side] = before.contracts[side] - removed[side].0 + opened;
            market.units[side] = before.units[side] - removed[side].1 + units;
            if units > 0 {
                assert!(taken[x].0.units == 0 || taken[x].0.side == side, "nobody is on both sides");
                taken[x].0.side = side;
                taken[x].0.units += units;
            }
        }
        for (x, k) in [who, pool].into_iter().enumerate() {
            let (mut leg, debt) = taken[x];
            let gain = paid.min(gains[x]);
            paid -= gain;
            leg.unpaid -= gain;
            leg.mark = mark;
            // `x` may have opened on another side than before.
            if leg.units > 0 || leg.unpaid > 0 || leg.lock > 0 { self.markets[m].set_margins(&mut leg); }
            let cash = leg.lock + gain;
            leg.lock = locks[x].min(cash).min(leg.mm);
            let purse = &mut self.purses[k];
            purse.free = purse.free - debt + cash - leg.lock;
            let gets = if x == 1 { cost } else { 0 };
            purse.free = (purse.free + gets).checked_sub(fees[x] + if x == 0 { cost } else { 0 }).expect("money for the trade");
            let more = purse.free.min(leg.mm - leg.lock);
            (leg.lock, purse.free) = (leg.lock + more, purse.free - more);
            purse.legs[m] = leg;
            if leg.units == 0 { purse.legs[m].side = LONG; }
            self.markets[m].rewards += fees[x];
            self.tidy(k);
        }
        (quantity, cost)
    }
    /// The trader closes what the pool takes of the position, with the refreshes that a trade has in front.
    pub fn close(&mut self, who: usize, m: usize) -> (u64, u64) {
        for k in [TRADERS + m, who] { self.refresh(k); }
        let quantity = self.contracts(who, m);
        self.trade(who, m, self.purses[who].legs[m].side == SHORT, quantity)
    }
    /// All money that the margin of open positions does not ask for.
    pub fn withdraw(&mut self, who: usize) -> u64 {
        if self.markets.iter().all(|m| m.phase != Phase::Resolved) { self.refresh(who); }
        let purse = &mut self.purses[who];
        let amount = purse.free - purse.im().saturating_sub(purse.locked()).min(purse.free);
        purse.free -= amount;
        self.withdrawn[who] += amount;
        amount
    }

    // The first pool and its holders

    fn pool(&mut self) -> &mut Purse { &mut self.purses[TRADERS] }
    fn equity(&self) -> u64 { self.purses[TRADERS].free + self.purses[TRADERS].locked() }
    fn total(&self) -> u64 { self.holders.iter().map(|h| h.free + h.asked + h.locked).sum() }
    fn locked(&self) -> u64 { self.holders.iter().map(|h| h.locked).sum() }
    fn refresh_pool(&mut self) { if self.markets[0].phase != Phase::Resolved { self.refresh(TRADERS); } }
    /// The rewards of a market: four fifths to its pool, with what the last settlement rounded off, the rest to the treasury.
    pub fn settle_fees(&mut self, m: usize) {
        if m == 0 { self.refresh_pool(); }
        self.split_fees(m);
    }
    fn split_fees(&mut self, m: usize) {
        let market = &mut self.markets[m];
        let rewards = std::mem::take(&mut market.rewards);
        let due = rewards * POOL_FEE_BPS + market.carry;
        market.carry = due % BPS;
        self.purses[TRADERS + m].free += due / BPS;
        self.treasury[m] += rewards - due / BPS;
        if market.phase == Phase::Resolved { self.purses[TRADERS + m].free += std::mem::take(&mut market.buffer); }
    }
    pub fn ask(&mut self, who: usize) { let h = &mut self.holders[who]; h.asked = std::mem::take(&mut h.free); }
    pub fn cancel(&mut self, who: usize) { let h = &mut self.holders[who]; h.free = std::mem::take(&mut h.asked); }
    /// The request is paid from the money that five initial margins leave free; the shares it does not cover are locked.
    pub fn execute(&mut self, who: usize, frozen: bool) -> u64 {
        self.refresh_pool();
        self.split_fees(0);
        let (pool, equity, total) = (self.purses[TRADERS], self.equity(), self.total());
        let (shares, ordinary) = (self.holders[who].asked, total - self.locked());
        let kept = MARGINS_KEPT * pool.im();
        let available = if equity < kept { 0 } else { pool.free.min(equity - kept) };
        let cover = u128::from(shares) * u128::from(available) * u128::from(total) / (u128::from(ordinary) * u128::from(equity));
        let paid = u64::try_from(cover.min(u128::from(shares))).unwrap();
        let pay = down(paid, equity, total);
        let gain = down(paid, equity + pool.legs[0].unpaid, total);
        self.forgone.push((who, gain - pay, down(paid, equity + pool.legs[0].unpaid + self.markets[0].buffer, total) - gain));
        self.pool().free -= pay;
        let h = &mut self.holders[who];
        (h.asked, h.locked) = (0, h.locked + shares - paid);
        if shares > paid { self.lots.push(who); }
        if frozen { h.owed += pay; } else { h.paid += pay; }
        pay
    }
    /// The locked shares get their part of the pool, split in the order of the lots.
    pub fn settle_locked(&mut self, by: usize) -> u64 {
        self.settle_fees(0);
        self.refresh_pool();
        let (all, equity, total) = (self.locked(), self.equity(), self.total());
        let due = down(all, equity, total);
        self.forgone.push((by, 0, down(all, equity + self.markets[0].buffer, total) - due));
        self.pool().free = self.pool().free.checked_sub(due).expect("free money");
        let mut from = 0;
        for who in std::mem::take(&mut self.lots) {
            let h = &mut self.holders[who];
            let shares = std::mem::take(&mut h.locked);
            h.settled += down(due, from + shares, all) - down(due, from, all);
            from += shares;
        }
        due
    }
    pub fn collect(&mut self, who: usize) -> u64 { let h = &mut self.holders[who]; let due = std::mem::take(&mut h.settled); h.paid += due; due }
    pub fn collect_request(&mut self, who: usize) -> u64 { let h = &mut self.holders[who]; let due = std::mem::take(&mut h.owed); h.paid += due; due }
    pub fn claim_fees(&mut self) -> u64 { let due = std::mem::take(&mut self.treasury[0]); self.treasury_paid += due; due }

    // The end of the first market

    pub fn wind_down(&mut self) { self.markets[0].phase = Phase::WindsDown; }
    /// Every position is settled and cleared, the pool's last, and the payout ratio is fixed.
    pub fn resolve(&mut self) {
        for who in 0..=TRADERS {
            if self.purses[who].legs[0].units == 0 { continue; }
            self.refresh(who);
            let (purse, market) = (&mut self.purses[who], &mut self.markets[0]);
            let leg = purse.legs[0];
            market.contracts[leg.side] -= market.worth(leg.side, leg.units);
            market.units[leg.side] -= leg.units;
            purse.free += leg.lock;
            purse.legs[0] = Leg { unpaid: leg.unpaid, ..Leg::default() };
            self.tidy(who);
        }
        let market = &mut self.markets[0];
        assert_eq!((market.contracts, market.units), ([0; 2], [0; 2]));
        market.phase = Phase::Resolved;
        market.ratio = (market.cash.min(market.owed), market.owed);
        market.hand_on();
    }
    pub fn claim(&mut self, who: usize) -> u64 {
        let market = &mut self.markets[0];
        let gain = std::mem::take(&mut self.purses[who].legs[0].unpaid);
        let paid = down(gain, market.ratio.0, market.ratio.1);
        (market.owed, market.cash) = (market.owed - gain, market.cash - paid);
        market.hand_on();
        self.purses[who].free += paid;
        paid
    }
    /// All shares of the holder in the resolved market.
    pub fn redeem(&mut self, who: usize) -> u64 {
        self.split_fees(0);
        let due = down(self.holders[who].free, self.equity(), self.total());
        self.pool().free -= due;
        let h = &mut self.holders[who];
        (h.free, h.paid) = (0, h.paid + due);
        due
    }

    /// What Core's vault holds.
    pub fn vault(&self) -> u64 {
        self.markets.iter().map(|m| m.cash + m.buffer + m.rewards).sum::<u64>() + self.purses.iter().map(|p| p.free + p.locked()).sum::<u64>()
    }
    /// Each holder's shares: held, asked back and locked.
    pub fn shares(&self) -> [(u64, u64, u64); 3] { self.holders.map(|h| (h.free, h.asked, h.locked)) }
    /// What waits for the holders, the traders and the treasury, in the order of a report.
    pub fn waiting(&self, holders: [&str; 3], traders: [&str; TRADERS]) -> Vec<(String, String, u64)> {
        let mut held = BTreeMap::new();
        let mut inside = BTreeMap::new();
        for (m, fees) in ["A", "B"].into_iter().zip(self.treasury) { held.insert((format!("fee escrow {m}"), "held fees".into()), fees); }
        let (equity, total, all) = (self.equity(), self.total(), self.locked());
        for (name, h) in holders.into_iter().zip(self.holders) {
            held.insert(("deposit escrow A".into(), format!("owed payout of {name}")), h.owed);
            held.insert(("release escrow A".into(), format!("lot of {name}")), h.settled);
            inside.insert(("pool A".into(), format!("free shares of {name}")), down(h.free + h.asked, equity, total));
        }
        let (cohort, mut from) = (down(all, equity, total), 0);
        for who in &self.lots {
            let shares = self.holders[*who].locked;
            inside.insert(("pool A".into(), format!("locked shares of {}", holders[*who])), down(cohort, from + shares, all) - down(cohort, from, all));
            from += shares;
        }
        for (name, purse) in traders.into_iter().zip(self.purses) {
            inside.insert((format!("portfolio of {name}"), "free money".into()), purse.free);
            inside.insert((format!("portfolio of {name}"), "locked margin".into()), purse.locked());
        }
        held.into_iter().chain(inside).filter(|(_, n)| *n > 0).map(|((account, part), n): ((String, String), u64)| (account, part, n)).collect()
    }
}
