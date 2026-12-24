// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A second platform in plain numbers. It starts from what the holders paid on the curve and follows every
// instruction by its own arithmetic: quotes, fees, margins, settlements, liquidations, the end of a market
// and the shares of the pool (shares.rs). It takes from the chain only what a journey itself sets: the
// clock, the round the price account shows and whether a token account can receive. Amounts, prices of
// fills, marks, ratios and shares are never read back; compare.rs holds them against the accounts.

/// Every number of the books. 128 bits hold each product below exactly.
type N = i128;

/// A refusal the books predict: the program and its code.
type Refusal = (&'static str, u32);
fn need(ok: bool, program: &'static str, code: u32) -> Result<(), Refusal> { if ok { Ok(()) } else { Err((program, code)) } }
fn core_needs(ok: bool, code: u32) -> Result<(), Refusal> { need(ok, "Core", code) }

const FLAT: N = 0;
const LONG: N = 1;
const SHORT: N = 2;
fn at_side(side: N) -> usize { usize::from(side == SHORT) }
fn other_side(side: N) -> N { LONG + SHORT - side }

/// Slots after which nobody can trade on a price any more; one more and anybody ends the market.
const FRESH_SLOTS: N = 9_000;
const PRICE_SCALE: N = 10_000;
const UNIT_SCALE: N = 1_000_000 * PRICE_SCALE;
const INITIAL: N = 3_334;
const MAINTENANCE: N = 1_667;
/// A deleveraged side that keeps less than a thousandth of its positions ends the market.
const LEAST_PART: N = 1_000;

fn floor_i(a: N, b: N) -> N { a.div_euclid(b) }
fn ceil_i(a: N, b: N) -> N { -(-a).div_euclid(b) }
fn value_of(quantity: N, mark: N) -> N { ceil_i(quantity * mark, 1_000_000) }
/// 10 basis points of the value, rounded up twice.
fn fee_of(quantity: N, mark: N) -> N { ceil_i(value_of(quantity, mark) * 10, 10_000) }

/// Everything that ever moved the equity of one portfolio.
#[derive(Clone, Default)]
struct Book {
    deposits: N, withdrawals: N,
    /// Price result of settled positions, without the part a bankrupt owner could not pay.
    price: N,
    spread: N, trade_fees: N, liquidation_fees: N,
    /// What the settlement of fees and the returned buffer add to a pool.
    fee_income: N,
    /// Profit that a resolved market could not pay.
    haircut: N,
}
impl Book {
    fn result(&self) -> N { self.price + self.spread - self.trade_fees - self.liquidation_fees - self.haircut }
    fn equity(&self) -> N { self.deposits - self.withdrawals + self.result() + self.fee_income }
}

/// What a user paid and received as a holder of pool shares, and for taking positions over.
#[derive(Clone)]
struct Holding {
    name: &'static str,
    /// A second token account, when the user has one.
    spare: Option<Address>,
    start: N, paid_in: N, returned: N, redeemed: N, from_locked: N, earned: N,
}

/// A position. `entry` is the accumulator of the side at the last settlement.
#[derive(Clone, Copy, Default)]
struct Leg { side: N, raw: N, entry: N, unpaid: N, locked: N, maintenance: N, initial: N, settled: N, after_update: N }
impl Leg {
    fn empty(&self) -> bool { self.side == FLAT && self.raw == 0 && self.unpaid == 0 && self.locked == 0 }
}

#[derive(Clone)]
struct Trading { name: String, free: N, legs: std::collections::BTreeMap<usize, Leg>, book: Book }
impl Trading {
    fn sum(&self, of: impl Fn(&Leg) -> N) -> N { self.legs.values().map(of).sum() }
    fn locked(&self) -> N { self.sum(|l| l.locked) }
    fn own(&self) -> N { self.free + self.locked() }
    fn equity(&self) -> N { self.own() + self.sum(|l| l.unpaid) }
}

/// One market with its pool. `open` counts after a deleveraging, `raw` is the sum of all positions.
#[derive(Clone)]
struct Venue {
    pool: Pool, closed: bool,
    status: N, mark: N, updated: N, ceiling: N, open: [N; 2], raw: [N; 2], sums: [N; 2],
    /// Losses paid in and not yet paid out, and all profit still unpaid.
    proceeds: N, profits: N,
    buffer: N, bad_debt: N, reward: N, ratio: [N; 2],
    quotes: Quotes, shares: Shares,
}
impl Venue {
    /// The part of `raw` that counts for the margin, and the part that can be closed.
    fn effective(&self, side: N, raw: N) -> N { self.part(side, raw, ceil_i) }
    fn closeable(&self, side: N, raw: N) -> N { self.part(side, raw, floor_i) }
    fn part(&self, side: N, raw: N, round: fn(N, N) -> N) -> N {
        if side == FLAT { return 0; }
        let (open, all) = (self.open[at_side(side)], self.raw[at_side(side)]);
        if all == 0 { 0 } else if open >= all { raw } else { round(raw * open, all) }
    }
    fn margin(&self, side: N, raw: N, bps: N) -> N {
        let counts = self.effective(side, raw);
        if side == FLAT || counts == 0 { return 0; }
        // One atom per two million units covers the rounding of a deleveraged side.
        let rounding = if self.open[at_side(side)] >= self.raw[at_side(side)] { 0 } else { (counts - 1) / 2_000_000 + 1 };
        (ceil_i(value_of(counts, self.mark) * bps, 10_000) + rounding).max(10_000)
    }
    /// Unpaid profit of this market counts for a margin.
    fn counts(&self, slot: N) -> bool { self.status == 0 && slot - self.updated <= FRESH_SLOTS }
    fn deleveraged(&self) -> bool { (0..2).any(|s| self.raw[s] > 0 && self.open[s] < self.raw[s]) }
    /// The positions that `quantity` of open interest takes out of a leg of `raw`.
    fn taken(&self, side: N, raw: N, quantity: N) -> Result<N, Refusal> {
        let (open, all, cap) = (self.open[at_side(side)], self.raw[at_side(side)], self.closeable(side, raw));
        core_needs(quantity <= open && quantity <= cap, 103)?;
        Ok(if quantity == cap { raw } else if open == all { quantity.min(raw) } else { raw.min(ceil_i(quantity * all, open).max(1)) })
    }
}

/// The treasury has this much before any market opens.
const TREASURY_STARTS: N = 11;

#[derive(Clone)]
struct Shadow {
    accounts: std::collections::BTreeMap<Address, Trading>,
    venues: Vec<Venue>,
    /// Token accounts by address, of USDC and of shares.
    tokens: std::collections::BTreeMap<Address, (String, N)>,
    people: std::collections::BTreeMap<Address, Holding>,
    /// Addresses whose account has to be gone.
    ended: std::collections::BTreeMap<Address, String>,
    outcome: Option<LpOutcome>,
}

/// What the books may see of the chain while they follow a transaction.
struct Sight<'a> { world: &'a World, depth: u64 }
impl Sight<'_> {
    fn slot(&self) -> N { self.world.now().0.into() }
    /// The round shown: price, confidence and its age in seconds.
    fn round(&self, p: &Pool) -> (N, N, N) {
        let d = self.world.data(p.price());
        (u64_at(&d, 73).into(), u64_at(&d, 81).into(), N::from(self.world.now().1) - N::from(u64_at(&d, 93)))
    }
    /// 11.4: the account can receive tokens of `mint` for `owner`.
    fn receives(&self, account: Address, mint: Address, owner: Address) -> bool {
        let d = self.world.data(account);
        d.len() == 165 && d[108] == 1 && key_at(&d, 0) == mint && key_at(&d, 32) == owner
    }
}

/// How a pool was sold: the purchases that filled its curve, in order.
struct Opening { pool: Pool, target: u64, spends: Vec<(&'static str, u64)>, price: u64, depth: u64, spread: u64, slot: u64 }
impl Opening {
    /// The fill of `World::fill`; the pool opened in the slot of now.
    fn usual(pool: Pool, world: &World) -> Self {
        Self { pool, target: TARGET, spends: vec![("alice", 10_000_000), ("bob", 5_000_003), ("carol", 2 * TARGET)], price: START, depth: 2 * DEPTH, spread: 15, slot: world.now().0 }
    }
}

impl Shadow {
    fn new() -> Self { Self { accounts: Default::default(), venues: vec![], tokens: [(vault(), ("the vault".into(), 0)), (treasury(), ("the treasury".into(), TREASURY_STARTS))].into(), people: Default::default(), ended: Default::default(), outcome: None } }
    fn person(&mut self, name: &'static str) {
        self.people.insert(at(name), Holding { name, spare: None, start: WALLET_QUOTE.into(), paid_in: 0, returned: 0, redeemed: 0, from_locked: 0, earned: 0 });
        self.tokens.insert(quote_of(name), (format!("the wallet of {name}"), WALLET_QUOTE.into()));
    }
    fn account(&mut self, k: Address, name: String) { self.accounts.insert(k, Trading { name, free: 0, legs: Default::default(), book: Book::default() }); }
    fn pay(&mut self, k: Address, by: N) { self.tokens.get_mut(&k).unwrap_or_else(|| panic!("the books have no token account {k}")).1 += by; }
    fn held(&self, k: Address) -> N { self.tokens.get(&k).map_or(0, |(_, v)| *v) }
    fn book(&mut self, k: Address) -> &mut Book { &mut self.accounts.get_mut(&k).unwrap().book }
    fn user_of(&mut self, owner: Address) -> &mut Holding { self.people.get_mut(&owner).expect("a user the books know") }
    fn leg(&self, i: usize, k: Address) -> Option<&Leg> { self.accounts.get(&k)?.legs.get(&i) }
    fn leg_mut(&mut self, i: usize, k: Address) -> &mut Leg { self.accounts.get_mut(&k).unwrap().legs.get_mut(&i).unwrap() }

    /// A pool opens: every number follows from the purchases on its curve and the round it opened at.
    fn opens(&mut self, from: &Opening) {
        let (p, n, mint) = (from.pool, self.venues.len(), from.pool.site.shares(0));
        let mut c = CurveV1::opened(&p.site, opener().pubkey(), from.target, FEE_BPS, 0, 0);
        let mut supply = 0;
        for (user, spend) in &from.spends {
            let bought = c.purchase(*spend).expect("the purchase");
            c.bought(&bought, 0);
            if !self.people.contains_key(&at(user)) { self.person(user); }
            self.pay(quote_of(user), -N::from(bought.net + bought.fee));
            self.user_of(at(user)).paid_in += N::from(bought.net + bought.fee);
            self.tokens.insert(shares_of(user, mint), (format!("the shares of {user} in pool {n}"), bought.minted.into()));
            supply += N::from(bought.minted);
        }
        let (reserve, buffer) = (c.u(crv::RESERVE), c.buffer_due());
        for (k, name, held) in [(p.fee_escrow, "fee escrow", 0), (p.deposit_escrow, "deposit escrow", 0), (p.release_escrow, "release escrow", 0), (p.share_escrow, "share escrow", 0),
                                (p.site.escrow(), "curve escrow", 0), (p.site.fee_escrow(), "curve fee escrow", c.u(crv::FEE_HELD) - buffer)] {
            self.tokens.insert(k, (format!("the {name} of pool {n}"), held.into()));
        }
        self.pay(vault(), N::from(reserve + buffer));
        self.account(p.portfolio, format!("pool {n}"));
        self.accounts.get_mut(&p.portfolio).unwrap().free = reserve.into();
        self.book(p.portfolio).deposits = reserve.into();
        let capacity = Terms { price: from.price, depth: from.depth, reserve, buffer, slot: from.slot, market_id: 0 }.capacity();
        self.venues.push(Venue {
            pool: p, closed: false, status: 0, mark: from.price.into(), updated: from.slot.into(), ceiling: capacity.max_oi.into(), open: [0; 2], raw: [0; 2], sums: [0; 2], proceeds: 0, profits: 0,
            buffer: buffer.into(), bad_debt: 0, reward: 0, ratio: [0; 2],
            quotes: Quotes::new(p.matcher, &capacity, from.price, from.spread), shares: Shares { supply, seed: buffer.into(), risk_base: capacity.risk_base.into(), ..Default::default() },
        });
    }

    /// Follows one transaction. An error names the instruction and the refusal the rules demand.
    fn follow(&mut self, sight: &Sight, ixs: &[Instruction]) -> Result<(), (usize, Refusal)> {
        for (n, ix) in ixs.iter().enumerate() {
            let keys: Vec<Address> = ix.accounts.iter().map(|a| a.pubkey).collect();
            let done = match ix.program_id {
                p if p == core() => self.core(sight, &ix.data, &keys),
                p if p == adapter_program() => self.update(sight, keys[1]),
                p if p == wrapper() => self.shares(sight, &ix.data, &keys),
                p if p == TOKEN => { self.token(&ix.data, &keys); Ok(()) }
                p if p == curve_program() && ix.data[0] == 12 => { self.swept(&keys); Ok(()) }
                // The unit limit, the creation of accounts, the FEED and the Register move none of these numbers.
                _ => Ok(()),
            };
            done.map_err(|refusal| (n, refusal))?;
        }
        Ok(())
    }
    /// SweepV1 of a graduated curve: all that its two escrows hold goes to the treasury.
    fn swept(&mut self, keys: &[Address]) {
        for escrow in [keys[1], keys[2]] {
            let all = self.held(escrow);
            self.pay(escrow, -all);
            self.pay(keys[4], all);
        }
    }
    fn token(&mut self, data: &[u8], keys: &[Address]) {
        match data[0] {
            3 => { let v = N::from(u64_at(data, 1)); self.pay(keys[0], -v); self.pay(keys[1], v); }
            9 => assert_eq!(self.held(keys[0]), 0, "only an empty account closes"),
            op => panic!("the books do not know token instruction {op}"),
        }
    }
    fn venue_of(&self, market: Address) -> usize { self.venues.iter().position(|v| v.pool.market == market).expect("a market the books know") }

    // The mark

    /// The market follows the price by at most 0.75 % per update, half of it one slot after the last one.
    fn update(&mut self, sight: &Sight, market: Address) -> Result<(), Refusal> {
        let i = self.venue_of(market);
        let v = &mut self.venues[i];
        let (price, conf, age) = sight.round(&v.pool);
        need(age <= 60, "Adapter", 300)?;
        need(conf <= floor_i(price * 500, 10_000), "Adapter", 301)?;
        core_needs(v.status == 0, 101)?;
        core_needs(sight.slot() > v.updated, 126)?;
        let old = v.mark;
        if v.open == [0; 2] && v.raw == [0; 2] { v.mark = price; } else {
            let most = floor_i(old * if sight.slot() == v.updated + 1 { 37 } else { 75 }, 10_000);
            v.mark = (old + (price - old).clamp(-most, most)).max(1);
        }
        let moved = (v.mark - old) * PRICE_SCALE;
        for (s, by) in [(0, moved), (1, -moved)] {
            // On a deleveraged side a unit has the part open / raw; a gain is rounded down, a loss up.
            v.sums[s] += if v.raw[s] == 0 || v.open[s] >= v.raw[s] { by } else { floor_i(v.open[s] * by, v.raw[s]) };
        }
        v.updated = sight.slot();
        Ok(())
    }

    // Positions

    /// Pays what a position gained or lost since the last settlement. Returns what its owner cannot pay.
    fn settle(&mut self, i: usize, k: Address, bankrupt: bool, slot: N) -> Result<N, Refusal> {
        core_needs(self.leg(i, k).is_some(), 125)?;
        let (v, a) = (&mut self.venues[i], self.accounts.get_mut(&k).unwrap());
        let l = a.legs.get_mut(&i).unwrap();
        let mut missing = 0;
        if l.side != FLAT && l.raw > 0 {
            let result = floor_i(l.raw * (v.sums[at_side(l.side)] - l.entry), UNIT_SCALE);
            l.entry = v.sums[at_side(l.side)];
            if result >= 0 {
                l.unpaid += result;
                v.profits += result;
                a.book.price += result;
            } else {
                let mut loss = -result;
                let from_profit = loss.min(l.unpaid);
                l.unpaid -= from_profit;
                v.profits -= from_profit;
                loss -= from_profit;
                for purse in [&mut a.free, &mut l.locked] {
                    let part = loss.min(*purse);
                    *purse -= part;
                    v.proceeds += part;
                    loss -= part;
                }
                missing = loss;
                a.book.price += result + missing;
                core_needs(missing == 0 || bankrupt, 107)?;
                let charge = missing.min(v.buffer);
                v.buffer -= charge;
                v.bad_debt += charge;
                v.proceeds += charge;
                if missing > 0 && v.status == 0 && v.buffer == 0 { v.status = 1; }
            }
        }
        // Profit is paid only when the proceeds cover the profit of everybody.
        if l.unpaid > 0 && v.status == 0 && v.proceeds >= v.profits {
            a.free += l.unpaid;
            v.proceeds -= l.unpaid;
            v.profits -= l.unpaid;
            l.unpaid = 0;
        }
        self.secure(i, k, slot);
        Ok(missing)
    }
    /// The margins of a position at the mark, and collateral locked for the maintenance margin.
    fn secure(&mut self, i: usize, k: Address, slot: N) {
        let (v, a) = (&self.venues[i], self.accounts.get_mut(&k).unwrap());
        let l = a.legs.get_mut(&i).unwrap();
        l.maintenance = v.margin(l.side, l.raw, MAINTENANCE);
        l.initial = v.margin(l.side, l.raw, INITIAL);
        let more = (l.maintenance - l.locked).min(a.free);
        l.locked += more;
        a.free -= more;
        l.settled = slot;
        l.after_update = N::from(v.updated == slot);
    }
    fn tidy(&mut self, i: usize, k: Address) { let a = self.accounts.get_mut(&k).unwrap(); if a.legs.get(&i).is_some_and(Leg::empty) { a.legs.remove(&i); } }
    fn enter(&mut self, i: usize, k: Address) { self.accounts.get_mut(&k).unwrap().legs.entry(i).or_default(); }
    fn credit(&mut self, i: usize, k: Address, side: N, raw: N, slot: N) {
        let start = self.venues[i].sums[at_side(side)];
        let l = self.leg_mut(i, k);
        if l.side == FLAT { (l.side, l.entry) = (side, start); }
        l.raw += raw;
        self.secure(i, k, slot);
    }
    fn debit(&mut self, i: usize, k: Address, raw: N, slot: N) {
        let l = self.leg_mut(i, k);
        l.raw -= raw;
        if l.raw == 0 { l.side = FLAT; }
        self.secure(i, k, slot);
    }
    fn fresh(&self, k: Address, slot: N, covered: bool) -> Result<(), Refusal> {
        for l in self.accounts[&k].legs.values().filter(|l| l.side != FLAT) {
            core_needs(l.settled == slot, 122)?;
            core_needs(!covered || l.locked >= l.maintenance, 107)?;
        }
        Ok(())
    }
    /// All collateral of the portfolio covers the initial margin of all its positions.
    fn covered(&self, k: Address, slot: N) -> Result<(), Refusal> {
        self.fresh(k, slot, true)?;
        let a = &self.accounts[&k];
        core_needs(a.own() >= a.sum(|l| l.initial), 107)
    }
    /// For an opening trade in market `i`, unpaid profit in the other markets counts as far as losses paid in there cover it.
    fn covered_to_open(&self, i: usize, k: Address, slot: N) -> Result<(), Refusal> {
        self.fresh(k, slot, true)?;
        let a = &self.accounts[&k];
        let funded = |o: usize, l: &Leg| {
            let v = &self.venues[o];
            if l.unpaid == 0 || v.profits == 0 || !v.counts(slot) { return 0; }
            floor_i(l.unpaid.min(v.profits) * v.proceeds.min(v.profits), v.profits)
        };
        let gains: N = a.legs.iter().filter(|(o, _)| **o != i).map(|(o, l)| funded(*o, l)).sum();
        core_needs(a.own() + gains >= a.sum(|l| l.initial), 107)
    }
    /// The difference between the price of a fill and the mark. Above the mark `up` pays, below it `down`.
    fn spread(&mut self, i: usize, up: Address, down: Address, quantity: N, price: N, bounded: bool) -> Result<(), Refusal> {
        let mark = self.venues[i].mark;
        if price == 0 || price == mark { return Ok(()); }
        core_needs(!bounded || (price - mark).abs() <= floor_i(mark * (INITIAL - MAINTENANCE), 10_000), 130)?;
        let amount = value_of(quantity, (price - mark).abs());
        let (payer, payee) = if price > mark { (up, down) } else { (down, up) };
        core_needs(self.accounts[&payer].free >= amount, 108)?;
        for (k, by) in [(payer, -amount), (payee, amount)] {
            self.accounts.get_mut(&k).unwrap().free += by;
            self.book(k).spread += by;
        }
        Ok(())
    }
    fn fee(&mut self, i: usize, k: Address, quantity: N) -> Result<(), Refusal> {
        let fee = fee_of(quantity, self.venues[i].mark);
        core_needs(self.accounts[&k].free >= fee, 108)?;
        self.accounts.get_mut(&k).unwrap().free -= fee;
        self.book(k).trade_fees += fee;
        self.venues[i].reward += fee;
        Ok(())
    }
    fn on_side(&self, i: usize, k: Address, side: N) -> bool { self.leg(i, k).is_some_and(|l| l.side == side) }
    fn may_take(&self, i: usize, k: Address, side: N) -> Result<(), Refusal> { core_needs(!self.on_side(i, k, other_side(side)), 121) }
    fn prices_fresh(&self, i: usize, slot: N) -> Result<(), Refusal> { core_needs(slot - self.venues[i].updated <= FRESH_SLOTS, 106) }

    /// Both sides open.
    fn opens_both(&mut self, i: usize, long: Address, short: Address, quantity: N, price: N, slot: N) -> Result<(), Refusal> {
        core_needs(self.venues[i].status == 0, 101)?;
        self.prices_fresh(i, slot)?;
        let sides = [(long, LONG), (short, SHORT)];
        for (k, side) in sides { self.enter(i, k); self.may_take(i, k, side)?; }
        for (k, _) in sides { self.settle(i, k, false, slot)?; }
        self.spread(i, long, short, quantity, price, true)?;
        let v = &mut self.venues[i];
        let mut raw = [0; 2];
        for (s, raw) in raw.iter_mut().enumerate() {
            core_needs(v.open[s] + quantity <= v.ceiling, 114)?;
            *raw = if v.raw[s] == 0 || v.open[s] == v.raw[s] { quantity } else {
                core_needs(v.open[s] > 0, 115)?;
                floor_i(quantity * v.raw[s], v.open[s]).max(quantity)
            };
        }
        for (s, raw) in raw.iter().enumerate() { v.open[s] += quantity; v.raw[s] += raw; }
        for (k, side) in sides {
            let have = self.leg(i, k).unwrap().raw;
            core_needs(self.venues[i].closeable(side, have + raw[at_side(side)]) > 0, 103)?;
        }
        for (k, _) in sides { self.fee(i, k, quantity)?; }
        for (k, side) in sides { self.credit(i, k, side, raw[at_side(side)], slot); }
        for (k, _) in sides { self.covered_to_open(i, k, slot)?; }
        Ok(())
    }
    /// Both sides close. A rest of which nothing counts any more goes with them when the other side is out.
    fn closes_both(&mut self, i: usize, long: Address, short: Address, quantity: N, price: N, bounded: bool, slot: N) -> Result<(), Refusal> {
        core_needs(self.venues[i].status < 2, 101)?;
        let sides = [(long, LONG), (short, SHORT)];
        for (k, side) in sides { core_needs(self.on_side(i, k, side), 121)?; }
        for (k, _) in sides { self.settle(i, k, false, slot)?; }
        let mut taken = [0; 2];
        for (k, side) in sides { taken[at_side(side)] = self.venues[i].taken(side, self.leg(i, k).unwrap().raw, quantity)?; }
        let rest = sides.map(|(k, side)| self.leg(i, k).unwrap().raw - taken[at_side(side)]);
        let v = &mut self.venues[i];
        for s in 0..2 { v.open[s] -= quantity; v.raw[s] -= taken[s]; }
        for (n, (_, side)) in sides.into_iter().enumerate() {
            if rest[n] == 0 || v.closeable(side, rest[n]) > 0 { continue; }
            core_needs(rest[1 - n] == 0, 103)?;
            v.raw[at_side(side)] -= rest[n];
            taken[at_side(side)] += rest[n];
        }
        for (k, side) in sides { self.debit(i, k, taken[at_side(side)], slot); }
        self.spread(i, short, long, quantity, price, bounded)?;
        if price != 0 && price != self.venues[i].mark { self.covered(if price > self.venues[i].mark { short } else { long }, slot)?; }
        for (k, _) in sides { self.tidy(i, k); }
        Ok(())
    }
    /// A position of `side` changes its owner; the one who receives it pays the fee.
    fn hands_over(&mut self, i: usize, side: N, from: Address, to: Address, quantity: N, price: N, slot: N) -> Result<(), Refusal> {
        core_needs(self.venues[i].status == 0, 101)?;
        self.prices_fresh(i, slot)?;
        self.enter(i, to);
        core_needs(self.on_side(i, from, side), 121)?;
        self.may_take(i, to, side)?;
        for k in [from, to] { self.settle(i, k, false, slot)?; }
        let have = self.leg(i, from).unwrap().raw;
        let raw = self.venues[i].taken(side, have, quantity)?;
        core_needs(have == raw || self.venues[i].closeable(side, have - raw) > 0, 103)?;
        self.debit(i, from, raw, slot);
        let (up, down) = if side == LONG { (to, from) } else { (from, to) };
        self.spread(i, up, down, quantity, price, true)?;
        self.fee(i, to, quantity)?;
        self.credit(i, to, side, raw, slot);
        self.covered_to_open(i, to, slot)?;
        let mark = self.venues[i].mark;
        if price != 0 && price != mark && (up == from) == (price > mark) { self.covered(from, slot)?; }
        self.tidy(i, from);
        Ok(())
    }
    /// What `k` can close on `side` now.
    fn can_close(&self, i: usize, k: Address, side: N) -> N { self.leg(i, k).filter(|l| l.side == side).map_or(0, |l| self.venues[i].closeable(side, l.raw).min(self.venues[i].open[at_side(side)])) }
    /// Both close what they can, then the one with more hands over, and the rest opens on both sides.
    fn nets(&mut self, i: usize, buyer: Address, seller: Address, quantity: N, price: N, slot: N) -> Result<(), Refusal> {
        let (short, long) = (self.can_close(i, buyer, SHORT), self.can_close(i, seller, LONG));
        let both = quantity.min(short).min(long);
        if both > 0 { self.closes_both(i, seller, buyer, both, price, true, slot)?; }
        let mut rest = quantity - both;
        if rest > 0 && long > both {
            let part = rest.min(long - both);
            self.hands_over(i, LONG, seller, buyer, part, price, slot)?;
            rest -= part;
        } else if rest > 0 && short > both {
            let part = rest.min(short - both);
            self.hands_over(i, SHORT, buyer, seller, part, price, slot)?;
            rest -= part;
        }
        if rest > 0 { self.opens_both(i, buyer, seller, rest, price, slot)?; }
        Ok(())
    }

    // Losses nobody can pay, and the end of a market

    /// A side loses `raw` without a counterparty.
    fn drops(&mut self, i: usize, side: N, raw: N) {
        let (v, s) = (&mut self.venues[i], at_side(side));
        v.open[s] -= if raw == v.raw[s] { v.open[s] } else if v.raw[s] == 0 { 0 } else { floor_i(raw * v.open[s], v.raw[s]) };
        v.raw[s] -= raw;
    }
    fn liquidate(&mut self, i: usize, k: Address, mode: u8, quantity: N, to: Address, taker: Option<Address>, slot: N) -> Result<(), Refusal> {
        core_needs(self.venues[i].status == 0, 101)?;
        self.prices_fresh(i, slot)?;
        let l = *self.leg(i, k).ok_or(("Core", 125))?;
        core_needs(l.side != FLAT && l.raw > 0, 121)?;
        core_needs(self.venues[i].open[at_side(l.side)] > 0, 115)?;
        let missing = self.settle(i, k, mode == 0, slot)?;
        let (a, l) = (&self.accounts[&k], *self.leg(i, k).unwrap());
        let whole = missing > 0 || a.free + l.locked == 0 || quantity == 0 || quantity >= l.raw;
        let raw = if whole { l.raw } else { quantity };
        self.fresh(k, slot, false)?;
        if missing == 0 {
            let soon = |o: usize, l: &Leg| if self.venues[o].counts(slot) { l.unpaid } else { 0 };
            let paid_soon: N = a.legs.iter().map(|(o, l)| soon(*o, l)).sum();
            let alone = a.free + l.locked + l.unpaid;
            core_needs(a.own() + paid_soon < a.sum(|l| l.maintenance) || (mode == 1 && alone < floor_i(l.maintenance, 2)), 116)?;
            // While another position is below its margin, one that covers its own is not taken over.
            let below = |o: usize, l: &Leg| l.side != FLAT && a.free + l.locked + soon(o, l) < l.maintenance;
            core_needs(alone < l.maintenance || !a.legs.iter().any(|(o, l)| below(*o, l)), 116)?;
        }
        core_needs(mode == 1 || missing > 0, 103)?;
        let v = &self.venues[i];
        let fee = floor_i(value_of(v.effective(l.side, raw), v.mark) * 50, 10_000).min(a.free + l.locked);
        let from_free = fee.min(a.free);
        self.accounts.get_mut(&k).unwrap().free -= from_free;
        self.leg_mut(i, k).locked -= fee - from_free;
        self.book(k).liquidation_fees += fee;
        self.pay(vault(), -fee);
        self.pay(to, fee);
        if let Some(user) = self.people.values_mut().find(|u| quote_of(u.name) == to) { user.earned += fee; }
        if !whole {
            let (rest, left) = (l.raw - raw, self.accounts[&k].free + self.leg(i, k).unwrap().locked);
            let v = &self.venues[i];
            core_needs(v.closeable(l.side, rest) > 0 && left > 0 && left + l.unpaid >= v.margin(l.side, rest, MAINTENANCE), 103)?;
        }
        if let Some(taker) = taker {
            self.enter(i, taker);
            self.may_take(i, taker, l.side)?;
            self.settle(i, taker, false, slot)?;
            self.credit(i, taker, l.side, raw, slot);
            self.covered(taker, slot)?;
            self.debit(i, k, raw, slot);
        } else {
            self.deleverages(i, l.side, raw);
            self.debit(i, k, raw, slot);
        }
        self.tidy(i, k);
        Ok(())
    }
    /// The counterparties of a bankrupt position keep their units; fewer of them count.
    fn deleverages(&mut self, i: usize, side: N, raw: N) {
        let s = at_side(side);
        let v = &self.venues[i];
        if v.status == 1 { return self.drops(i, side, raw); }
        let least = v.open[0].min(v.open[1]);
        let part = if v.open[s] == v.raw[s] { raw.min(v.open[s]) } else { v.open[s].min(ceil_i(raw * v.open[s], v.raw[s]).max(1)) };
        let counts = part.min(least);
        let mut left = v.raw;
        left[s] -= raw;
        let too_little = (0..2).any(|n| left[n] > 0 && floor_i(1_000_000_000 * (v.open[n] - counts), left[n]) < 1_000_000_000 / LEAST_PART);
        if (counts == least && left[s] > 0) || (counts < least && too_little) {
            self.venues[i].status = 1;
            return self.drops(i, side, raw);
        }
        let v = &mut self.venues[i];
        v.raw = left;
        for s in 0..2 { v.open[s] -= counts; }
    }
    /// Anybody closes a position of which nothing counts, or any position in a wind-down.
    fn clear(&mut self, i: usize, k: Address, slot: N) -> Result<(), Refusal> {
        let status = self.venues[i].status;
        core_needs(status < 2, 101)?;
        let l = *self.leg(i, k).ok_or(("Core", 125))?;
        core_needs(l.side != FLAT && l.raw > 0, 121)?;
        let missing = self.settle(i, k, true, slot)?;
        if missing > 0 {
            let stale = self.accounts[&k].legs.iter().any(|(o, l)| *o != i && l.side != FLAT && l.settled != slot);
            core_needs(!stale, 122)?;
        }
        if status == 0 {
            let v = &mut self.venues[i];
            core_needs(v.open[at_side(l.side)] == 0 || v.closeable(l.side, l.raw) == 0, 118)?;
            v.raw[at_side(l.side)] -= l.raw;
        } else { self.drops(i, l.side, l.raw); }
        self.debit(i, k, l.raw, slot);
        self.tidy(i, k);
        Ok(())
    }
    /// Nobody has a claim any more: what is left becomes fee income.
    fn sweep(&mut self, i: usize) {
        let v = &mut self.venues[i];
        v.reward += v.proceeds + v.buffer;
        (v.proceeds, v.buffer) = (0, 0);
    }
    fn resolve(&mut self, i: usize) -> Result<(), Refusal> {
        let v = &mut self.venues[i];
        core_needs(v.status == 1, 101)?;
        core_needs(v.open == [0; 2] && v.raw == [0; 2], 118)?;
        v.status = 2;
        v.ratio = [v.proceeds.min(v.profits), v.profits];
        if v.profits == 0 { self.sweep(i); }
        Ok(())
    }
    /// The part of all proceeds that belongs to this profit.
    fn claim(&mut self, i: usize, k: Address) -> Result<(), Refusal> {
        core_needs(self.venues[i].status == 2, 101)?;
        let profit = self.leg(i, k).ok_or(("Core", 125))?.unpaid;
        let v = &mut self.venues[i];
        let pay = if profit == 0 { 0 } else { floor_i(profit * v.ratio[0], v.ratio[1]) };
        v.proceeds -= pay;
        v.profits -= profit;
        let over = v.profits == 0;
        self.leg_mut(i, k).unpaid = 0;
        self.accounts.get_mut(&k).unwrap().free += pay;
        self.book(k).haircut += profit - pay;
        self.tidy(i, k);
        if over { self.sweep(i); }
        Ok(())
    }

    // Instructions of Core

    fn core(&mut self, sight: &Sight, data: &[u8], keys: &[Address]) -> Result<(), Refusal> {
        let (slot, v) = (sight.slot(), |at: usize| N::from(u64_at(data, at)));
        match data[0] {
            5 => { let name = self.people[&keys[2]].name.into(); self.ended.remove(&keys[1]); self.account(keys[1], name); }
            6 => {
                self.pay(keys[3], -v(1));
                self.pay(vault(), v(1));
                self.accounts.get_mut(&keys[1]).unwrap().free += v(1);
                self.book(keys[1]).deposits += v(1);
            }
            7 => {
                self.fresh(keys[1], slot, true)?;
                let a = self.accounts.get_mut(&keys[1]).unwrap();
                core_needs(v(1) <= a.free, 108)?;
                a.free -= v(1);
                core_needs(a.own() >= a.sum(|l| l.initial), 107)?;
                self.book(keys[1]).withdrawals += v(1);
                self.pay(vault(), -v(1));
                self.pay(keys[3], v(1));
            }
            10 => {
                let i = self.venue_of(keys[1]);
                core_needs(self.venues[i].status < 2, 101)?;
                self.settle(i, keys[2], false, slot)?;
                self.tidy(i, keys[2]);
            }
            11 => {
                let (i, long, short) = (self.venue_of(keys[1]), keys[2], keys[4]);
                match data[1] {
                    0 => self.opens_both(i, long, short, v(2), v(10), slot)?,
                    1 => self.closes_both(i, long, short, v(2), v(10), false, slot)?,
                    2 => self.hands_over(i, LONG, long, short, v(2), v(10), slot)?,
                    mode => panic!("direct trade in mode {mode}"),
                }
            }
            12 => self.liquidate(self.venue_of(keys[1]), keys[2], data[1], v(2), keys[3], (data[1] == 1).then(|| keys[7]), slot)?,
            13 => self.clear(self.venue_of(keys[1]), keys[2], slot)?,
            14 => {
                let i = self.venue_of(keys[0]);
                core_needs(self.venues[i].status == 0, 101)?;
                core_needs(slot - self.venues[i].updated > FRESH_SLOTS, 105)?;
                self.venues[i].status = 1;
            }
            16 => self.resolve(self.venue_of(keys[1]))?,
            17 => self.claim(self.venue_of(keys[1]), keys[2])?,
            19 => match self.venues.iter().position(|v| v.pool.market == keys[0]) {
                Some(i) => {
                    let v = &mut self.venues[i];
                    core_needs(v.status == 2 && v.proceeds + v.profits + v.buffer + v.reward == 0, 119)?;
                    v.closed = true;
                }
                None => {
                    let a = &self.accounts[&keys[0]];
                    core_needs(a.free == 0 && a.legs.is_empty(), 119)?;
                    let name = format!("the trading account of {}", a.name);
                    self.accounts.remove(&keys[0]);
                    self.ended.insert(keys[0], name);
                }
            },
            23 => self.fill(sight, data, keys)?,
            op => panic!("the books do not know instruction {op} of Core"),
        }
        Ok(())
    }
    /// A fill against the pool at the price of quotes.rs.
    fn fill(&mut self, sight: &Sight, data: &[u8], keys: &[Address]) -> Result<(), Refusal> {
        let (i, mode, long, slot) = (self.venue_of(keys[6]), data[2], data[3] == 1, sight.slot());
        let (quantity, limit, user, pool) = (N::from(u64_at(data, 4)), N::from(u64_at(data, 12)), keys[1], keys[3]);
        let buys = (mode != 1) == long;
        let (price, filled) = self.quote(sight, i, buys, mode, quantity)?;
        core_needs(filled > 0 && filled <= quantity && if buys { price <= limit } else { price >= limit }, 130)?;
        let (first, second) = if long { (user, pool) } else { (pool, user) };
        match mode {
            0 => self.opens_both(i, first, second, filled, price, slot),
            1 => self.closes_both(i, first, second, filled, price, limit == 0, slot),
            4 => self.nets(i, first, second, filled, price, slot),
            _ => panic!("a fill in mode {mode}"),
        }
    }
}
