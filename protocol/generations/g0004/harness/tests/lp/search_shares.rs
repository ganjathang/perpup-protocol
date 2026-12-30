// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The part of the search in which the traders hold shares as well: deposits and redemptions between their trades, some
// executed at once and some later, and everybody's last share at the end. Every redemption that is executed, priced or
// given back, is held against a calculation that sends nothing: what each wallet gets, `Q` and the reserve. What is not
// compared has a named reason, and the search counts both.

/// Who has shares from the curve and never trades.
const HOLDERS: [&str; 3] = ["alice", "bob", "carol"];

/// A fault that a test plants in a run: a request loses the fraction of an atom that the pool carries over, or a holder's
/// last payment comes one atom short, which another holder gets.
#[derive(Clone, Copy, PartialEq)]
enum Planted { Carry, Payment }

/// What each of `shares` is paid, one after the other, from a pool that has ended: `money` atoms and `parts` ten-thousandths of
/// fees that nobody settled, rounded down each time.
fn last_payments(money: u64, parts: u64, shares: &[u64]) -> Vec<u64> {
    let mut pot = u128::from(money) + u128::from(parts / 10_000);
    let mut all: u128 = shares.iter().map(|n| u128::from(*n)).sum();
    shares.iter().map(|n| {
        let pay = pot * u128::from(*n) / all;
        (pot, all) = (pot - pay, all - u128::from(*n));
        u64::try_from(pay).unwrap()
    }).collect()
}
/// The amount in a token account, from its bytes.
fn amount_in(world: &World, account: Address) -> u64 { u64::from_le_bytes(world.data(account)[64..72].try_into().unwrap()) }

/// Requests that are not executed yet.
#[derive(Default)]
struct Shares { requests: Vec<Address>, made: u32 }

/// What the rule gives for a pending redemption, and the pool's money it is computed from.
struct Due { money: Money, pay: u64, shares: u64, kept: u64, waits: bool }

impl Searcher<'_> {
    /// The quote of the pool behind all shares, in `PARTS`: its money at the mark, the buffer and its part of the fees that
    /// wait. A deposit is priced at this.
    fn base(&self) -> i128 { self.standing().pool + i128::from(self.world.u(self.p.market, mkt::BUFFER)) * PARTS }
    /// What everybody has but those behind the shares, in `PARTS`, read without the pool's money: the traders in Core, debts
    /// counted, and in their wallets, what the pool keeps for them, and the treasury's part of all fees.
    fn outside(&self) -> i128 {
        let (w, p) = (&self.world, &self.p);
        let core = self.people.iter().map(|u| w.marked(p, portfolio_of(u))).sum::<i128>();
        let kept = self.people.iter().map(|u| quote_of(u)).chain([p.deposit_escrow]).map(|k| w.tokens(k)).sum::<u64>();
        let treasury = i128::from(w.u(p.market, mkt::REWARD)) * 2_000 - i128::from(w.u(p.key, pol::FEE_CARRY)) + i128::from(w.u(p.key, pol::HELD)) * PARTS;
        (core + i128::from(kept)) * PARTS + treasury
    }
    /// What the traders owe beyond what they have.
    fn debts(&self) -> i128 { self.people.iter().map(|u| -self.world.marked(&self.p, portfolio_of(u)).min(0)).sum() }
    /// At one price, whatever somebody else gets is what the pool gives, to the part.
    fn nothing_goes_astray(&self, at: &str) {
        let astray = self.all - self.outside() - self.base();
        assert_eq!(astray, self.astray, "{at}: the pool and what the others did not get differ");
    }
    /// A step with shares, at one price. A share may be worth less after it only by the rounding of a deposit. That one mints
    /// `floor(amount x T / A)` shares for `ceil(minted x A / T)`, where A is the money behind T shares in whole atoms: the cost
    /// covers A, and the new shares also get a part of the fraction of an atom that the split of the fees carries over, which
    /// is not in A. Every payment is rounded down and gives nobody else less; a request and a collection round nothing.
    fn share_step(&mut self, what: &str, signers: &[&str], ix: Instruction) -> bool {
        let (base, total, own) = (self.base(), self.world.total(&self.p), self.wealth());
        if !self.sends(what, signers, &[ix]) { return false; }
        if self.planted == Some(Planted::Carry) && what.contains("asks for") {
            let (carry, fraction) = (self.world.u(self.p.key, pol::FEE_CARRY), self.base().rem_euclid(PARTS) as u64);
            self.world.patch_u64(self.p.key, pol::FEE_CARRY, carry - carry.min(fraction));
        }
        let (now, left) = (self.base(), self.world.total(&self.p));
        let at = self.at(what);
        self.nothing_goes_astray(&at);
        let (total, left) = (i128::from(total), i128::from(left));
        // What a share lost, times both numbers of shares, and what the fraction explains of it.
        let (lost, fraction) = (base * left - now * total, base.rem_euclid(PARTS) * (left - total).max(0));
        assert!(left == 0 || lost <= fraction, "{at}: {total} shares had {base} parts, {left} have {now}");
        if fraction > 0 { self.since.rounding += (fraction * self.others() - 1) / (total * left) + 1; }
        assert!(self.wealth() - own < PARTS, "{at}: the traders have {} parts more, with their shares", self.wealth() - own);
        self.found.share_steps += 1;
        true
    }
    /// The shares of those who never trade.
    fn others(&self) -> i128 { HOLDERS.iter().map(|u| i128::from(self.world.held(&self.p, u))).sum() }
    /// What the traders have in all, in `PARTS`: money in Core and in their wallets, what the pool keeps for them, and
    /// their shares, asked back ones too, at what a share is worth.
    fn wealth(&self) -> i128 {
        let w = &self.world;
        let wallets: u64 = self.people.iter().map(|u| w.tokens(quote_of(u))).sum();
        let kept = w.tokens(self.p.deposit_escrow);
        let (total, others) = (w.total(&self.p), HOLDERS.iter().map(|u| w.held(&self.p, u)).sum::<u64>());
        let shares = if total == 0 { 0 } else { self.base() * i128::from(total - others) / i128::from(total) };
        self.standing().traders + i128::from(wallets + kept) * PARTS + shares
    }
    /// A new round that shows the mark. After a move the mark may still follow the price that is shown.
    fn shows_the_mark(&mut self) -> bool {
        for _ in 0..60 {
            let (mark, shown) = (self.world.mark(&self.p), self.world.u(self.p.price(), 73));
            self.new_price(mark / 10 * 10, shown);
            if self.world.mark(&self.p) == self.world.u(self.p.price(), 73) { return true; }
        }
        false
    }
    fn requests(&mut self) {
        let user = self.draw.of(self.people);
        let held = self.world.held(&self.p, user);
        if held == 0 || self.draw.below(2) == 0 {
            // From little to many times the pool.
            let amount = self.draw.of(&[1, 1_000, USDC, 40 * USDC + 1, 500 * USDC, 20_000 * USDC]);
            // The loss signed: any, or one that only a pool with little buffer and unpaid gain meets.
            let max_loss = self.draw.of(&[MAX, MAX, amount / 50 + 1, amount / 400 + 1]);
            self.asks_to_deposit(user, amount, max_loss);
        } else {
            let shares = self.draw.of(&[held, held, held / 2, held / 10, 1]).max(1);
            let flags = self.draw.of(&[ACCEPT_ZERO | TAKE_FREE, ACCEPT_ZERO | TAKE_FREE, TAKE_FREE, ACCEPT_ZERO]);
            self.asks_to_redeem(user, shares, flags);
        }
    }
    fn asks_to_deposit(&mut self, user: &'static str, amount: u64, max_loss: u64) {
        self.shares.made += 1;
        let nonce = self.shares.made;
        let ix = self.world.ix_request_deposit(&self.p, &Deposit { nonce, max_loss, ..deposit(user, amount) });
        if self.share_step(&format!("{user} asks for a deposit"), &[user], ix) { self.shares.requests.push(self.p.request(at(user), nonce)); }
    }
    fn asks_to_redeem(&mut self, user: &'static str, shares: u64, flags: u8) {
        self.shares.made += 1;
        let nonce = self.shares.made;
        let ix = self.world.ix_request_redeem(&self.p, &Redemption { nonce, flags, ..redemption(user, shares) });
        if self.share_step(&format!("{user} asks for a redemption"), &[user], ix) { self.shares.requests.push(self.p.request(at(user), nonce)); }
    }
    /// Every request that can end now, the oldest first.
    fn executes_all(&mut self) {
        while !self.shares.requests.is_empty() {
            let left = self.shares.requests.len();
            self.executes();
            if self.shares.requests.len() == left { break; }
        }
    }
    /// The holders from the curve give the traders all but a thousandth of their shares, one share at least: somebody stays
    /// who does not leave before the end. No money moves.
    fn hands_over(&mut self) {
        let (base, total) = (self.base(), self.world.total(&self.p));
        for (holder, user) in HOLDERS.iter().zip(self.people.iter().cycle()) {
            let held = self.world.held(&self.p, holder);
            if held <= (total / 1_000).max(1) { continue; }
            let ix = ix_token_transfer(holder, self.world.shares(&self.p, holder), self.world.shares(&self.p, user), held - (held / 1_000).max(1));
            assert!(self.sends(&format!("{holder} gives {user} shares"), &[holder], &[ix]), "{}", self.at("shares are not handed over"));
        }
        assert_eq!((self.base(), self.world.total(&self.p)), (base, total), "{}", self.at("handing shares over"));
        self.nothing_goes_astray(&self.at("handing shares over"));
    }
    /// The traders hold nearly all of the pool and ask for more than it can pay: they get shares and deposit, one of them
    /// opens against the pool, the price may move, and each asks for all shares with `TAKE_FREE`, some in two requests in a row.
    fn squeezes(&mut self, prices: bool) {
        self.hands_over();
        for user in self.people {
            if self.world.held(&self.p, user) < self.world.total(&self.p) / 4 {
                let amount = self.draw.of(&[500, 2_000, 5_000]) * USDC;
                self.asks_to_deposit(user, amount, MAX);
            }
        }
        self.executes_all();
        // The richest one opens, to some tenths of what the pool takes.
        let user = self.people.iter().copied().max_by_key(|u| self.world.u(portfolio_of(u), pfl::CAPITAL)).unwrap();
        let buys = self.draw.below(2) == 0;
        let tenths = self.draw.of(&[3, 6, 8, 9, 10]);
        for _ in 0..64 {
            if !self.active() { return; }
            let p = &self.p;
            let room = self.world.line(p).limit() * tenths / 10;
            let quantity = self.world.capacity(p).min(room.saturating_sub(self.world.contracts(p, p.portfolio)));
            if quantity == 0 { break; }
            // It adds to the pool, so the mark is checked in this slot.
            self.world.mark_checked(&self.p);
            let mut ixs = self.refreshes(&[user]);
            ixs.push(self.world.ix_trade(&self.p, user, buys, false, quantity));
            if !self.step(&format!("{user} {} {quantity}", if buys { "buys" } else { "sells" }), &[user], &ixs) {
                self.found.squeeze_refused += 1;
                break;
            }
            self.found.squeeze_added += 1;
        }
        if prices && self.draw.below(2) == 0 {
            self.moves();
            self.liquidates();
            self.takes();
        }
        for user in self.people {
            let held = self.world.held(&self.p, user);
            if held == 0 || !self.active() { continue; }
            if held > 1 && self.draw.below(2) == 0 {
                self.asks_to_redeem(user, held / 2, TAKE_FREE);
                self.asks_to_redeem(user, held - held / 2, TAKE_FREE);
            } else {
                self.asks_to_redeem(user, held, TAKE_FREE);
            }
        }
        self.executes_all();
    }
    /// The rule's answer for `request` if it is executed now, or why there is none to compare.
    fn due(&self, request: Address) -> Result<Due, &'static str> {
        let d = self.world.data(request);
        if d[req::KIND] == 0 { return Err("a deposit"); }
        let (now, made) = (self.world.now().0, u64_at(&d, 160));
        let [shares, min_out, max_forfeit] = [144, 152, 200].map(|at| u64_at(&d, at));
        // Outside a running market and after the pricing window everything comes back.
        if !self.active() || now - made >= 1_500 {
            return Ok(Due { money: self.world.money(&self.p), pay: 0, shares, kept: shares, waits: false });
        }
        let money = self.world.expected_money(&self.p).ok_or("Core does not refresh the pool")?;
        let total = self.world.total(&self.p);
        let flags = d[req::FLAGS];
        let (pay, kept) = redeemed(money, total, shares);
        // In full or nothing, the limits are those of all shares, also while not all are free.
        let partial = flags & TAKE_FREE == 0 && kept != 0;
        let (pay, kept) = if partial {
            let gross = part(shares, money.worth(), total);
            let fee = if shares == total { 0 } else { u64::try_from((u128::from(gross) * EXIT_FEE_BPS).div_ceil(10_000)).unwrap() };
            (gross - fee, 0)
        } else { (pay, kept) };
        let burned = shares - kept;
        let gross = part(burned, money.equity(), total);
        let forfeit = part(burned, money.equity() + money.profit, total) - gross;
        let returned = burned == 0
            || money.equity() > 0 && money.worth() == 0
            || u128::from(pay) * u128::from(shares) < u128::from(min_out) * u128::from(burned)
            || pay == 0 && flags & ACCEPT_ZERO == 0
            || u128::from(forfeit) * u128::from(shares) > u128::from(max_forfeit) * u128::from(burned);
        if partial && !returned { return Ok(Due { money, pay: 0, shares, kept: shares, waits: true }); }
        let (pay, kept) = if returned { (0, shares) } else { (pay, kept) };
        assert!(pay <= money.available(), "{}: {pay} of {money:?}", self.at("more than what is free"));
        assert!(pay == 0 || money.equity() - pay >= money.reserve(), "{}: {pay} of {money:?}", self.at("the reserve goes"));
        Ok(Due { money, pay, shares, kept, waits: false })
    }
    /// The oldest request ends, priced or given back.
    fn executes(&mut self) {
        if self.shares.requests.is_empty() || self.active() && !self.shows_the_mark() { return; }
        let request = self.shares.requests[0];
        // The source may show another price than the mark in the slot of the execution.
        if self.active() {
            let (mark, percent) = (self.world.mark(&self.p), self.draw.of(&[100, 100, 90, 98, 101, 120]));
            self.world.looks_at(&self.p, (mark * percent / 100).max(1));
        }
        let d = self.world.data(request);
        let user = *self.people.iter().find(|u| at(u) == key_at(&d, req::USER)).unwrap();
        let number = u32::from_le_bytes(d[req::NONCE..req::NONCE + 4].try_into().unwrap());
        let supply = self.world.total(&self.p);
        let due = self.due(request);
        let (cash, held) = (self.world.tokens(quote_of(user)), self.world.held(&self.p, user));
        let what = format!("the request {number} of {user}");
        // A waiting request is refused to others; its holder gets the shares back.
        let waits = matches!(&due, Ok(due) if due.waits);
        if waits {
            let ix = self.world.ix_execute(&self.p, request);
            assert!(!self.sends(&what, &[], &[ix]), "{}", self.at("a waiting request ends for another"));
        }
        let ix = if waits { self.world.ix_execute_by(&self.p, user, request) } else { self.world.ix_execute(&self.p, request) };
        let signer = [user];
        if !self.share_step(&what, if waits { &signer } else { &[] }, ix) { return; }
        self.shares.requests.remove(0);
        self.found.executed += 1;
        match due {
        Err(why) => {
            // An execution that went through has no other reason to be left out than being a deposit.
            assert_eq!(why, "a deposit", "{}", self.at("not compared"));
            self.found.deposit_skips += 1;
            self.within_the_signed_loss(&d, user, cash, self.world.held(&self.p, user) - held, supply);
        }
        Ok(due) => {
            let got = (self.world.tokens(quote_of(user)) - cash, self.world.held(&self.p, user) - held);
            assert_eq!(got, (due.pay, due.kept), "{}: {:?}", self.at("the wallet gets what the rule says"), due.money);
            assert_eq!(supply - self.world.total(&self.p), due.shares - due.kept, "{}", self.at("the shares that end"));
            let after = self.world.money(&self.p);
            assert!(due.pay == 0 || after.equity() >= after.reserve(), "{}: {after:?}", self.at("the reserve stays"));
            self.found.checked += 1;
            match due.kept {
                0 => self.found.full += 1,
                kept if kept == due.shares => self.found.returned += 1,
                _ => self.found.parts += 1,
            }
        }
        }
        match self.world.total(&self.p).cmp(&supply) {
            std::cmp::Ordering::Greater => self.found.deposits += 1,
            std::cmp::Ordering::Less => self.found.redemptions += 1,
            std::cmp::Ordering::Equal => {}
        }
    }
    /// A deposit that was taken loses no more on leaving at once than it signed, at the pool's money after it.
    fn within_the_signed_loss(&self, request: &[u8], user: &str, cash: u64, minted: u64, supply: u64) {
        if minted == 0 { return; }
        let cost = u64_at(request, 144) - (self.world.tokens(quote_of(user)) - cash);
        let m = self.world.money(&self.p);
        let loss = lost_on_leaving(supply, Money { free: m.free - cost, ..m }, minted, cost);
        assert!(loss <= u64_at(request, 200), "{}: {loss} of {}", self.at("more than the signed loss"), u64_at(request, 200));
    }
    /// The market ends, however the run left it, and everybody takes the last share out.
    fn everybody_leaves(&mut self) {
        while self.active() && !self.shares.requests.is_empty() {
            let left = self.shares.requests.len();
            self.executes();
            if self.shares.requests.len() == left { break; }
        }
        if self.active() { self.world.wind_down(&self.p); }
        // Whoever owes more than they have is liquidated, the others are cleared.
        let all: Vec<Address> = self.people.iter().map(|u| portfolio_of(u)).chain([self.p.portfolio]).collect();
        for k in &all {
            if self.world.position(&self.p, *k).is_none_or(|l| l.side == 0) { continue; }
            if self.world.marked(&self.p, *k) < 0 {
                self.world.must(&[core_ix(vec![12], vec![r(dex()), w(*k), w(self.p.market)])], &[]);
                continue;
            }
            self.world.must(&[self.world.ix_refresh(&self.p, *k)], &[]);
            self.world.must(&[core_ix(vec![13], vec![w(self.p.market), w(*k)])], &[]);
        }
        self.world.must(&[core_ix(vec![16], vec![w(self.p.market)])], &[]);
        for k in all { self.world.claim(&self.p, k); }
        // Every position is paid: what was rounded off is behind the shares again, and a debt without cover is no gain.
        self.astray = 0;
        self.nothing_goes_astray(&self.at("the end of the market"));
        while !self.shares.requests.is_empty() {
            let left = self.shares.requests.len();
            self.executes();
            assert!(self.shares.requests.len() < left, "{}", self.at("a request does not end"));
        }
        self.pays_the_last_shares();
        let (w, p) = (&self.world, &self.p);
        let left = [w.total(p), w.capital(p), w.u(p.market, mkt::BUFFER), w.u(p.market, mkt::REWARD), w.tokens(p.deposit_escrow), w.tokens(p.share_escrow)];
        assert_eq!(left, [0; 6], "{}", self.at("shares, capital, buffer, fees and escrows at the end"));
        self.found.left += 1;
    }
    /// Everybody's last shares, the traders' first. Each wallet gets what `last_payments` makes of the money that is there, and
    /// that is all that the others did not get.
    fn pays_the_last_shares(&mut self) {
        let mut leave = vec![];
        for user in self.people.iter().chain(&HOLDERS) {
            if self.world.sim.get_account(&self.world.shares(&self.p, user)).is_none() { continue; }
            let shares = amount_in(&self.world, self.world.shares(&self.p, user));
            if shares > 0 { leave.push((*user, shares)); }
        }
        let (pool, market) = (self.world.data(self.p.portfolio), self.world.data(self.p.market));
        let money = u64_at(&pool, pfl::CAPITAL) + u64_at(&pool, pfl::LOCKED) + u64_at(&market, mkt::BUFFER);
        let parts = u64_at(&market, mkt::REWARD) * 8_000 + self.world.u(self.p.key, pol::FEE_CARRY);
        assert_eq!(i128::from(money) * PARTS + i128::from(parts), self.all - self.outside(), "{}", self.at("the money for the last shares"));
        let due = last_payments(money, parts, &leave.iter().map(|(_, n)| *n).collect::<Vec<_>>());
        let had: Vec<u64> = leave.iter().map(|(u, _)| amount_in(&self.world, quote_of(u))).collect();
        for (user, shares) in &leave {
            let ix = self.world.ix_redeem_resolved(&self.p, user, *shares);
            if HOLDERS.contains(user) {
                // The holders' wallets are not among the traders', so this only sends.
                assert!(self.sends(&format!("{user} leaves"), &[user], &[ix]), "{}", self.at("a share is not paid"));
            } else {
                assert!(self.share_step(&format!("{user} leaves"), &[user], ix), "{}", self.at("a share is not paid"));
            }
        }
        if self.planted == Some(Planted::Payment) {
            self.world.must(&[ix_token_transfer("alice", quote_of("alice"), quote_of("bob"), 1)], &[&wallet("alice")]);
        }
        for (((user, shares), due), had) in leave.iter().zip(due).zip(had) {
            let got = amount_in(&self.world, quote_of(user)) - had;
            assert_eq!(got, due, "{}: {user} is paid for {shares} shares", self.at("the last shares"));
            if HOLDERS.contains(user) { if self.found.wound_down { self.found.paid.1 += 1; } else { self.found.paid.0 += 1; } }
        }
    }
}

/// The panic of the search is what its check of the other shares says.
#[track_caller]
fn caught_by_search(name: &str, error: &(dyn std::any::Any + Send)) {
    let text = error.downcast_ref::<String>().expect("a message");
    assert!(text.contains(" shares had ") && text.contains(" parts, "), "{name}: {text}");
    caught(name);
}

#[test]
fn the_search_sees_a_deposit_that_costs_the_others() {
    let deposits = |replaced: &[(&str, &str)]| {
        let (world, p) = World::graduated_with(replaced);
        let mut search = searcher(&world, p, 10, 1);
        search.world.share_account("tom", search.world.share_mint(&p));
        let ix = search.world.ix_request_deposit(&p, &deposit("tom", 100 * USDC));
        assert!(search.share_step("a deposit", &["tom"], ix));
        search.shares.requests.push(p.request(at("tom"), 101));
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { search.executes(); search.found.deposits }))
    };
    assert_eq!(deposits(&[]).expect("the built Wrapper"), 1);
    for fault in ["lp_buffer", "lp_rounding"] {
        let error = deposits(&[("WRAPPER", &changed_build(fault))]).expect_err("the search took it");
        caught_by_search(fault, error.as_ref());
    }
}

/// Runs that stop at the planted fault and at nothing else: with the same seeds the search passes.
#[test]
fn a_planted_fault_stops_the_search() {
    let (world, p) = World::graduated_at(10, 0);
    let stops = |seed: u64, winds: bool, planted: Option<Planted>| {
        let mut search = searcher(&world, p, 10, seed);
        (search.planted, search.winds) = (planted, winds);
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| search.run(60)))
            .map_err(|e| e.downcast_ref::<String>().expect("a message").clone())
    };
    // One run is closed by its traders, the market of the other winds down.
    for (seed, wound_down) in [(2, false), (444, true)] {
        assert_eq!(stops(seed, wound_down, None).expect("no fault is planted").wound_down, wound_down);
        let error = stops(seed, wound_down, Some(Planted::Carry)).expect_err("the lost fraction");
        assert!(error.contains(" asks for ") && error.contains(" shares had "), "{error}");
        let error = stops(seed, wound_down, Some(Planted::Payment)).expect_err("the short payment");
        assert!(error.contains(": alice is paid for "), "{error}");
    }
}

/// Two traders open against each other through the pool, and close after the price has risen many times: the fee of the
/// close is on a value that much higher. Both sides of the price move cancel out. The traders pay everything that
/// anybody gets: the treasury a fifth of all fees, the pool the rest.
#[test]
fn a_rise_between_opening_and_closing_pays_no_trader() {
    const LOW: u64 = 4_990_000;
    for rise in [8, 10, 20] {
        let (mut world, p) = World::graduated_at(1_000, 0);
        world.mark_to(&p, LOW);
        let mut search = searcher(&world, p, 1_000, 1);
        for user in ["tom", "uma"] {
            let ix = ix_collateral(user, portfolio_of(user), 1_000_000 * USDC);
            search.world.must(&[ix], &[&wallet(user)]);
        }
        search.people = &["tom", "uma"];
        let quantity = search.world.capacity(&p);
        // Each trade is counted by itself, so that what the new prices change is left out.
        let (mut traders, mut pool, mut fees) = (0, 0, 0);
        let mut trade = |search: &mut Searcher, user: &'static str, buys: bool, closes: bool, quantity: u64| {
            search.world.mark_checked(&p);
            let before = search.standing();
            let mut ixs = search.refreshes(&[user]);
            ixs.push(search.world.ix_trade(&p, user, buys, closes, quantity));
            assert!(search.sends("a trade", &[user], &ixs), "{rise}");
            let after = search.standing();
            assert!(after.traders < before.traders, "{rise}: every trade costs the trader");
            (traders, pool, fees) = (traders + after.traders - before.traders, pool + after.pool - before.pool, fees + after.fees - before.fees);
        };
        trade(&mut search, "tom", true, false, quantity);
        trade(&mut search, "uma", false, false, quantity);
        search.world.mark_to(&p, rise * LOW);
        // The pool has room for less at the higher price, so they close in pieces.
        while search.world.contracts(&p, portfolio_of("tom")) > 0 {
            let line = search.world.line(&p);
            let room = (2 * line.capacity(search.world.pool_equity(&p), rise * LOW)).min(line.limit());
            let piece = room.min(search.world.contracts(&p, portfolio_of("tom")));
            trade(&mut search, "tom", false, true, piece);
            trade(&mut search, "uma", true, true, piece);
        }
        assert!(search.flat() && fees > 0);
        let treasury = i128::from(fees) * 2_000;
        assert_eq!(traders + pool + treasury, 0, "{rise}: nothing else is paid and nothing is lost");
        search.world.settles(&p);
        assert_eq!(i128::from(search.world.u(p.key, pol::HELD)) * PARTS - i128::from(search.world.u(p.key, pol::FEE_CARRY)), treasury, "{rise}");
        search.everybody_leaves();
        assert!(search.world.sim.conserves(quote()));
    }
}
