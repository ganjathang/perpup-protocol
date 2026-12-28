// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The part of the search in which the traders hold shares as well: deposits and redemptions between their trades, some
// executed at once and some later, and everybody's last share at the end. Every redemption that is executed, priced or
// given back, is held against a calculation that sends nothing: what each wallet gets, `Q` and the reserve. What is not
// compared has a named reason, and the search counts both.

/// Who has shares from the curve and never trades.
const HOLDERS: [&str; 3] = ["alice", "bob", "carol"];

/// Requests that are not executed yet.
#[derive(Default)]
struct Shares { requests: Vec<Address>, made: u32 }

/// What the rule gives for a pending redemption, and the pool's money it is computed from.
struct Due { money: Money, pay: u64, shares: u64, kept: u64 }

impl Searcher<'_> {
    /// The quote of the pool behind all shares, in `PARTS`: its money at the mark, the buffer and its part of the fees that
    /// wait. A deposit is priced at this.
    fn base(&self) -> i128 { self.standing().pool + i128::from(self.world.u(self.p.market, mkt::BUFFER)) * PARTS }
    /// A step with shares, at one price. No other share may be worth less after it. The program counts in
    /// atoms: a part of an atom that the split of the fees carries over is not in its price.
    fn share_step(&mut self, what: &str, signers: &[&str], ix: Instruction) -> bool {
        let (base, total, own) = (self.base(), self.world.total(&self.p), self.wealth());
        if !self.sends(what, signers, &[ix]) { return false; }
        let (now, left) = (self.base(), self.world.total(&self.p));
        let at = self.at(what);
        let (atoms, atoms_now) = (base.div_euclid(PARTS), now.div_euclid(PARTS));
        assert!(left == 0 || atoms_now * i128::from(total) >= atoms * i128::from(left), "{at}: {total} shares had {base} parts, {left} have {now}");
        assert!(self.wealth() - own < PARTS, "{at}: the traders have {} parts more, with their shares", self.wealth() - own);
        self.found.share_steps += 1;
        self.since.share_steps += 1;
        true
    }
    /// What the shares of those who never trade are worth, in `PARTS`.
    fn others(&self) -> i128 {
        let (total, held) = (self.world.total(&self.p), HOLDERS.iter().map(|u| self.world.held(&self.p, u)).sum::<u64>());
        self.base() * i128::from(held) / i128::from(total)
    }
    /// What the traders have in all, in `PARTS`: money in Core and in their wallets, what the pool keeps for them, and
    /// their shares, locked and asked back ones too, at what a share is worth.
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
        self.shares.made += 1;
        let nonce = self.shares.made;
        let held = self.world.held(&self.p, user);
        let deposits = held == 0 || self.draw.below(2) == 0;
        let ix = if deposits {
            // From little to many times the pool.
            let amount = self.draw.of(&[1, 1_000, USDC, 40 * USDC + 1, 500 * USDC, 20_000 * USDC]);
            self.world.ix_request_deposit(&self.p, &Deposit { nonce, ..deposit(user, amount) })
        } else {
            let shares = self.draw.of(&[held, held, held / 2, held / 10, 1]).max(1);
            let flags = self.draw.of(&[ACCEPT_ZERO | TAKE_FREE, ACCEPT_ZERO | TAKE_FREE, TAKE_FREE, ACCEPT_ZERO]);
            self.world.ix_request_redeem(&self.p, &Redemption { nonce, flags, ..redemption(user, shares) })
        };
        if self.share_step(&format!("{user} asks for {}", if deposits { "a deposit" } else { "a redemption" }), &[user], ix) {
            self.shares.requests.push(self.p.request(at(user), nonce));
        }
    }
    /// The rule's answer for `request` if it is executed now, or why there is none to compare.
    fn due(&self, request: Address) -> Result<Due, &'static str> {
        let d = self.world.data(request);
        if d[req::KIND] == 0 { return Err("a deposit"); }
        let (now, made) = (self.world.now().0, u64_at(&d, 160));
        let [shares, min_out, max_forfeit] = [144, 152, 200].map(|at| u64_at(&d, at));
        // Outside a running market and after the pricing window everything comes back.
        if !self.active() || now - made >= 1_500 {
            return Ok(Due { money: self.world.money(&self.p), pay: 0, shares, kept: shares });
        }
        let money = self.world.expected_money(&self.p).ok_or("Core does not refresh the pool")?;
        let total = self.world.total(&self.p);
        let flags = d[req::FLAGS];
        let (pay, kept) = redeemed(money, total, shares);
        let burned = shares - kept;
        let gross = part(burned, money.equity(), total);
        let forfeit = part(burned, money.equity() + money.profit, total) - gross;
        let returned = burned == 0
            || u128::from(pay) * u128::from(shares) < u128::from(min_out) * u128::from(burned)
            || pay == 0 && flags & ACCEPT_ZERO == 0
            || u128::from(forfeit) * u128::from(shares) > u128::from(max_forfeit) * u128::from(burned)
            || kept != 0 && flags & TAKE_FREE == 0;
        let (pay, kept) = if returned { (0, shares) } else { (pay, kept) };
        assert!(pay <= money.available(), "{}: {pay} of {money:?}", self.at("more than what is free"));
        assert!(pay == 0 || money.equity() - pay >= money.reserve(), "{}: {pay} of {money:?}", self.at("the reserve goes"));
        Ok(Due { money, pay, shares, kept })
    }
    /// The oldest request ends, priced or given back.
    fn executes(&mut self) {
        if self.shares.requests.is_empty() || self.active() && !self.shows_the_mark() { return; }
        let request = self.shares.requests[0];
        let d = self.world.data(request);
        let user = *self.people.iter().find(|u| at(u) == key_at(&d, req::USER)).unwrap();
        let number = u32::from_le_bytes(d[req::NONCE..req::NONCE + 4].try_into().unwrap());
        let supply = self.world.total(&self.p);
        let due = self.due(request);
        let (cash, held) = (self.world.tokens(quote_of(user)), self.world.held(&self.p, user));
        let ix = self.world.ix_execute(&self.p, request);
        if !self.share_step(&format!("the request {number} of {user}"), &[], ix) { return; }
        self.shares.requests.remove(0);
        self.found.executed += 1;
        match due {
        Err(why) => {
            // An execution that went through has no other reason to be left out than being a deposit.
            assert_eq!(why, "a deposit", "{}", self.at("not compared"));
            self.found.deposit_skips += 1;
        }
        Ok(due) => {
            let got = (self.world.tokens(quote_of(user)) - cash, self.world.held(&self.p, user) - held);
            assert_eq!(got, (due.pay, due.kept), "{}: {:?}", self.at("the wallet gets what the rule says"), due.money);
            assert_eq!(supply - self.world.total(&self.p), due.shares - due.kept, "{}", self.at("the shares that end"));
            let after = self.world.money(&self.p);
            assert!(due.pay == 0 || after.equity() >= after.reserve(), "{}: {after:?}", self.at("the reserve stays"));
            self.found.checked += 1;
            if due.kept > 0 && due.kept < due.shares { self.found.parts += 1; }
        }
        }
        match self.world.total(&self.p).cmp(&supply) {
            std::cmp::Ordering::Greater => self.found.deposits += 1,
            std::cmp::Ordering::Less => self.found.redemptions += 1,
            std::cmp::Ordering::Equal => {}
        }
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
        while !self.shares.requests.is_empty() {
            let left = self.shares.requests.len();
            self.executes();
            assert!(self.shares.requests.len() < left, "{}", self.at("a request does not end"));
        }
        for user in self.people.iter().chain(&HOLDERS) {
            if self.world.sim.get_account(&self.world.shares(&self.p, user)).is_none() || self.world.held(&self.p, user) == 0 { continue; }
            let ix = self.world.ix_redeem_resolved(&self.p, user, self.world.held(&self.p, user));
            assert!(self.share_step(&format!("{user} leaves"), &[user], ix), "{}", self.at("a share is not paid"));
        }
        let (w, p) = (&self.world, &self.p);
        let left = [w.total(p), w.capital(p), w.u(p.market, mkt::BUFFER), w.u(p.market, mkt::REWARD), w.tokens(p.deposit_escrow), w.tokens(p.share_escrow)];
        assert_eq!(left, [0; 6], "{}", self.at("shares, capital, buffer, fees and escrows at the end"));
        self.found.left += 1;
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
            let room = search.world.line(&p).limit(search.world.pool_equity(&p), rise * LOW);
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
