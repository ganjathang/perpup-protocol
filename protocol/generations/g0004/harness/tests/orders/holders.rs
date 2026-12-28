// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The steps of the pool's holders, and those that end a market.

impl Run {
    /// Anyone refreshes a trader's portfolio, which books the loss.
    fn refresh(&mut self, by: &'static str, user: &'static str) {
        self.round();
        let ix = self.ix_refresh_all(user);
        self.must(by, &[ix]);
        self.books.refresh(trader(user));
        self.agrees();
        self.note(by, "refresh a trader", 0, 0);
    }

    // Pool holders

    /// The pool's four fifths of the fees that wait in the market.
    fn pool_fees(&self, p: &Pool) -> u64 {
        let due = u128::from(self.world.u(p.market, mkt::REWARD)) * 8_000 + u128::from(self.world.u(p.key, pol::FEE_CARRY));
        u64::try_from(due / 10_000).unwrap()
    }
    /// The treasury's part of the fees that wait, which whoever settles them sends to the escrow.
    fn treasury_fees(&self) -> u64 { self.world.u(self.p.market, mkt::REWARD) - self.pool_fees(&self.p) }
    /// All shares of the holder.
    fn ask(&mut self, user: &'static str) {
        self.round();
        let all = redemption(user, self.world.held(&self.p, user));
        assert!(all.shares > 0);
        let ix = self.world.ix_request_redeem(&self.p, &all);
        self.must(user, &[ix]);
        self.books.ask(holder(user));
        self.agrees();
        self.note(user, "request to redeem", 0, 0);
    }
    fn ix_execution(&self, user: &str) -> Vec<Instruction> {
        let p = self.p;
        self.settled(&p, Self::paid_by(user, self.world.ix_execute(&p, p.request(at(user), NONCE))))
    }
    /// The holder executes the own request. What is paid, locked and not paid follows from the pool as it stands after
    /// its refresh.
    #[track_caller]
    fn execute(&mut self, user: &'static str) {
        self.round();
        let p = self.p;
        if self.world.position(&p, p.portfolio).is_some() {
            let refresh = self.world.ix_refresh(&p, p.portfolio);
            self.must(user, &[refresh]);
        }
        let request = p.request(at(user), NONCE);
        let shares = self.world.u(request, 144);
        let (mut m, total, locked) = (self.world.money(&p), self.world.total(&p), self.world.u(p.key, pol::LOCKED));
        // The execution settles the market's fees first.
        m.free += self.pool_fees(&p);
        let (pay, lock) = redeemed(m, total, self.world.pool_supply(&p), shares);
        // What the redeemed shares are part of, with the unpaid gain, and with the buffer too.
        let with_gain = part(shares - lock, m.equity() + m.profit, total);
        let (gain_share_not_paid, buffer_share_not_paid) = (with_gain - pay, part(shares - lock, m.equity() + m.profit + m.buffer, total) - with_gain);
        let (fees, escrow) = (self.treasury_fees(), self.world.tokens(p.fee_escrow));
        let ix = Self::paid_by(user, self.world.ix_execute(&p, request));
        // To a frozen account nothing moves: what is due waits in the deposit escrow.
        let frozen = self.world.data(quote_of(user))[108] == 2;
        let to = if frozen { p.deposit_escrow } else { quote_of(user) };
        self.pays(user, if frozen { "execute, to the escrow" } else { "execute" }, &[ix], to, pay);
        let row = self.rows.last_mut().unwrap();
        (row.gain_share_not_paid, row.buffer_share_not_paid) = (gain_share_not_paid, buffer_share_not_paid);
        assert_eq!(self.world.u(p.key, pol::LOCKED) - locked, lock, "{user}");
        assert_eq!(self.world.tokens(p.fee_escrow) - escrow, fees, "{user}");
        self.book.treasury += fees;
        self.book.shares.insert(user, 0);
        if lock > 0 { self.book.lots.push((user, lock)); }
        if frozen { self.book.owed.insert(user, pay); }
        assert_eq!(self.books.execute(holder(user), frozen), pay, "{user}");
        self.agrees();
    }
    #[track_caller]
    fn cannot_execute(&mut self, user: &'static str, why: Refusal) {
        self.round();
        let ixs = self.ix_execution(user);
        self.refused(user, "execute", &ixs, why);
    }
    fn ix_cancellation(&self, user: &str) -> Instruction { self.world.ix_cancel(&self.p, at(user), self.p.request(at(user), NONCE)) }
    fn cancel(&mut self, user: &'static str) {
        let shares = self.world.u(self.p.request(at(user), NONCE), 144);
        let held = self.world.held(&self.p, user);
        let ix = self.ix_cancellation(user);
        self.must(user, &[ix]);
        assert_eq!(self.world.held(&self.p, user) - held, shares);
        self.books.cancel(holder(user));
        self.agrees();
        self.note(user, "cancel the request", 0, 0);
    }
    #[track_caller]
    fn cannot_cancel(&mut self, user: &'static str, why: Refusal) {
        let ix = self.ix_cancellation(user);
        self.refused(user, "cancel the request", &[ix], why);
    }
    #[track_caller]
    fn cannot_settle_fees(&mut self, by: &'static str, why: Refusal) {
        self.round();
        let p = self.p;
        let ixs = self.settled(&p, self.world.ix_settle_fees(&p));
        self.refused(by, "settle fees", &ixs, why);
    }
    /// Four fifths of the waiting fees go into the pool, one fifth into the escrow for the treasury.
    fn settle_fees(&mut self, by: &'static str) {
        self.round();
        let p = self.p;
        let ixs = self.settled(&p, self.world.ix_settle_fees(&p));
        let treasury_part = self.treasury_fees();
        let escrow = self.world.tokens(p.fee_escrow);
        self.must(by, &ixs);
        assert_eq!(self.world.tokens(p.fee_escrow) - escrow, treasury_part, "{by}");
        self.book.treasury += treasury_part;
        self.books.settle_fees(0);
        self.agrees();
        self.note(by, "settle fees", 0, 0);
    }
    fn ix_settlement(&self, by: &str) -> Vec<Instruction> {
        let p = self.p;
        self.settled(&p, Self::paid_by(by, self.world.ix_settle_locked(&p)))
    }
    /// The locked shares get their part of the pool.
    #[track_caller]
    fn settle(&mut self, by: &'static str) {
        self.settle_fees(by);
        let p = self.p;
        if self.world.status(&p) != 2 && self.world.position(&p, p.portfolio).is_some() {
            let refresh = self.world.ix_refresh(&p, p.portfolio);
            self.must(by, &[refresh]);
        }
        let (m, all, total) = (self.world.money(&p), self.book.lots.iter().map(|l| l.1).sum::<u64>(), self.world.total(&p));
        assert_eq!(all, self.world.u(p.key, pol::LOCKED), "the lots of the run are the locked shares");
        let due = part(all, m.equity(), total);
        let buffer_share_not_paid = part(all, m.equity() + m.buffer, total) - due;
        let ix = Self::paid_by(by, self.world.ix_settle_locked(&p));
        self.pays(by, "settle the locked shares", &[ix], p.release_escrow, due);
        self.rows.last_mut().unwrap().buffer_share_not_paid = buffer_share_not_paid;
        let mut from = 0;
        for (user, shares) in std::mem::take(&mut self.book.lots) {
            *self.book.settled.entry(user).or_default() += part(due, from + shares, all) - part(due, from, all);
            from += shares;
        }
        assert_eq!(self.books.settle_locked(holder(by)), due, "{by}");
        self.agrees();
    }
    #[track_caller]
    fn cannot_settle(&mut self, by: &'static str, why: Refusal) {
        self.round();
        let ixs = self.ix_settlement(by);
        self.refused(by, "settle the locked shares", &ixs, why);
    }
    /// The epoch the holder's lot is in.
    fn epoch_of(&self, user: &str) -> u64 { self.world.u(self.p.lot(at(user), LOT), 16) }
    #[track_caller]
    fn collect(&mut self, user: &'static str) {
        let due = self.book.settled.remove(user).unwrap_or_else(|| panic!("{user} has no settled lot"));
        let ix = self.world.ix_collect_locked(&self.p, user, self.epoch_of(user), LOT);
        self.pays(user, "collect the lot", &[ix], quote_of(user), due);
        assert_eq!(self.books.collect(holder(user)), due, "{user}");
        self.agrees();
    }
    #[track_caller]
    fn cannot_collect(&mut self, user: &'static str, why: Refusal) {
        let ix = self.world.ix_collect_locked(&self.p, user, self.epoch_of(user), LOT);
        self.refused(user, "collect the lot", &[ix], why);
    }
    #[track_caller]
    fn collect_request(&mut self, user: &'static str) {
        let due = self.book.owed.remove(user).unwrap_or_else(|| panic!("{user} is owed nothing"));
        let ix = self.world.ix_collect_request(&self.p, user, self.p.request(at(user), NONCE));
        self.pays(user, "collect what is owed", &[ix], quote_of(user), due);
        assert_eq!(self.books.collect_request(holder(user)), due, "{user}");
        self.agrees();
    }
    #[track_caller]
    fn cannot_collect_request(&mut self, user: &'static str, why: Refusal) {
        let ix = self.world.ix_collect_request(&self.p, user, self.p.request(at(user), NONCE));
        self.refused(user, "collect what is owed", &[ix], why);
    }
    fn claim_fees(&mut self, by: &'static str) {
        let due = std::mem::take(&mut self.book.treasury);
        let ix = self.world.ix_claim_fees(&self.p);
        self.pays(by, "claim the treasury's fees", &[ix], treasury(), due);
        assert_eq!(self.books.claim_fees(), due);
        self.agrees();
    }

    // The end of a market

    fn wind_down(&mut self, by: &'static str, m: Pool) {
        self.must(by, &[core_ix(vec![14], vec![w(m.market)])]);
        self.books.wind_down();
        self.agrees();
        self.note(by, "wind the market down", 0, 0);
    }
    fn cannot_wind_down(&mut self, by: &'static str, m: Pool) {
        self.refused(by, "wind the market down", &[core_ix(vec![14], vec![w(m.market)])], PRICES_STILL);
    }
    /// Core ClearPosition (13) of every position left, then Resolve (16). The pool's portfolio goes last.
    fn resolve(&mut self, by: &'static str, m: Pool) {
        for user in TRADERS.map(portfolio_of).into_iter().chain([m.portfolio]) {
            if self.world.position(&m, user).is_some_and(|l| l.side != 0) {
                let trader = TRADERS.into_iter().find(|t| portfolio_of(t) == user);
                let refresh = trader.map_or_else(|| self.world.ix_refresh(&m, user), |t| self.ix_refresh_all(t));
                self.must(by, &[refresh, core_ix(vec![13], vec![w(m.market), w(user)])]);
            }
        }
        self.must(by, &[core_ix(vec![16], vec![w(m.market)])]);
        assert_eq!(self.world.status(&m), 2);
        self.books.resolve();
        self.agrees();
        self.note(by, "clear the positions and resolve", 0, 0);
    }
    /// Core Claim (17): an open gain is paid at the market's ratio; the rest is not paid.
    fn claim(&mut self, by: &'static str, m: Pool, portfolio: Address) {
        let l = self.world.position(&m, portfolio).expect("a gain to claim");
        let (num, den) = (self.world.u(m.market, mkt::RES_NUM), self.world.u(m.market, mkt::RES_DEN));
        let paid = part(l.profit, num, den);
        let capital = self.world.u(portfolio, pfl::CAPITAL);
        self.must(by, &[core_ix(vec![17, l.place], vec![w(m.market), w(portfolio)])]);
        assert_eq!(self.world.u(portfolio, pfl::CAPITAL) - capital, paid);
        assert_eq!(self.books.claim(trader(by)), paid, "{by}");
        self.agrees();
        self.note(by, "claim the gain", paid, 0);
        self.rows.last_mut().unwrap().gain_share_not_paid = l.profit - paid;
    }
    /// All shares of the holder in the resolved market: their part of the capital, the buffer and the pool's fees.
    #[track_caller]
    fn redeem(&mut self, user: &'static str) {
        let p = self.p;
        let shares = self.world.held(&p, user);
        let worth = self.world.capital(&p) + self.world.u(p.market, mkt::BUFFER) + self.pool_fees(&p);
        let due = part(shares, worth, self.world.total(&p));
        let (fees, escrow) = (self.treasury_fees(), self.world.tokens(p.fee_escrow));
        let ix = self.world.ix_redeem_resolved(&p, user, shares);
        self.pays(user, "redeem", &[ix], quote_of(user), due);
        assert_eq!(self.world.tokens(p.fee_escrow) - escrow, fees, "{user}");
        self.book.treasury += fees;
        self.book.shares.insert(user, 0);
        assert_eq!(self.books.redeem(holder(user)), due, "{user}");
        self.agrees();
    }
    #[track_caller]
    fn cannot_redeem(&mut self, user: &'static str, why: Refusal) {
        let ix = self.world.ix_redeem_resolved(&self.p, user, self.world.held(&self.p, user));
        self.refused(user, "redeem", &[ix], why);
    }
}
