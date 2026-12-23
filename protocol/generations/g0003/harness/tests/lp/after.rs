// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What an LP instruction leaves behind, written from section 11 with the reference arithmetic: the
// exact bytes of every account it may write, and the lamports of everyone who takes part.

struct After { before: World, pool: Pool, bytes: Vec<(Address, Vec<u8>, &'static str)>, lamports: Vec<(Address, i128)> }

impl After {
    fn new(world: &World, pool: &Pool) -> Self { Self { before: world.clone(), pool: *pool, bytes: vec![], lamports: vec![] } }
    fn of(&mut self, k: Address, name: &'static str) -> &mut Vec<u8> {
        let i = self.bytes.iter().position(|(have, ..)| *have == k).unwrap_or_else(|| {
            self.bytes.push((k, self.before.data(k), name));
            self.bytes.len() - 1
        });
        &mut self.bytes[i].1
    }
    fn set(&mut self, k: Address, name: &'static str, at: usize, v: u64) { put(self.of(k, name), at, &v.to_le_bytes()); }
    fn add(&mut self, k: Address, name: &'static str, at: usize, by: i128) {
        let d = self.of(k, name);
        let v = i128::from(u64_at(d, at)) + by;
        put(d, at, &u64::try_from(v).unwrap_or_else(|_| panic!("{name} at {at}: {v}")).to_le_bytes());
    }
    /// A lifetime total, which wraps.
    fn count(&mut self, at: usize, by: u64) {
        let key = self.pool.key;
        let d = self.of(key, "pool");
        let v = u64_at(d, at).wrapping_add(by);
        put(d, at, &v.to_le_bytes());
    }
    fn pool(&mut self, at: usize, by: i128) { self.add(self.pool.key, "pool", at, by); }
    fn tokens(&mut self, k: Address, name: &'static str, by: u64, up: bool) { if by > 0 { self.add(k, name, 64, if up { by.into() } else { -i128::from(by) }); } }
    fn moves(&mut self, from: Address, to: Address, amount: u64) {
        self.tokens(from, "source", amount, false);
        self.tokens(to, "destination", amount, true);
    }
    fn shares(&mut self, by: i128) { let mint = self.before.share_mint(&self.pool); self.add(mint, "share mint", 36, by); }
    /// Collateral of the pool, from or to a token account.
    fn capital(&mut self, tokens: Address, amount: u64, into_pool: bool) {
        if amount == 0 { return; }
        let by = if into_pool { i128::from(amount) } else { -i128::from(amount) };
        self.add(self.pool.portfolio, "pool portfolio", pfl::CAPITAL, by);
        for at in [dexf::VAULT, dexf::CAPITAL] { self.add(dex(), "DEX", at, by); }
        if into_pool { self.moves(tokens, vault(), amount) } else { self.moves(vault(), tokens, amount) }
    }
    /// The account is closed and `to` receives its lamports.
    fn closed(&mut self, k: Address, name: &'static str, to: Address) {
        *self.of(k, name) = vec![];
        self.lamports.push((to, self.before.lamports(k).into()));
        self.lamports.push((k, -i128::from(self.before.lamports(k))));
    }
    /// `payer` funds a new account up to `target`.
    fn created(&mut self, k: Address, name: &'static str, bytes: Vec<u8>, payer: Address, target: u64) {
        *self.of(k, name) = bytes;
        let missing = i128::from(target.saturating_sub(self.before.lamports(k)));
        self.lamports.push((payer, -missing));
        self.lamports.push((k, missing));
    }
    fn values(&mut self) -> PoolValues {
        let (p, mint) = (self.pool, self.before.share_mint(&self.pool));
        let a = u64_at(self.of(mint, "share mint"), 36);
        let l = u64_at(self.of(p.key, "pool"), pol::LOCKED);
        let d = self.of(p.portfolio, "pool portfolio");
        let (f, i) = (u64_at(d, pfl::CAPITAL), u64_at(d, pfl::MARGIN));
        let e = f + u64_at(d, pfl::LOCKED);
        let r = (0..8).map(|n| pfl::LEGS + n * pfl::LEG).filter(|o| d[*o] != 0).map(|o| u64_at(d, o + 64)).sum();
        PoolValues { a, l, f, e, i, r }
    }
    /// Steps F1 to F6 of 11.10.
    fn fees(&mut self) {
        let p = self.pool;
        let recorded = self.of(p.key, "pool")[pol::BUFFER_RECORDED] == 1;
        match self.before.market_state(&p) {
            MarketState::Closed | MarketState::Foreign => {
                self.of(p.key, "pool")[pol::BUFFER_RECORDED] = 1;
                return;
            }
            MarketState::Malformed => panic!("no settlement of a malformed market succeeds"),
            _ => {}
        }
        let market = self.of(p.market, "market").clone();
        let reward = u64_at(&market, mkt::REWARD);
        if reward > 0 {
            self.set(p.market, "market", mkt::REWARD, 0);
            for at in [dexf::VAULT, dexf::REWARDS] { self.add(dex(), "DEX", at, -i128::from(reward)); }
            self.moves(vault(), p.fee_escrow, reward);
        }
        let swept = market[mkt::STATUS] == 2 && u64_at(&market, mkt::TOTAL_PROFIT) == 0 && u64_at(&market, mkt::BUFFER) == 0;
        let mut returned = 0;
        if swept && !recorded {
            let pool = self.of(p.key, "pool");
            let left = u64_at(pool, pol::BUFFER_SEED).saturating_sub(u64_at(&market, mkt::BAD_DEBT));
            pool[pol::BUFFER_RECORDED] = 1;
            if left > reward { pool[pol::INCONSISTENT] = 1; } else { returned = left; }
            self.set(p.key, "pool", pol::BUFFER_RETURNED, returned);
        }
        let carry = u64_at(self.of(p.key, "pool"), pol::FEE_CARRY);
        let (lp, treasury, next) = split_fees(reward - returned, carry);
        self.capital(p.fee_escrow, lp + returned, true);
        self.set(p.key, "pool", pol::FEE_CARRY, next);
        self.treasury(treasury);
    }
    fn treasury(&mut self, amount: u64) {
        self.pool(pol::HELD, amount.into());
        self.count(pol::ACCRUED, amount);
    }
    /// 11.4: usable means classic, initialised, not frozen, of the mint and of the owner.
    fn usable(&self, account: Address, mint: Address, owner: Address) -> bool {
        let Some(a) = self.before.sim.get_account(&account) else { return false };
        a.owner == TOKEN && a.data.len() == 165 && a.data[108] == 1 && key_at(&a.data, 0) == mint && key_at(&a.data, 32) == owner
    }
    /// The end of a request: counters, then its closure or the receipt.
    fn ended(&mut self, request: Address, lot: Option<Address>, owed_quote: u64, owed_shares: u64) {
        let d = self.before.data(request);
        let (owner, amount) = (key_at(&d, req::USER), i128::from(u64_at(&d, req::AMOUNT)));
        self.pool(if d[req::KIND] == 0 { pol::PENDING_DEPOSIT } else { pol::PENDING_REDEEM }, -amount);
        if owed_quote == 0 && owed_shares == 0 { self.closed(request, "request", owner); } else {
            self.pool(pol::OWED_QUOTE, owed_quote.into());
            self.pool(pol::OWED_SHARES, owed_shares.into());
            self.of(request, "request")[req::STATE] = 3;
            self.set(request, "request", req::OWED_QUOTE, owed_quote);
            self.set(request, "request", req::OWED_SHARES, owed_shares);
        }
        if let Some(lot) = lot { self.closed(lot, "lot", owner); }
    }
    /// The asset of a request goes back: by delivery to `to`, or into the receipt.
    fn returned(&mut self, request: Address, to: Option<Address>) {
        let (d, lot) = (self.before.data(request), self.before.reserved(&self.pool, request));
        let (owner, amount, p) = (key_at(&d, req::USER), u64_at(&d, req::AMOUNT), self.pool);
        let (escrow, recorded, mint) = if d[req::KIND] == 0 { (p.deposit_escrow, key_at(&d, req::QUOTE), quote()) } else { (p.share_escrow, key_at(&d, req::SHARE), self.before.share_mint(&p)) };
        let to = to.unwrap_or(recorded);
        let owed = if self.usable(to, mint, owner) { self.moves(escrow, to, amount); 0 } else { amount };
        if d[req::KIND] == 0 { self.ended(request, lot, owed, 0) } else { self.ended(request, lot, 0, owed) }
    }
    /// 11.2. Returns the outcome so that a case can say which one it shows.
    fn executed(&mut self, request: Address) -> LpOutcome {
        let (d, lot, p) = (self.before.data(request), self.before.reserved(&self.pool, request), self.pool);
        let age = self.before.now().0.saturating_sub(u64_at(&d, req::SLOT));
        if self.before.market_state(&p) != MarketState::Active || age >= EXPIRY {
            self.returned(request, None);
            return LpOutcome::Returned;
        }
        self.fees();
        let v = self.values();
        let (amount, min_out, owner) = (u64_at(&d, req::AMOUNT), u64_at(&d, req::MIN_OUT), key_at(&d, req::USER));
        let (quote_account, share_account, mint) = (key_at(&d, req::QUOTE), key_at(&d, req::SHARE), self.before.share_mint(&p));
        let (pays, holds) = (self.usable(quote_account, quote(), owner), self.usable(share_account, mint, owner));
        let epoch = u64_at(self.of(p.key, "pool"), pol::EPOCH);
        let outcome = if d[req::KIND] == 0 { v.deposit(amount, min_out) } else {
            v.redeem(amount, min_out, u64_at(&d, req::MAX_FORFEIT), d[req::FLAGS])
        };
        match outcome {
            LpOutcome::Returned => self.returned(request, None),
            LpOutcome::Deposited { minted, cost } => {
                self.capital(p.deposit_escrow, cost, true);
                self.shares(minted.into());
                self.tokens(if holds { share_account } else { p.share_escrow }, "minted shares", minted, true);
                if pays { self.moves(p.deposit_escrow, quote_account, amount - cost); }
                self.ended(request, None, if pays { 0 } else { amount - cost }, if holds { 0 } else { minted });
            }
            LpOutcome::Redeemed { pay, lock, .. } => {
                self.tokens(p.share_escrow, "share escrow", amount, false);
                self.shares(-i128::from(amount));
                self.capital(if pays { quote_account } else { p.deposit_escrow }, pay, false);
                if lock > 0 {
                    // 11.2: the locked part enters the cohort that is open now.
                    self.set(lot.unwrap(), "lot", 16, epoch);
                    self.set(lot.unwrap(), "lot", 88, v.l);
                    self.set(lot.unwrap(), "lot", 96, lock);
                    self.pool(pol::LOCKED, lock.into());
                }
                self.ended(request, lot.filter(|_| lock == 0), if pays { 0 } else { pay }, 0);
            }
        }
        outcome
    }
    fn check(&self, row: &mut Row, world: &World) {
        if !row.out.accepted { return; }
        let mut due: std::collections::BTreeMap<Address, i128> = Default::default();
        for (k, by) in &self.lamports { *due.entry(*k).or_default() += by; }
        row.wrote(world, &self.bytes, &due.keys().copied().collect::<Vec<_>>());
        // The fee payer also pays the network fee, which the runner compares.
        let wrong = due.iter().filter(|(k, by)| **k != keeper().pubkey() && i128::from(world.lamports(**k)) - i128::from(self.before.lamports(**k)) != **by).count();
        row.check(wrong == 0, "every lamport goes where the specification says");
        row.check(world.invariants(&self.pool), "the escrows cover the counters of the pool, and accrued less paid is held");
    }
}

/// What the account at the market's address is (sections 11.10 and 13.2), read from its owner and bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MarketState {
    Active, WindDown, Resolved,
    /// Terminal form 2: Core's closed marker, in an account of any size.
    Closed,
    /// Terminal form 3: an account that Core does not own, or none.
    Foreign,
    /// Core data that is no market in any state. It is refused and never read as gone.
    Malformed,
}

impl World {
    fn market_state(&self, p: &Pool) -> MarketState {
        let Some(a) = self.sim.get_account(&p.market).filter(|a| a.owner == core()) else { return MarketState::Foreign };
        match (a.data.get(..4), a.data.len()) {
            (Some(b"DAED"), _) => MarketState::Closed,
            (Some(b"MKTP"), 464) => match a.data[mkt::STATUS] { 0 => MarketState::Active, 1 => MarketState::WindDown, 2 => MarketState::Resolved, _ => MarketState::Malformed },
            _ => MarketState::Malformed,
        }
    }
    /// Section 5.4, true after every instruction.
    fn invariants(&self, p: &Pool) -> bool {
        let d = self.data(p.key);
        let u = |at: usize| u128::from(u64_at(&d, at));
        let covers = |k: Address, due: u128| u128::from(self.tokens(k)) >= due;
        covers(p.deposit_escrow, u(pol::PENDING_DEPOSIT) + u(pol::OWED_QUOTE)) && covers(p.share_escrow, u(pol::PENDING_REDEEM) + u(pol::OWED_SHARES))
            && covers(p.release_escrow, u(pol::UNPAID)) && covers(p.fee_escrow, u(pol::HELD))
            && u64_at(&d, pol::ACCRUED).wrapping_sub(u64_at(&d, pol::PAID)) == u64_at(&d, pol::HELD)
    }
}

impl Suite {
    /// Sends `ixs` and compares everything with `after`.
    fn leaves(&mut self, world: &mut World, name: &str, proves: &str, ixs: &[Instruction], signers: &[&Keypair], after: &After) -> &mut Row {
        let row = self.case(world, name, proves, ixs, signers, Expect::Ok, "");
        after.check(row, world);
        row
    }
    /// An execution by the keeper; returns the outcome the reference gives.
    fn execution(&mut self, world: &mut World, p: &Pool, request: Address, name: &str, proves: &str) -> LpOutcome {
        let (row, result) = world.execute_row(p, request);
        let mut after = After::new(world, p);
        let outcome = after.executed(request);
        self.leaves(world, name, proves, &[world.ix_execute(p, keeper().pubkey(), request)], &[], &after);
        self.landed(&row, result == "priced" || (result == "returned" && outcome == LpOutcome::Returned));
        outcome
    }
}
