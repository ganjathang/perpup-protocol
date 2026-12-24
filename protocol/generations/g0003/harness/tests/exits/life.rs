// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A journey: every transaction is sent to the programs and followed by the second books (shadow.rs), which
// say beforehand whether it is refused and what it leaves. The audit after each step compares every number
// on its own. LP steps are also compared byte by byte with the reference of the LP suite.

fn notional(quantity: u64, mark: u64) -> N { value_of(quantity.into(), mark.into()) }
fn margin(quantity: u64, mark: u64, bps: N) -> N { ceil_i(notional(quantity, mark) * bps, 10_000).max(10_000) }

/// A wallet without any role. It sends what anybody may send; the wallets of PerpUp never sign in a journey.
const STRANGER: &str = "stranger";

#[derive(Clone)]
struct Life {
    world: World, m: Vec<Pool>, books: Shadow,
    /// Who pays the network fee and signs what anybody may send.
    caller: &'static str,
    /// Nobody publishes a price any more.
    alone: bool,
    /// The trader whose position every transaction asserts before and after what it does.
    bound: Option<&'static str>,
    /// Spot depth the publisher reports per venue.
    depth: u64,
    /// Where a branch left its trunk: checks, wrong audits and audits so far.
    from: (usize, usize, u64),
    protected: u64, audits: u64, transactions: u64, signatures: u64, wrong: Vec<String>, notes: Vec<(bool, String)>, values: Vec<(String, u64)>,
    /// The fee of each transaction, as the runtime reports it.
    charged: Vec<u64>,
}

impl Life {
    fn new() -> Self {
        let world = World::graduated();
        let opening = Opening::usual(pool_a(), &world);
        Self::over(world, vec![opening])
    }
    fn with_two_markets() -> Self {
        let world = World::graduated();
        let first = Opening::usual(pool_a(), &world);
        let mut world = world.full_at(&site_b());
        let g = world.graduation_of(site_b());
        world.must(&g.ixs(), &[]);
        let second = Opening::usual(g.pool, &world);
        Self::over(world, vec![first, second])
    }
    /// The books start from the purchases on the curves.
    fn over(world: World, openings: Vec<Opening>) -> Self {
        let mut life = Self { world, m: vec![], books: Shadow::new(), caller: STRANGER, alone: false, bound: None, depth: DEPTH, from: (0, 0, 0), protected: 0, audits: 0, transactions: 0, signatures: 0, wrong: vec![], notes: vec![], values: vec![], charged: vec![] };
        for opening in &openings { life.market(opening); }
        life.audit("the start");
        life
    }
    fn market(&mut self, opening: &Opening) {
        self.books.opens(opening);
        self.m.push(opening.pool);
    }

    // Reading

    fn book(&self, k: Address) -> &Book { &self.books.accounts[&k].book }
    fn mark(&self, i: usize) -> u64 { small(self.books.venues[i].mark) }
    fn market_u(&self, i: usize, at: usize) -> u64 { self.world.u(self.m[i].market, at) }
    fn age(&self, i: usize) -> u64 { self.world.now().0 - small(self.books.venues[i].updated) }
    fn leg(&self, i: usize, k: Address) -> Option<Position> { self.world.open_position(&self.m[i], k) }
    fn free(&self, k: Address) -> u64 { small(self.books.accounts[&k].free) }
    fn unpaid(&self, i: usize, k: Address) -> u64 { self.books.leg(i, k).map_or(0, |l| small(l.unpaid)) }
    /// Free and locked collateral and the profit not paid yet.
    fn equity(&self, k: Address) -> N { self.books.accounts.get(&k).map_or(0, Trading::equity) }
    /// What a position gained or lost since it was last settled.
    fn open_result(&self, i: usize, k: Address) -> N {
        self.books.leg(i, k).filter(|l| l.side != FLAT).map_or(0, |l| floor_i(l.raw * (self.books.venues[i].sums[at_side(l.side)] - l.entry), UNIT_SCALE))
    }
    /// The part of a position that still counts after a deleveraging.
    fn closeable(&self, i: usize, k: Address) -> u64 { self.books.leg(i, k).map_or(0, |l| small(self.books.venues[i].closeable(l.side, l.raw))) }
    fn note(&mut self, ok: bool, what: impl Into<String>) { self.notes.push((ok, what.into())); }
    /// Another course from here; `also` brings its checks and audits back.
    fn branch(&self) -> Self { Self { from: (self.notes.len(), self.wrong.len(), self.audits), ..self.clone() } }
    fn also(&mut self, course: &str, other: Self) {
        let (notes, wrong, audits) = other.from;
        self.notes.extend(other.notes[notes..].iter().map(|(ok, what)| (*ok, format!("{course}: {what}"))));
        self.wrong.extend(other.wrong[wrong..].iter().map(|what| format!("{course}: {what}")));
        self.audits += other.audits - audits;
    }
    fn same(&mut self, what: &str, got: impl Into<i128>, want: impl Into<i128>) {
        let (got, want) = (got.into(), want.into());
        self.note(got == want, format!("{what}: {got}{}", if got == want { String::new() } else { format!(", expected {want}") }));
    }
    fn value(&mut self, name: &str, v: impl TryInto<u64>) { self.values.push((name.into(), v.try_into().ok().expect("a value of 64 bits"))); }

    // Sending

    fn by(&self) -> Keypair { wallet(self.caller) }
    fn sight(&self) -> Sight<'_> { Sight { world: &self.world, depth: 2 * self.depth } }
    /// Sends a transaction and lets the books follow it. Where programs and books disagree about its
    /// acceptance or about the refusal, that is a wrong step.
    fn try_send(&mut self, signers: &[&'static str], ixs: &[Instruction]) -> Outcome {
        assert!(![&[self.caller], signers].concat().iter().any(|n| ["keeper", "opener", "operator"].contains(n)), "only users and strangers sign and pay");
        let payer = self.by();
        self.signatures += 1 + signers.iter().filter(|n| **n != self.caller).count() as u64;
        let keys: Vec<Keypair> = signers.iter().filter(|n| **n != self.caller).map(|n| wallet(n)).collect();
        let mut next = self.books.clone();
        let said = next.follow(&self.sight(), ixs);
        let out = send_by(&mut self.world, &payer, &keys.iter().collect::<Vec<_>>(), ixs);
        if !agrees(said.as_ref().err(), &out) { self.wrong.push(format!("{:?}: the programs say {} {}, the books {said:?}", ixs.iter().map(instruction_name).collect::<Vec<_>>(), out.program, if out.accepted { "accepted" } else { &out.error })); }
        self.charged.push(out.charged);
        if out.accepted { self.books = next; }
        out
    }
    /// The same on a copy of the state.
    fn tries(&mut self, signers: &[&'static str], ixs: &[Instruction]) -> Outcome {
        let mut other = Self { wrong: vec![], ..self.clone() };
        let out = other.try_send(signers, ixs);
        self.wrong.append(&mut other.wrong);
        out
    }
    fn step(&mut self, what: &str, signers: &[&'static str], ixs: &[Instruction]) {
        let ixs = &self.guarded(signers, ixs);
        let out = self.try_send(signers, ixs);
        self.transactions += 1;
        assert!(out.accepted, "{what}: {} from {} in {:?}", out.error, out.program, ixs.iter().map(instruction_name).collect::<Vec<_>>());
        self.audit(what);
    }
    /// The same, signed and paid by `user` alone.
    fn pays(&mut self, user: &'static str, what: &str, ixs: &[Instruction]) {
        let caller = std::mem::replace(&mut self.caller, user);
        self.step(what, &[user], ixs);
        self.caller = caller;
    }
    /// 11.7: the operation between an assertion of the state its trader was shown and one of the state the
    /// books expect. With one atom changed in either, nothing of the transaction happens.
    fn guarded(&mut self, signers: &[&'static str], ixs: &[Instruction]) -> Vec<Instruction> {
        let Some(own) = self.bound.map(portfolio_of) else { return ixs.to_vec() };
        let mut next = self.books.clone();
        next.follow(&self.sight(), ixs).unwrap_or_else(|refusal| panic!("the books refuse the protected step: {refusal:?}"));
        let states = |books: &Shadow| (0..self.m.len()).filter(|i| !next.venues[*i].closed).map(|i| self.ix_shown(books, i, own)).collect::<Vec<_>>();
        let all = [states(&self.books), ixs.to_vec(), states(&next)].concat();
        for (n, at, code) in [(0, 11, 1460), (all.len() - 1, 35, 1468)] {
            let mut other = all.clone();
            other[n].data[at] ^= 1;
            let out = self.tries(signers, &other);
            if out.index != n as i64 || !out.matches(&Expect::Code("Wrapper", code)) || !out.changed.is_empty() { self.wrong.push(format!("a changed assertion {n}: {} {}", out.program, out.error)); }
        }
        self.protected += 1;
        all
    }
    /// The transaction is refused by this program with this code, and nothing changes.
    fn refuse(&mut self, what: &str, program: &'static str, code: u32, signers: &[&'static str], ixs: &[Instruction]) {
        let out = self.tries(signers, ixs);
        let at = usize::try_from(out.index).ok().and_then(|n| ixs.get(n)).map_or("nothing".into(), instruction_name);
        self.note(out.matches(&Expect::Code(program, code)) && out.changed.is_empty(), format!("{what}: refused by {} in {at}, {}, nothing changed", out.program, out.error));
    }
    /// Every number of the programs against the books, and one number after the other with an atom too many.
    fn audit(&mut self, after: &str) {
        let wrong = self.books.differences(&self.world);
        if !wrong.is_empty() { self.wrong.push(format!("after {after}: {}", wrong.join("; "))); }
        let (_, silent) = self.books.blind(&self.world, Some(self.audits as usize));
        if wrong.is_empty() && !silent.is_empty() { self.wrong.push(format!("after {after}: one atom more in {} is not noticed", silent.join(", "))); }
        self.audits += 1;
    }

    // Time and prices

    /// Slots at 400 ms; nobody does anything.
    fn quiet(&mut self, slots: u64) {
        let (slot, now) = self.world.now();
        self.world.clock(slot + slots, now + seconds_of(slots) as i64);
    }
    /// The market takes the published price in.
    fn crank(&mut self, i: usize) {
        if self.age(i) == 0 { return; }
        let ix = self.world.ix_crank(&self.m[i]);
        let out = self.try_send(&[], &[ix]);
        assert!(out.accepted, "crank: {}", out.error);
        self.audit("an update of the market");
    }
    /// The publisher shows `price`, or a step towards it, and the market takes it in.
    fn toward(&mut self, i: usize, price: u64) {
        assert!(!self.alone, "nobody publishes");
        let p = self.m[i];
        self.world.show_with(&p, price, self.depth);
        self.crank(i);
    }
    /// A round at the price of now, taken in completely, with the pool's position settled.
    /// Without a publisher the last round is taken in step by step, one update every second slot.
    fn round(&mut self, i: usize) {
        if self.alone {
            while self.mark(i) != self.world.shown(&self.m[i]) || self.age(i) > 0 { self.quiet(2); self.crank(i); }
            return self.refresh(i, self.m[i].portfolio);
        }
        self.toward(i, self.world.shown(&self.m[i]));
        self.mark_to(i, self.world.shown(&self.m[i]));
        self.refresh(i, self.m[i].portfolio);
    }
    /// Rounds until the mark is at `price`; no position is settled.
    fn mark_to(&mut self, i: usize, price: u64) { while self.mark(i) != price { self.toward(i, price); } }
    /// The market follows the price in the smallest steps, one slot apart, until `done`.
    fn drift(&mut self, i: usize, up: bool, done: impl Fn(&Self, u64) -> bool) -> u64 {
        let mut refreshes = 0;
        while !done(self, refreshes) {
            let (mark, shown) = (self.mark(i), self.world.shown(&self.m[i]));
            let near = if up { mark + mark / 50 >= shown } else { mark - mark / 50 <= shown };
            if near || refreshes % 20 == 0 {
                let next = if up { shown + shown / 5 } else { shown - shown / 5 };
                self.toward(i, if near { next / 100_000 * 100_000 } else { shown });
            } else {
                self.quiet(1);
                self.crank(i);
            }
            refreshes += 1;
            assert!(refreshes < 3_000, "no end in sight");
        }
        refreshes
    }

    // Positions

    fn refresh(&mut self, i: usize, k: Address) {
        if self.world.position(&self.m[i], k).is_none() { return; }
        let ix = self.world.ix_refresh(&self.m[i], k);
        self.step("RefreshLeg", &[], &[ix]);
    }
    /// Somebody with a wallet and nothing else.
    fn joins(&mut self, user: &'static str) {
        self.world.newcomer(user, SOL);
        self.books.person(user);
    }
    fn trader(&mut self, user: &'static str, stake: u64) {
        self.joins(user);
        let ixs = self.world.ixs_trading_account(user);
        self.pays(user, "a trading account is created", &ixs);
        self.stake(user, stake);
    }
    fn stake(&mut self, user: &'static str, amount: u64) {
        self.step(&format!("{user} pays {amount} in"), &[user], &[ix_collateral(user, 6, amount)]);
    }
    fn others(&self, i: usize, k: Address) -> Vec<usize> { (0..self.m.len()).filter(|o| *o != i && self.leg(*o, k).is_some()).collect() }
    /// The refreshes of `k` in every other market with a position, and those markets as trailing accounts.
    fn beside(&self, i: usize, k: Address, ix: &mut Instruction) -> Vec<Instruction> {
        self.others(i, k).into_iter().map(|o| {
            ix.accounts.push(r(self.m[o].market));
            self.world.ix_refresh(&self.m[o], k)
        }).collect()
    }
    /// Trades against the pool, one of the largest fills per round.
    fn trade(&mut self, i: usize, user: &'static str, buy: bool, mut quantity: u64) {
        let (p, own) = (self.m[i], portfolio_of(user));
        while quantity > 0 {
            self.round(i);
            self.refresh(i, own);
            let mut fill = quantity.min(small(self.books.venues[i].quotes.largest));
            if self.leg(i, p.portfolio).is_some_and(|l| l.long == buy) { fill = fill.min(self.closeable(i, p.portfolio)); }
            let mark = self.mark(i);
            let mut ix = self.world.ix_fill(&p, user, own, buy, fill, if buy { mark + mark / 20 } else { mark - mark / 20 });
            let mode = ix.data[2];
            let mut ixs = self.beside(i, own, &mut ix);
            ixs.push(ix);
            let ixs = self.guarded(&[user], &ixs);
            let out = self.try_send(&[user], &ixs);
            assert!(out.accepted, "{user} trades {fill} in mode {mode} at mark {mark}, shown {}: {} from {}", self.world.shown(&p), out.error, out.program);
            self.transactions += 1;
            let q = &self.books.venues[i].quotes;
            assert_eq!(small(q.filled), fill, "the pool fills the quantity");
            self.audit(&format!("{user} trades {fill} at {}", q.filled_at));
            quantity -= fill;
        }
    }
    /// A trade between two owners at the mark; mode 0 opens, mode 1 closes.
    fn trade_direct(&mut self, i: usize, long: &'static str, short: &'static str, mode: u8, quantity: u64) {
        self.crank(i);
        let data = [&[11, mode][..], &quantity.to_le_bytes(), &[0; 8]].concat();
        let ix = core_ix(data, vec![w(dex()), w(self.m[i].market), w(portfolio_of(long)), rs(at(long)), w(portfolio_of(short)), rs(at(short))]);
        self.step(&format!("{long} and {short} trade {quantity}"), &[long, short], &[ix]);
    }
    fn ix_withdraw(&self, user: &str, amount: u64) -> Instruction {
        let mut ix = ix_collateral(user, 7, amount);
        ix.accounts.extend((0..self.m.len()).filter(|i| self.leg(*i, portfolio_of(user)).is_some()).map(|i| r(self.m[i].market)));
        ix
    }
    /// Settles every position of the user and withdraws all that is not needed as margin.
    fn withdraw(&mut self, user: &'static str) -> u64 {
        let own = portfolio_of(user);
        for i in 0..self.m.len() { if self.world.market_state(&self.m[i]) != MarketState::Resolved { self.refresh(i, own); } }
        let a = &self.books.accounts[&own];
        let (free, spare) = (small(a.free), small((a.own() - a.sum(|l| l.initial)).max(0)));
        let amount = free.min(spare);
        if amount == 0 { return 0; }
        let more = self.ix_withdraw(user, amount + 1);
        let code = if amount == free { 108 } else { 107 };
        self.refuse(&format!("{user} withdraws one atom more than {amount}"), "Core", code, &[user], &[more]);
        let ix = self.ix_withdraw(user, amount);
        self.step(&format!("{user} withdraws {amount}"), &[user], &[ix]);
        amount
    }
    /// The user's whole position is closed against the pool.
    fn close(&mut self, i: usize, user: &'static str) {
        self.round(i);
        let l = self.leg(i, portfolio_of(user)).expect("an open position");
        let counts = self.closeable(i, portfolio_of(user));
        self.trade(i, user, !l.long, counts);
    }

    // Shares of a pool

    /// Sends an LP step; the reference of the LP suite says every byte, the lamports and the balances.
    fn lp(&mut self, what: &str, signers: &[&'static str], ixs: &[Instruction], after: &After) {
        self.step(what, signers, ixs);
        let differ: Vec<&str> = after.bytes.iter().filter(|(k, bytes, _)| self.world.data(*k) != *bytes).map(|(.., name)| *name).collect();
        let mut due: std::collections::BTreeMap<Address, i128> = Default::default();
        for (k, by) in &after.lamports { *due.entry(*k).or_default() += by; }
        let payer = self.by().pubkey();
        let lamports = due.iter().filter(|(k, by)| **k != payer && i128::from(self.world.lamports(**k)) - i128::from(after.before.lamports(**k)) != **by).count();
        if !differ.is_empty() || lamports > 0 { self.wrong.push(format!("{what}: other bytes in {}, other lamports in {lamports} accounts", differ.join(", "))); }
    }
    fn held(&self, i: usize, user: &str) -> u64 { small(self.books.held(shares_of(user, self.m[i].site.shares(0)))) }
    fn asks_in(&mut self, i: usize, d: &Deposit) -> Address {
        let p = self.m[i];
        let mint = p.site.shares(0);
        if !self.world.exists(shares_of(d.user, mint)) { self.creates_tokens(d.user, mint, &format!("the shares of {} in pool {i}", d.user)); }
        let ix = self.world.ix_request_deposit(&p, d);
        self.step(&format!("{} asks to put {} in", d.user, d.amount), &[d.user], &[ix]);
        p.request(at(d.user), d.nonce).0
    }
    fn asks_out(&mut self, i: usize, q: &Redemption) -> Address {
        let p = self.m[i];
        let ix = self.world.ix_request_redeem(&p, q);
        self.step(&format!("{} asks to redeem {}", q.user, q.shares), &[q.user], &[ix]);
        p.request(at(q.user), q.nonce).0
    }
    fn ix_execute(&self, i: usize, request: Address) -> Instruction { self.world.ix_execute(&self.m[i], self.by().pubkey(), request) }
    /// What the owner signed decides the outcome, not what the request account says.
    fn executes(&mut self, i: usize, user: &'static str, request: Address) -> LpOutcome {
        let ix = self.ix_execute(i, request);
        let mut after = After::new(&self.world, &self.m[i]);
        let read = after.executed(request);
        self.lp(&format!("the request of {user} ends: {read:?}"), &[], &[ix], &after);
        let outcome = self.books.outcome.expect("an outcome");
        if outcome != read { self.wrong.push(format!("the request of {user}: {read:?} from the accounts, {outcome:?} from the terms")); }
        outcome
    }
    fn cancels(&mut self, i: usize, caller: &'static str, user: &'static str, request: Address) {
        let mut after = After::new(&self.world, &self.m[i]);
        after.returned(request, None);
        let ix = self.world.ix_cancel(&self.m[i], at(caller), request, None);
        self.lp(&format!("{caller} cancels the request of {user}"), &[caller], &[ix], &after);
    }
    fn ix_collect(&self, i: usize, user: &str, request: Address, to: Address) -> Instruction {
        let (p, mint) = (self.m[i], self.world.share_mint(&self.m[i]));
        let shares = self.world.shares(&p, user);
        self.world.ix_collect_request(&p, at(user), request, to, if self.world.exists(shares) { shares } else { mint })
    }
    /// The owner collects into `to` what a request could not deliver.
    fn collects_receipt(&mut self, i: usize, user: &'static str, request: Address, to: Address) {
        let mut after = After::new(&self.world, &self.m[i]);
        after.collected(request, to, self.world.shares(&self.m[i], user));
        let ix = self.ix_collect(i, user, request, to);
        self.lp(&format!("{user} collects a receipt"), &[user], &[ix], &after);
    }
    /// The user creates the own token account for `mint`, signs alone and pays rent and fee.
    fn creates_tokens(&mut self, user: &'static str, mint: Address, name: &str) -> Address {
        let k = associated(at(user), mint);
        assert!(!self.world.exists(k), "{name} exists");
        self.pays(user, &format!("{user} creates {name}"), &[ix_share_account(user, mint)]);
        self.books.tokens.entry(k).or_insert((name.into(), 0));
        k
    }
    /// A second token account of the user.
    fn opens_spare(&mut self, user: &'static str) -> Address {
        let k = self.creates_tokens(user, quote(), &format!("the second account of {user}"));
        self.books.user_of(at(user)).spare = Some(k);
        k
    }
    /// The owner moves the balance to another account and closes the old one.
    fn closes_tokens(&mut self, user: &'static str, account: Address, to: Address) {
        let all = small(self.books.held(account));
        self.step(&format!("{user} closes a token account"), &[user], &[ix_token_transfer(user, account, to, all), ix_close_tokens(user, account)]);
    }
    /// The pool's equity without an owner goes to the treasury's part of the fees.
    fn recovers(&mut self, i: usize) -> u64 {
        let mut after = After::new(&self.world, &self.m[i]);
        let amount = after.recovered();
        let ix = self.world.ix_recover_orphan(&self.m[i]);
        self.lp(&format!("RecoverOrphan moves {amount}"), &[], &[ix], &after);
        amount
    }
    /// Everything the holder has, requested, executed at the next round.
    fn leaves(&mut self, i: usize, user: &'static str, nonce: u32) -> LpOutcome {
        let request = self.asks_out(i, &Redemption { nonce, lot: nonce, ..redemption(user, self.held(i, user)) });
        self.round(i);
        self.executes(i, user, request)
    }
    /// The settlement of the locked cohort, funded by whoever sends it.
    fn ix_settle(&self, i: usize) -> Instruction {
        let payer = self.by().pubkey();
        edited(&self.world.ix_settle_locked(&self.m[i]), |_, a| a[0].pubkey = payer)
    }
    fn settles(&mut self, i: usize) -> u64 {
        let ix = self.ix_settle(i);
        let mut after = After::new(&self.world, &self.m[i]);
        let pay = after.settled();
        // The reference names another payer.
        after.lamports.retain(|(k, _)| *k != opener().pubkey());
        self.lp(&format!("SettleLocked pays {pay}"), &[], &[ix], &after);
        pay
    }
    fn not_settled(&mut self, i: usize, what: &str, code: u32) {
        let ix = self.ix_settle(i);
        self.refuse(what, "Wrapper", code, &[], &[ix]);
    }
    fn collects(&mut self, i: usize, user: &'static str, epoch: u64, lot: u32) -> u64 {
        let mut after = After::new(&self.world, &self.m[i]);
        let part = after.lot_collected(user, epoch, lot);
        let ix = self.world.ix_collect_locked(&self.m[i], user, epoch, lot);
        self.lp(&format!("{user} collects {part}"), &[user], &[ix], &after);
        part
    }
    fn settles_fees(&mut self, i: usize) {
        let mut after = After::new(&self.world, &self.m[i]);
        after.fees();
        let ix = self.world.ix_settle_fees(&self.m[i]);
        self.lp("SettleFees", &[], &[ix], &after);
    }
    /// The treasury takes what is due; nothing may be left.
    fn treasury_leaves(&mut self, i: usize) -> i128 {
        let before = self.books.held(treasury());
        if self.books.venues[i].shares.held > 0 {
            let mut after = After::new(&self.world, &self.m[i]);
            after.claimed(treasury());
            let ix = self.world.ix_claim_fees(&self.m[i]);
            self.lp("ClaimFees", &[], &[ix], &after);
        }
        let left = self.world.tokens(self.m[i].fee_escrow);
        self.same("left in the fee escrow", left, 0u64);
        self.books.held(treasury()) - before
    }
    fn redeems_resolved(&mut self, i: usize, user: &'static str, shares: u64) -> u64 {
        let mut after = After::new(&self.world, &self.m[i]);
        let pay = after.resolved_redemption(user, shares);
        let ix = self.world.ix_redeem_resolved(&self.m[i], user, shares, 0, ACCEPT_ZERO);
        self.lp(&format!("{user} redeems {shares} after the resolution"), &[user], &[ix], &after);
        pay
    }

    // The end of a market

    fn ix_wind_down(&self, i: usize) -> Instruction { core_ix(vec![14], vec![w(self.m[i].market), rs(self.by().pubkey())]) }
    fn winds_down(&mut self, i: usize) { let ix = self.ix_wind_down(i); self.step("StartWindDown", &[], &[ix]); }
    /// Anyone closes a position that has no counterparty, or that is left in a wind-down. A loss that the
    /// owner cannot pay needs the owner's other positions settled in the same transaction.
    fn clears(&mut self, i: usize, k: Address) -> u64 {
        let mut ix = self.world.ix_clear(&self.m[i], k);
        let missing = self.missing(i, k, &[]);
        let mut ixs = if missing > 0 { self.beside(i, k, &mut ix) } else { vec![] };
        ixs.push(ix);
        self.step("ClearDeadLeg", &[], &ixs);
        missing
    }
    /// What the owner of a position cannot pay once `first` has been done.
    fn missing(&self, i: usize, k: Address, first: &[Instruction]) -> u64 {
        let mut books = self.books.clone();
        books.follow(&self.sight(), first).expect("the settlement of the other positions");
        small(books.settle(i, k, true, self.world.now().0.into()).expect("a position"))
    }
    fn resolves(&mut self, i: usize) {
        let ix = self.world.ix_resolve(&self.m[i]);
        self.step("ResolveMarket", &[], &[ix]);
    }
    /// The claim is paid at the ratio of proceeds to claims, both added up by the books.
    fn claims(&mut self, i: usize, k: Address) -> u64 {
        let before = self.free(k);
        let ix = self.world.ix_claim(&self.m[i], k);
        self.step("ClaimResolved", &[], &[ix]);
        self.free(k) - before
    }
    /// From a wind-down to the last claim, by anyone.
    fn ends(&mut self, i: usize) {
        let all: Vec<Address> = self.books.accounts.keys().copied().collect();
        for k in &all { if self.leg(i, *k).is_some() { self.clears(i, *k); } }
        self.resolves(i);
        for k in &all { if self.unpaid(i, *k) > 0 { self.claims(i, *k); } }
    }

    // Liquidation

    fn ix_liquidate(&self, i: usize, k: Address, mode: u8, quantity: u64, taker: &str) -> Instruction {
        let mut accounts = vec![w(dex()), w(self.m[i].market), w(k), w(quote_of(taker)), r(quote()), w(vault()), r(TOKEN)];
        if mode == 1 { accounts.extend([w(portfolio_of(taker)), rs(at(taker))]); }
        accounts.extend((0..self.m.len()).filter(|o| *o != i && self.world.position(&self.m[*o], k).is_some()).map(|o| r(self.m[o].market)));
        core_ix([&[12, mode][..], &quantity.to_le_bytes()].concat(), accounts)
    }
    /// The refreshes a liquidation needs, of every other position of the owner, and the liquidation.
    fn ixs_liquidate(&self, i: usize, k: Address, mode: u8, quantity: u64, taker: &str) -> Vec<Instruction> {
        let mut ixs: Vec<Instruction> = (0..self.m.len()).filter(|o| *o != i && self.world.position(&self.m[*o], k).is_some()).map(|o| self.world.ix_refresh(&self.m[o], k)).collect();
        ixs.push(self.ix_liquidate(i, k, mode, quantity, taker));
        ixs
    }
    /// A bankrupt position is closed against the buffer. Returns the loss its owner cannot pay, and the charge.
    fn liquidates(&mut self, i: usize, k: Address) -> (u64, u64) {
        let ixs = self.ixs_liquidate(i, k, 0, 0, "carol");
        let missing = self.missing(i, k, &ixs[..ixs.len() - 1]);
        let before = self.books.venues[i].bad_debt;
        self.step("Liquidate, mode 0", &[], &ixs);
        (missing, small(self.books.venues[i].bad_debt - before))
    }
    /// `taker` takes a position over at the mark for half a percent of its value.
    fn takes_over(&mut self, i: usize, k: Address, taker: &'static str, quantity: u64) -> u64 {
        let ixs = self.ixs_liquidate(i, k, 1, quantity, taker);
        let before = self.books.people[&at(taker)].earned;
        self.step(&format!("{taker} takes a position over"), &[taker], &ixs);
        small(self.books.people[&at(taker)].earned - before)
    }

    // Statements

    /// The whole account of one user: every item, and the wallet they add up to.
    fn statement(&mut self, user: &'static str) {
        let u = self.books.people[&at(user)].clone();
        let b = self.books.accounts.get(&portfolio_of(user)).map(|a| a.book.clone()).unwrap_or_default();
        let left = b.equity();
        let wallet = i128::from(self.world.tokens(quote_of(user)) + u.spare.map_or(0, |k| self.world.tokens(k)));
        let expected = u.start - u.paid_in + u.returned + u.redeemed + u.from_locked + u.earned + b.result() - left;
        self.note(wallet == expected, format!("{user}: start {}, paid in for shares {}, returned {}, redeemed {}, from locked shares {}, earned {}, price {}, spread {}, fees {}, haircut {}, left in the trading account {left}, wallet {wallet}{}",
            u.start, u.paid_in, u.returned, u.redeemed, u.from_locked, u.earned, b.price, b.spread, b.trade_fees + b.liquidation_fees, b.haircut, if wallet == expected { String::new() } else { format!(", expected {expected}") }));
        self.value(&format!("{user}: wallet at the end"), wallet);
    }
    /// The user has nothing left anywhere: every kind of money and of shares is zero on its own.
    fn gone(&mut self, users: &[&'static str]) {
        for user in users {
            self.statement(user);
            let own = self.books.accounts.get(&portfolio_of(user));
            let mut left = vec![("free collateral", own.map_or(0, |a| a.free)), ("locked collateral", own.map_or(0, Trading::locked)), ("unpaid profit", own.map_or(0, |a| a.sum(|l| l.unpaid))),
                ("positions", own.map_or(0, |a| a.legs.len() as N)), ("shares", (0..self.m.len()).map(|i| N::from(self.held(i, user))).sum())];
            let of = |ask: &&Ask| ask.user == at(user);
            let all = || self.books.venues.iter().map(|v| &v.shares);
            left.extend([
                ("open requests", all().flat_map(|s| s.requests.values()).filter(of).filter(|ask| ask.owed.is_none()).count() as N),
                ("receipts", all().flat_map(|s| s.requests.values()).filter(of).filter(|ask| ask.owed.is_some()).count() as N),
                ("lots", all().flat_map(|s| s.lots.values()).filter(|lot| lot.user == at(user)).count() as N),
            ]);
            let rest: Vec<String> = left.iter().filter(|(_, v)| *v != 0).map(|(name, v)| format!("{v} of {name}")).collect();
            self.note(rest.is_empty(), format!("{user} has no {} left {}", left.iter().map(|(name, _)| *name).collect::<Vec<_>>().join(", "), rest.join(", ")).trim_end());
        }
    }
    /// (equity, initial margin, amount that may leave) of a pool, before any fees are settled.
    fn pool(&self, i: usize) -> PoolValues { self.books.values(i) }
}

impl Suite {
    /// One journey as a case.
    fn journey(&mut self, name: &str, proves: &str, start: &Life, run: impl Fn(&mut Life)) -> &mut Row {
        let mut life = start.clone();
        run(&mut life);
        let (numbers, silent) = life.books.blind(&life.world, None);
        let constructed = life.world.sim.constructed();
        let row = self.sequence(name, proves, |steps| {
            steps.constructed = constructed;
            steps.transactions = life.transactions;
            for (ok, what) in &life.notes { steps.check(*ok, what); }
            steps.check(life.wrong.is_empty(), format!("every number of the programs is the one of the books after each of {} steps {}", life.audits, life.wrong.join(" | ")).trim_end());
            steps.check(silent.is_empty(), format!("one atom more in any of the {numbers} numbers of the books is reported by its name {}", silent.join(", ")).trim_end());
        });
        for (name, v) in &life.values { row.metric(name, *v); }
        row
    }
}
