// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Life in both releases at the same time, with separate books for each: two mints, and one mint that has
// a market in each release.

impl World {
    /// A round for the mint of `site` at `price` in unit 0 in the FEED of the release whose turn it is, and
    /// its price account. The successor FEED names the first one's reference until it has its own.
    fn priced_at(&mut self, site: &Site, price: u64) {
        if !self.exists(ref_key(site.mint)) { self.init_reference(site.mint); }
        let round = self.round(site.mint, 0, price);
        self.observe(&round);
        let mut take = ix_aggregate(&round);
        if feed() != key(ids::FEED) && self.data(ref_key(site.mint))[11] == 0 { take.accounts[4] = r(pda(key(ids::FEED), &[b"mfix", site.mint.as_ref()]).0); }
        self.must(&[take], &[]);
        self.init_price(site.mint, self.selected(site.mint));
    }
}

/// 9.90 in the unit of the first market.
const FALLEN: u64 = 9_900_000;

impl Life {
    /// The holder redeems half of the shares at the next round.
    fn leaves_half(&mut self, i: usize, user: &'static str) {
        let request = self.asks_out(i, &Redemption { nonce: 5, lot: 5, ..redemption(user, self.held(i, user) / 2) });
        self.round(i);
        let outcome = self.executes(i, user, request);
        self.note(matches!(outcome, LpOutcome::Redeemed { pay, .. } if pay > 0), format!("{user} redeems half of the shares while the other market is open: {outcome:?}"));
    }
    /// What that redemption had to leave locked behind the open position is paid once the position is closed.
    fn locked_half(&mut self, i: usize, user: &'static str) {
        if !self.world.exists(self.m[i].lot(at(user), 5).0) { return; }
        self.round(i);
        self.settles(i);
        let paid = self.collects(i, user, 0, 5);
        self.note(paid > 0, format!("{user} collects {paid} of the locked shares"));
    }
}

impl Releases {
    /// The curve of `site`, bound to the second release, becomes a market of it.
    fn graduates(&mut self, site: &Site, price: u64) {
        self.world().completes(site);
        self.world().pass(61);
        let (table, back) = (self.tables[1].clone(), self.tables[self.turn].clone());
        speak_for(1);
        let world = self.world();
        world.priced_at(site, price);
        world.use_table(&table);
        let g = world.graduation_of(*site);
        world.must(&g.ixs(), &[]);
        world.use_table(&back);
        speak_for(self.turn);
        // `price` counts in unit 0.
        self.opened(&g, price * 10u64.pow(g.pool.unit as u32));
    }
    /// The first market to its end: everybody leaves, it is resolved and the Register records it with the
    /// Verifier of the first release.
    fn first_market_ends(&mut self, trader: &'static str) {
        let life = self.turn(0);
        life.close(0, trader);
        life.withdraw(trader);
        life.locked_half(0, "alice");
        for user in HOLDERS { let outcome = life.leaves(0, user, 9); life.note(is_paid(outcome), format!("nothing of {user} is locked")); }
        life.settles_fees(0);
        life.treasury_leaves(0);
        life.gone(&[trader, "alice", "bob", "carol"]);
        let left = life.equity(life.m[0].portfolio);
        life.same("left in the pool", left, 0);
        life.until_overdue(0);
        life.winds_down(0);
        life.resolves(0);
        self.marks_resolved();
    }
    /// MarkResolved of the first market with the Verifier of its release, and both records in the Register.
    fn marks_resolved(&mut self) {
        let newer = self.lives[1].m[0].site.record().0;
        let life = self.turn(0);
        let p = life.m[0];
        let older = p.site.record().0;
        let (before, kept) = (life.world.data(older), life.world.data(newer));
        life.step("MarkResolved with the first release's Verifier", &[], &[ix_mark_resolved(&p.site, release_key(1), p.market, p.key)]);
        let after = life.world.data(older);
        life.note(before[9] == 0 && after[9] == 1 && u64_at(&after, 288) == life.world.now().0, "the older record says resolved, in this slot");
        life.note(!kept.is_empty() && life.world.data(newer) == kept, "the newer record is as before");
    }
    /// `trader` fills in the second market while the first one is resolved.
    fn newer_trades_after(&mut self, trader: &'static str) {
        let first = self.lives[0].m[0];
        // The market's state is read with the Core of its release.
        let resolved = self.turn(0).world.market_state(&first) == MarketState::Resolved;
        let life = self.turn(1);
        life.note(resolved, "the older market is resolved when the newer one fills again");
        life.trade(0, trader, false, 10_000);
    }
    /// Everybody leaves the second market.
    fn second_market_empties(&mut self, trader: &'static str) {
        let life = self.turn(1);
        life.close(0, trader);
        life.withdraw(trader);
        life.locked_half(0, "fay");
        for user in LATER { let outcome = life.leaves(0, user, 1); life.note(is_paid(outcome), format!("nothing of {user} is locked")); }
        life.gone(&[trader, LATER[0], LATER[1]]);
        let left = life.equity(life.m[0].portfolio);
        life.same("left in the pool", left, 0);
    }
}

fn both_markets_cases(s: &mut Suite) {
    s.group = "X1-BOTH";
    let site = site_b();
    let start = Releases::open_only();
    s.releases("two markets in two releases", "The first market trades, takes a holder out and ends while the second one opens and trades; neither release's books miss an atom", &start, |both| {
        both.activate();
        // The first release goes on as before.
        let life = both.turn(0);
        life.mark_to(0, START * 102 / 100);
        life.trade(0, TESS, true, 100_000);
        // The first purchase binds the curve to the head.
        both.world().run(|w| step_buy(w, &site, "fay", 200 * USDC));
        both.graduates(&site, 5_000_000);
        both.turn(1).trader(VERA, 60 * USDC);
        for (up, quantity) in [(103, 100_000), (99, 150_000)] {
            let life = both.turn(1);
            life.mark_to(0, START * up / 100);
            life.trade(0, VERA, false, quantity);
            let life = both.turn(0);
            life.mark_to(0, START * (up + 1) / 100);
            life.trade(0, TESS, false, quantity / 2);
        }
        let life = both.turn(0);
        life.leaves_half(0, "alice");
        let life = both.turn(1);
        life.leaves_half(0, "fay");
        both.first_market_ends(TESS);
        both.newer_trades_after(VERA);
        both.second_market_empties(VERA);
    });
}

fn one_mint_cases(s: &mut Suite) {
    s.group = "X1-MINT";
    let site = Site::new("mint A", 1);
    let mut both = Releases::alone();
    // The first market stays in its unit while the price falls to where the mint selects a finer one.
    both.turn(0).mark_to(0, FALLEN);
    let first = both.lives[0].m[0];
    let mut waiting = both.world().clone();
    waiting.pass(61);
    let open = step_open_at(&mut waiting, &site);
    s.case(&mut waiting, "a second curve of the mint under the same release", "A mint has one market per release while that market is open", &open.ixs, &[&opener()], Expect::Code("Register", 1218), "the market is neither resolved nor superseded");
    both.activate();
    let world = both.world();
    let open = step_open_at(world, &site);
    s.step(world, "a second curve of the mint under the next release", "The next release lets the mint open again although its first market lives on", &open);
    world.run(|w| step_buy(w, &site, "fay", 200 * USDC));
    both.graduates(&site, FALLEN / 10);
    let second = both.lives[1].m[0];
    let world = both.turn(0).world.clone();
    let persisted = [first, second].map(|p| (world.data(p.key).get(10).copied(), world.data(p.site.record().0).get(296..304).map(|d| u64_at(d, 0))));
    s.sequence("the units of the two markets", "Each market keeps the unit its mint selected when it opened", |steps| {
        steps.check(persisted == [(Some(1), Some(1)), (Some(2), Some(2))], &format!("pool and Register record hold unit 1 for the first market and unit 2 for the second ({persisted:?})"));
    });

    s.releases("one mint in two releases", "Each FEED publishes for the market of its release; both markets take the prices in and trade, and everybody leaves", &both, |both| {
        both.turn(1).trader(VERA, 60 * USDC);
        for (n, price) in [FALLEN, FALLEN * 102 / 100, FALLEN * 98 / 100].into_iter().enumerate() {
            for (release, own, other) in [(0, price, second), (1, price * 10, first)] {
                both.turn(release);
                speak_for(release);
                let account = price_of(1 - release, other.site.mint, other.unit);
                let kept = both.world().data(account);
                let life = both.turn(release);
                life.mark_to(0, own);
                life.note(!kept.is_empty() && life.world.data(account) == kept, "a round of this release's FEED leaves the other market's price account as it is");
            }
            both.turn(0).trade(0, TESS, n != 1, 500_000);
            both.turn(1).trade(0, VERA, n == 1, 50_000);
        }
        both.first_market_ends(TESS);
        both.newer_trades_after(VERA);
        both.second_market_empties(VERA);
    });
    let mut both = both.clone();
    speak_for(1);
    let world = both.turn(1);
    let world = &mut world.world;
    world.pass(61);
    assert!(world.exists(price_of(0, site.mint, first.unit)), "the older FEED has its price account");
    let crank = edited(&world.ix_crank(&second), |_, a| for a in a { if a.pubkey == price_of(1, site.mint, second.unit) { a.pubkey = price_of(0, site.mint, first.unit); } });
    s.case(world, "the newer market with the price account of the older FEED", "A market reads the FEED of its release only", &[crank], &[], Expect::Code("Adapter", 302), "the adapter state names the price account of the successor FEED");
    speak_for(0);
}
