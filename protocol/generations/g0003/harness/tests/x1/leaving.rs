// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One coin in two releases. Its first curve is bound to the first release and graduates after the second one
// is active; a later curve of the coin graduates into the second release. The holders and traders of the
// older market then leave it with no service running, while the newer market trades.

/// The newer market takes a new price at least this often while the older one waits.
const BETWEEN_ROUNDS: u64 = 3_000;

impl Releases {
    /// The first release with a curve of `site` that alice and bob have bound to it; the programs of the second
    /// release are deployed only and no market exists.
    fn bound_curve(site: &Site) -> Self {
        speak_for(0);
        let mut world = World::with_head(&[]);
        world.deploy_second();
        for user in LATER { world.newcomer(user, SOL); }
        world.run(|w| step_open_at(w, site));
        for (user, spend) in [("alice", 10_000_000), ("bob", 5_000_003)] { world.run(|w| step_buy(w, site, user, spend)); }
        let tables = world.sim.lookup_tables().to_vec();
        Self { lives: vec![Life::over(world, vec![])], tables, turn: 0 }
    }
    /// A fill in the newer market, at a price its own FEED publishes now.
    fn newer_trades(&mut self, buy: bool) { self.turn(1).trade(0, VERA, buy, 30_000); }
}

impl Life {
    /// What stays on the chain for market `i`: every account of it with its rent, and none that had to close.
    /// Every account of the Wrapper, Core, Adapter and Matcher of its release belongs to this one market.
    fn rent_left(&mut self, traders: &[&'static str], asked: &[(&'static str, u32)]) {
        let p = self.m[0];
        let shares = p.site.shares(0);
        let mut kept = vec![("pool", p.key), ("adapter state", p.adapter), ("matcher context", p.matcher), ("trading account of the pool", p.portfolio),
            ("deposit escrow", p.deposit_escrow), ("share escrow", p.share_escrow), ("release escrow", p.release_escrow), ("fee escrow", p.fee_escrow),
            ("end of the locked epoch", p.epoch_end(0)), ("market record", p.site.record().0), ("curve", p.site.key), ("share mint", shares)]
            .into_iter().map(|(name, k)| (name.to_string(), k)).collect::<Vec<_>>();
        kept.extend(traders.iter().map(|user| (format!("trading account of {user}"), portfolio_of(user))));
        kept.extend(HOLDERS.iter().map(|user| (format!("share account of {user}"), shares_of(user, shares))));
        let mut all = 0;
        for (name, k) in &kept {
            let (lamports, rent) = (self.world.lamports(*k), self.world.rent(self.world.data(*k).len()));
            self.note(lamports > 0 && lamports == rent, format!("{name} stays with the rent of its size"));
            self.value(&format!("rent left: {name}"), lamports);
            all += lamports;
        }
        self.value("rent left after the older market is closed", all);
        let mut gone = vec![("market".to_string(), p.market), ("curve escrow".into(), p.site.escrow()), ("curve fee escrow".into(), p.site.fee_escrow())];
        for (user, number) in asked {
            gone.extend([(format!("request of {user}"), p.request(at(user), *number).0), (format!("lot of {user}"), p.lot(at(user), *number).0)]);
        }
        for (name, k) in &gone {
            let lamports = self.world.lamports(*k);
            self.same(&format!("lamports of the closed {name}"), lamports, 0u64);
        }
        for (program, owner) in [("Wrapper", wrapper()), ("Core", core()), ("Adapter", adapter_program()), ("Matcher", matcher_program())] {
            let others: Vec<String> = self.world.sim.owned_by(&owner).into_iter().filter(|k| *k != dex() && !kept.iter().any(|(_, known)| known == k)).map(|k| k.to_string()).collect();
            self.note(others.is_empty(), format!("no other account of the older {program} is left {}", others.join(", ")).trim_end().to_string());
        }
    }
}

fn leaving_cases(s: &mut Suite) {
    s.group = "X1-LEAVE";
    let (older, newer) = (Site::new("mint B", 0), Site::new("mint B", 1));
    let mut both = Releases::bound_curve(&older);
    both.activate();

    // The older curve graduates although the head has moved.
    let world = both.world();
    world.run(|w| step_buy(w, &older, "carol", 2 * w.curve(&older).u(crv::TARGET)));
    world.pass(61);
    world.priced_at(&older, 5_000_000);
    let g = world.graduation_of(older);
    s.graduates(world, "a curve bound to the older release graduates after the activation", "The holders of a curve keep the release they bought into", &g, START, 2 * DEPTH)
        .check(world.head() == release_key(2) && world.data(older.key)[crv::RELEASE..crv::RELEASE + 32] == release_key(1).to_bytes(), "the second release is the head and the curve is bound to the first");
    let opening = Opening::usual(g.pool, world);
    both.lives[0].market(&opening);
    both.lives[0].audit("the graduation of the older curve");
    let first = both.lives[0].m[0];

    // A later curve of the same coin goes into the newer release.
    speak_for(1);
    let table = both.tables[1].clone();
    let back = both.tables[0].clone();
    let world = both.world();
    world.use_table(&table);
    world.pass(61);
    let step = step_open_at(world, &newer);
    s.step(world, "a later curve of the coin opens under the newer release", "The next release lets the coin open again although its first market lives on", &step);
    world.run(|w| step_buy(w, &newer, "fay", 200 * USDC));
    world.completes(&newer);
    world.pass(61);
    world.priced_at(&newer, 5_000_000);
    let g = world.graduation_of(newer);
    let mut expected = world.after_graduation(&g, START, 2 * DEPTH);
    let context = expected.iter_mut().find(|(k, ..)| *k == g.pool.matcher).unwrap();
    words(&mut context.1, &[(144, OTHER_SPREAD)]);
    let row = s.case(world, "the later curve of the coin graduates into the newer release", "One coin has a market in each release; the newer one is priced by the successor FEED", &g.ixs(), &[], Expect::Ok, "");
    assert!(row.out.accepted, "the graduation into the second release: {} from {}", row.out.error, row.out.program);
    row.wrote(world, &expected, &[keeper().pubkey()]);
    world.use_table(&back);
    speak_for(0);
    both.opened(&g, START);

    s.releases("the older market is left, wound down, resolved and closed while the newer one trades",
        "After the older release's publisher has stopped, only holders, traders and strangers sign and pay: a request made before the last round is executed on it, a later one never is, and everybody has their money after the resolution", &both, |both| {
        let life = both.turn(0);
        for (user, buy, quantity) in [(TESS, true, 400_000), (UMA, false, 100_000)] {
            life.trader(user, 60 * USDC);
            life.trade(0, user, buy, quantity);
        }
        both.turn(1).trader(VERA, 60 * USDC);
        both.newer_trades(false);

        // Alice asks for everything while the publisher runs. No price newer than the request exists yet.
        let life = both.turn(0);
        life.round(0);
        let request = life.asks_out(0, &Redemption { lot: 1, ..redemption("alice", life.held(0, "alice")) });
        let early = life.ix_execute(0, request);
        life.refuse("execution on a price that is older than the request", "Wrapper", 1432, &[], &[early]);

        // The last round of the older release: its publisher shows one price more and stops.
        let last = life.world.shown(&first) * 101 / 100;
        life.world.show_with(&first, last, life.depth);
        let (stopped, published) = (life.world.now().0, life.world.data(first.price()));
        life.alone = true;
        let sent = life.charged.len();
        life.round(0);

        // The same request, had nobody executed it while the round was fresh.
        let mut late = life.branch();
        late.quiet(EVIDENCE_AGE_SLOTS + 1);
        let execute = late.ix_execute(0, request);
        late.refuse("execution more than 286 slots after the last round", "Wrapper", 1433, &[], &[execute]);
        let asked = late.held(0, "alice");
        let cancel = late.world.ix_cancel(&first, at("alice"), request, None);
        late.refuse("cancellation while the request has a newer price", "Wrapper", 1435, &["alice"], &[cancel]);
        late.quiet(OUTAGE_AFTER_SLOTS);
        late.cancels(0, "alice", "alice", request);
        late.note(late.held(0, "alice") > asked, format!("alice has her shares back after {OUTAGE_AFTER_SLOTS} slots without an update"));
        life.also("too late", late);

        // Alice executes it herself on the last round, with her position in the pool still open.
        life.caller = "alice";
        let outcome = life.executes(0, "alice", request);
        life.caller = STRANGER;
        let LpOutcome::Redeemed { pay, lock, .. } = outcome else { panic!("alice on the last round: {outcome:?}") };
        life.note(pay > 0 && lock > 0, format!("alice is paid {pay} on the last round and {lock} of her shares stay locked"));
        life.value("alice: paid on the last round", pay);
        life.value("alice: shares left locked", lock);
        life.value("slots from the last round to the execution", life.world.now().0 - stopped);

        // Bob asks after the stop. No newer price will come, so the request is never executed.
        let shares = life.held(0, "bob");
        let request = life.asks_out(0, &Redemption { lot: 1, ..redemption("bob", shares) });
        let execute = life.ix_execute(0, request);
        life.refuse("execution of a request made after the last round", "Wrapper", 1432, &[], &[execute.clone()]);
        both.newer_trades(true);
        let life = both.turn(0);
        life.quiet(CANCEL_AFTER_SLOTS);
        life.refuse("execution of that request later", "Wrapper", 1432, &[], &[execute]);
        life.cancels(0, "bob", "bob", request);
        life.same("bob has his shares again", life.held(0, "bob"), shares);
        loop {
            let life = both.turn(0);
            let left = STALE_SLOTS.saturating_sub(life.age(0));
            if left == 0 { break; }
            life.quiet(left.min(BETWEEN_ROUNDS));
            both.newer_trades(false);
        }

        let life = both.turn(0);
        life.winds_down(0);
        both.newer_trades(true);
        let life = both.turn(0);
        for k in [first.portfolio, portfolio_of(TESS), portfolio_of(UMA)] { life.clears(0, k); }
        life.resolves(0);
        both.marks_resolved();
        both.newer_trades_after(VERA);

        // The winner's claim, at the ratio of proceeds to claims.
        let life = both.turn(0);
        let (profit, ratio) = (life.unpaid(0, portfolio_of(TESS)), life.books.venues[0].ratio);
        life.note(profit > 0 && life.unpaid(0, portfolio_of(UMA)) == 0, format!("tess has won {profit} and uma has no claim"));
        let due = small(floor_i(N::from(profit) * ratio[0], ratio[1]));
        let paid = life.claims(0, portfolio_of(TESS));
        life.note(paid > 0 && paid == due && life.unpaid(0, portfolio_of(TESS)) == 0, format!("tess claims {paid} of {due} due and nothing stays unpaid"));
        life.value("tess: claimed", paid);
        for user in [TESS, UMA] { let out = life.withdraw(user); life.value(&format!("{}: withdrawn", if user == TESS { "tess" } else { "uma" }), out); }
        life.settles_fees(0);
        life.settles(0);
        let locked = life.collects(0, "alice", 0, 1);
        life.note(locked > 0, format!("alice collects {locked} for her locked shares"));
        life.value("alice: collected for the locked shares", locked);
        for user in ["bob", "carol"] {
            let shares = life.held(0, user);
            let got = life.redeems_resolved(0, user, shares);
            life.value(&format!("{user}: redeemed after the resolution"), got);
        }
        life.treasury_leaves(0);

        // The fees of the curve, which the graduation left in its escrow.
        let site = first.site;
        let fees = life.world.tokens(site.fee_escrow());
        let rents = life.world.lamports(site.escrow()) + life.world.lamports(site.fee_escrow());
        let before = (life.world.tokens(treasury()), life.world.lamports(opener().pubkey()));
        life.step("SweepV1", &[], &[ix_sweep(&site)]);
        life.note(fees > 0 && life.world.tokens(treasury()) - before.0 == fees, format!("the treasury receives the {fees} of the curve's fee escrow"));
        life.same("rent of the curve's escrows returned to its payer", life.world.lamports(opener().pubkey()) - before.1, rents);
        life.value("treasury: swept from the curve", fees);

        life.gone(&[TESS, UMA, "alice", "bob", "carol"]);
        let left = life.equity(first.portfolio);
        life.same("left in the pool", left, 0);
        life.closes_market(0);
        let still = life.world.data(first.price()) == published;
        life.note(still, "the older FEED has published nothing since it stopped");

        // Fees of everything holders, traders and strangers sent to the older market.
        let (total, after) = (life.charged.iter().sum::<u64>(), life.charged[sent..].iter().sum::<u64>());
        life.same("fees the runtime charged", total, life.signatures * FEE_PER_SIGNATURE);
        life.value("transactions until the older market is closed", life.charged.len() as u64);
        life.value("network fees until the older market is closed", total);
        life.value("transactions after the publisher stopped", (life.charged.len() - sent) as u64);
        life.value("network fees after the publisher stopped", after);
        life.rent_left(&[TESS, UMA], &[("alice", 1), ("bob", 1)]);
        both.newer_trades(true);
    });
}
