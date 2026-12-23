// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Exits while every service of PerpUp has stopped, and while the issuer of the quote token has frozen an
// account of the platform. In the first group nobody publishes either; the wallets of PerpUp sign nowhere.

impl Life {
    /// `tess` is long against the pool, alice has a locked part and nobody holds a position any more, except
    /// `uma` and `vera` between themselves, where `uma` wins.
    fn with_free_cohort() -> Self {
        let mut life = Self::new();
        for user in [TESS, UMA, VERA] { life.trader(user, 60 * USDC); }
        life.trade(0, TESS, true, 400_000);
        life.leaves(0, "alice", 1);
        life.close(0, TESS);
        life.trade_direct(0, UMA, VERA, 0, 200_000);
        life.mark_to(0, START * 102 / 100);
        life
    }
    /// A market closed by Core is gone; everything it still held has been settled.
    fn closes_market(&mut self, i: usize) {
        let payer = self.by().pubkey();
        let ix = edited(&self.world.ix_close_market(&self.m[i], payer), |_, a| a[1].pubkey = payer);
        self.step("CloseMarket", &[], &[ix]);
    }
}

fn alone_cases(s: &mut Suite) {
    s.group = "EXIT-NOSERVICE";
    let mut trader = Life::new();
    trader.trader(TESS, 40 * USDC);
    trader.trade(0, TESS, true, 200_000);

    s.journey("a winning trader leaves on the last round", "The owner brings the mark to the price and closes within its 60 seconds, without anybody's help", &trader, |l| {
        let p = l.m[0];
        l.world.show_toward(&p, START * 105 / 100);
        let published = l.world.now().0;
        l.alone = true;
        l.caller = TESS;
        l.close(0, TESS);
        l.value("slots from the round to the close", l.world.now().0 - published);
        let pool = p.portfolio;
        for k in [pool, portfolio_of(TESS)] { l.refresh(0, k); }
        l.withdraw(TESS);
        l.gone(&[TESS]);
    });

    s.journey("a trader without a price", "No fill is possible, a close included; from the 9,001st slot the owner ends the market alone", &trader, |l| {
        l.mark_to(0, START * 103 / 100);
        let last = l.world.now().0;
        l.alone = true;
        l.caller = TESS;
        l.quiet(EVIDENCE_AGE_SLOTS + 5);
        let own = portfolio_of(TESS);
        let fill = l.world.ix_fill(&l.m[0], TESS, own, false, 1_000, 1);
        l.refuse("a close on a round older than 60 seconds", "Matcher", 300, &[TESS], &[fill]);
        l.until_overdue(0);
        l.winds_down(0);
        l.ends(0);
        l.withdraw(TESS);
        l.value("slots from the last round to the money", l.world.now().0 - last);
        l.gone(&[TESS]);
    });

    s.journey("settlement before and after every boundary", "Refused beyond the age limit until the last claim is paid, then the locked and the ordinary shares receive the same per share", &Life::with_free_cohort(), |l| {
        l.round(0);
        l.quiet(SETTLE_AGE_SLOTS);
        let mut early = l.branch();
        early.settles(0);
        early.collects(0, "alice", 0, 1);
        early.gone(&["alice"]);
        l.also("at the age limit of the update", early);
        l.alone = true;
        l.caller = "alice";
        for (more, code) in [(1, 1471), (WIND_DOWN_AFTER_SLOTS - SETTLE_AGE_SLOTS - 1, 1471), (1, 1413)] {
            l.quiet(more);
            let age = l.age(0);
            l.not_settled(0, &format!("settlement {age} slots after the update"), code);
        }
        let mut restored = l.branch();
        restored.alone = false;
        restored.caller = STRANGER;
        restored.round(0);
        restored.settles(0);
        restored.collects(0, "alice", 0, 1);
        restored.gone(&["alice"]);
        l.also("restored by an update", restored);
        l.winds_down(0);
        l.not_settled(0, "settlement in the wind-down", 1413);
        // The loser first, so the winner has a claim that is covered.
        for user in [VERA, UMA] { l.clears(0, portfolio_of(user)); }
        l.not_settled(0, "settlement with every position cleared", 1413);
        l.resolves(0);
        let open = l.pending(0, UMA);
        l.note(open > 0, format!("uma has a claim of {open}"));
        l.not_settled(0, "settlement before the last claim", 1412);
        let shares = l.held(0, "bob");
        l.claims(0, portfolio_of(UMA));
        l.settles_fees(0);
        let ix = l.world.ix_redeem_resolved(&l.m[0], "bob", shares, 0, ACCEPT_ZERO);
        l.refuse("a redemption before the locked shares", "Wrapper", 1415, &["bob"], &[ix]);
        let v = l.pool(0);
        let paid = l.settles(0);
        l.same("the locked shares receive their part of the final equity", paid, floor(&[v.l, v.e], &[v.a + v.l]).small().unwrap());
        // The market itself can disappear before the holders come.
        l.closes_market(0);
        l.collects(0, "alice", 0, 1);
        for user in ["bob", "carol"] { let shares = l.held(0, user); l.redeems_resolved(0, user, shares); }
        for user in [TESS, UMA, VERA] { l.withdraw(user); }
        l.gone(&["alice", "bob", "carol", TESS, UMA, VERA]);
    });

    s.journey("the end of a market in one transaction", "Wind-down, clearing, resolution and claims together leave what the single steps leave", &trader, |l| {
        l.mark_to(0, START * 103 / 100);
        l.alone = true;
        l.caller = TESS;
        l.until_overdue(0);
        let own = portfolio_of(TESS);
        let pool = l.m[0].portfolio;
        let ixs = [vec![l.ix_wind_down(0)], [pool, own].map(|k| l.world.ix_clear(&l.m[0], k)).to_vec(), vec![l.world.ix_resolve(&l.m[0]), l.world.ix_claim(&l.m[0], own)]].concat();
        let (world, books) = (l.world.clone(), l.books.clone());
        l.winds_down(0);
        for k in [pool, own] { l.clears(0, k); }
        l.resolves(0);
        l.claims(0, own);
        let apart = std::mem::replace(&mut l.world, world);
        l.books = books;
        l.step("the whole end", &[], &ixs);
        let same = [pool, own, dex(), l.m[0].market].iter().all(|k| l.world.data(*k) == apart.data(*k));
        l.note(same, "every account is as after the single steps");
        l.withdraw(TESS);
        l.holders_redeem_resolved();
        l.gone(&[TESS, "alice", "bob", "carol"]);
    });

    curve_without_services(s);
    frozen_cases(s);
}

/// A curve from its opening on in plain numbers, beside the one of the programs.
struct Sold { curve: CurveV1, supply: u64 }
impl Sold {
    fn opened(site: &Site) -> Self { Self { curve: CurveV1::opened(site, opener().pubkey(), TARGET, FEE_BPS, 0, 0), supply: 0 } }
    /// What the buyer pays, fee included, and receives.
    fn buys(&mut self, spend: u64) -> (u64, u64) {
        let p = self.curve.purchase(spend).expect("a purchase");
        self.curve.bought(&p, 0);
        self.supply += p.minted;
        (p.net + p.fee, p.minted)
    }
    fn reopens(&mut self) { self.curve.0[crv::PHASE] = OPEN; }
    /// What the seller receives, and the fee.
    fn sells(&mut self, shares: u64) -> (u64, u64) {
        let s = self.curve.sale(shares, self.supply, false).expect("a sale");
        self.curve.sold(shares, self.supply, &s);
        self.supply -= shares;
        (s.out - s.fee, s.fee)
    }
}
impl Steps {
    /// `user` alone signs and pays for the sale of everything, and receives what the second curve says.
    fn sells_all(&mut self, world: &mut World, site: &Site, sold: &mut Sold, user: &'static str) -> u64 {
        let of = |w: &World| (w.tokens(quote_of(user)), w.tokens(site.fee_escrow()), w.tokens(shares_of(user, site.shares(0))));
        let before = of(world);
        let step = step_sell(world, site, user, before.2, false);
        self.step_by(world, &wallet(user), &step);
        let (after, (paid, fee)) = (of(world), sold.sells(before.2));
        self.check((after.0 - before.0, after.1 - before.1, after.2) == (paid, fee, 0), &format!("{user} signs and pays alone, sells {} shares, receives {paid} and leaves a fee of {fee}", before.2));
        self.check(world.supply(site.shares(0)) == sold.supply && world.tokens(site.escrow()) == sold.curve.u(crv::RESERVE), "supply and reserve are those of the second curve");
        paid
    }
}

/// A full curve nobody can graduate: the holders take their money back.
fn curve_without_services(s: &mut Suite) {
    let site = site_a();
    let mut world = World::with_head(&[]);
    world.run(step_open);
    let mut sold = Sold::opened(&site);
    let mut paid = [0; 3];
    for (n, (user, spend)) in HOLDERS.into_iter().zip([10_000_000, 5_000_003, 2 * TARGET]).enumerate() {
        world.creates_shares(user, site.shares(0));
        world.run_by(user, |w| step_buy(w, &site, user, spend));
        let (cost, minted) = sold.buys(spend);
        assert_eq!((WALLET_QUOTE - world.tokens(quote_of(user)), world.tokens(shares_of(user, site.shares(0)))), (cost, minted), "the purchase of {user}");
        paid[n] = cost;
    }
    s.sequence("a full pool that never opens", "After 600 seconds a holder unlocks it and every holder sells everything; only their own wallets sign and pay", |steps| {
        world.pass(599);
        let early = send_by(&mut world.clone(), &wallet("alice"), &[], &[ix_reopen(&site)]);
        steps.check(early.matches(&Expect::Code("Curve", 1181)), "599 seconds after it was full: refused with 1181");
        world.pass(1);
        let step = step_reopen(&mut world, &site);
        steps.step_by(&mut world, &wallet("alice"), &step);
        sold.reopens();
        let back = HOLDERS.map(|user| steps.sells_all(&mut world, &site, &mut sold, user));
        let fees = world.tokens(site.fee_escrow());
        steps.check(world.supply(site.shares(0)) == 0 && world.tokens(site.escrow()) == 0, "no share and no reserve is left");
        steps.check(paid.iter().sum::<u64>() == back.iter().sum::<u64>() + fees, &format!("the holders paid {paid:?}, received {back:?}, and {fees} are fees, without a missing atom"));
    });
}

fn frozen_cases(s: &mut Suite) {
    s.group = "EXIT-FROZEN";
    let mut busy = Life::new();
    busy.trader(TESS, 40 * USDC);
    busy.trade(0, TESS, true, 400_000);
    busy.leaves(0, "alice", 1);
    for user in [UMA, VERA] { busy.trader(user, 40 * USDC); }
    // Their fee is not settled yet.
    busy.trade_direct(0, UMA, VERA, 0, 100_000);
    let frozen = |l: &mut Life, k: Address, name: &str, what: &str, signers: &[&'static str], ixs: &[Instruction]| {
        let mut other = l.clone();
        other.world.freeze(k);
        let out = other.try_send(signers, ixs);
        l.wrong = other.wrong;
        l.note(!out.accepted && out.changed.is_empty(), format!("{name} is frozen, {what}: refused by {}, {}, nothing changed", out.program, out.error));
    };
    s.journey("the vault is frozen", "No money leaves any market, prices and the end of the market go on, and everything is paid after the thaw", &busy, |l| {
        l.world.freeze(vault());
        l.refresh(0, portfolio_of(TESS));
        let out = l.ix_withdraw(TESS, USDC);
        l.refuse("a withdrawal", "Token", 17, &[TESS], &[out]);
        l.mark_to(0, START * 102 / 100);
        l.until_overdue(0);
        l.winds_down(0);
        l.ends(0);
        let free = l.free(portfolio_of(TESS));
        let out = l.ix_withdraw(TESS, free);
        l.refuse("a withdrawal after the resolution", "Token", 17, &[TESS], &[out]);
        l.world.thaw(vault());
        l.withdraw(TESS);
        l.settles_fees(0);
        l.settles(0);
        l.collects(0, "alice", 0, 1);
        for user in ["bob", "carol"] { let shares = l.held(0, user); l.redeems_resolved(0, user, shares); }
        l.gone(&[TESS, "alice", "bob", "carol"]);
    });
    s.journey("an escrow of the pool is frozen", "One pool waits; after the thaw the same steps pay in full", &busy, |l| {
        let p = l.m[0];
        l.close(0, TESS);
        l.round(0);
        let settle = l.ix_settle(0);
        frozen(l, p.fee_escrow, "the fee escrow", "settlement of the locked shares", &[], std::slice::from_ref(&settle));
        frozen(l, p.release_escrow, "the release escrow", "settlement of the locked shares", &[], &[settle]);
        let ask = l.world.ix_request_deposit(&p, &deposit("bob", USDC));
        frozen(l, p.deposit_escrow, "the deposit escrow", "a new deposit", &["bob"], &[ask]);
        l.settles(0);
        let collect = l.world.ix_collect_locked(&p, "alice", 0, 1);
        frozen(l, p.release_escrow, "the release escrow", "collecting", &["alice"], &[collect]);
        l.collects(0, "alice", 0, 1);
        l.withdraw(TESS);
        l.gone(&[TESS, "alice"]);
    });

    let mut breached = Life::short_pool();
    breached.trader(WALT, 400 * USDC);
    let pool = breached.m[0].portfolio;
    breached.drift(0, true, |l, _| { let (equity, need) = l.health(pool); equity < need });
    s.journey("the vault is frozen while the pool is below its margin", "Nobody can take the position over, the loss goes on, and the takeover works again after the thaw", &breached, |l| {
        let ixs = l.ixs_liquidate(0, pool, 1, 0, WALT);
        l.world.freeze(vault());
        l.refuse("the takeover", "Token", 17, &[WALT], &ixs);
        let before = l.health(pool).0;
        let mut worse = l.branch();
        worse.drift(0, true, |l, n| n > 0 && l.health(pool).0 < 0);
        let after = worse.health(pool).0;
        worse.note(after < 0 && 0 < before, format!("the equity of the pool falls from {before} to {after}, and no takeover is left"));
        l.also("the freeze lasts", worse);
        l.world.thaw(vault());
        l.takes_over(0, pool, WALT, 0);
        for user in HALVES { l.trade_direct(0, user, WALT, 1, 300_000); }
        l.traders_leave();
        l.withdraw(WALT);
        l.gone(&[WALT]);
    });

    let site = site_a();
    let mut world = World::with_head(&[]);
    world.run(step_open);
    for user in ["alice", "bob"] { world.creates_shares(user, site.shares(0)); }
    world.run_by("alice", |w| step_buy(w, &site, "alice", 10_000_000));
    s.sequence("an escrow of a filling pool is frozen", "The holder waits; after the thaw the sale pays what the second curve says", |steps| {
        let shares = world.tokens(shares_of("alice", site.shares(0)));
        for (name, escrow) in [("reserve", site.escrow()), ("fee", site.fee_escrow())] {
            let mut frozen = world.clone();
            frozen.freeze(escrow);
            for (what, user, ix) in [("a purchase", "bob", ix_buy(&frozen, &site, "bob", 1_000_000)), ("a sale", "alice", ix_sell(&frozen, &site, "alice", shares, false))] {
                let out = send_by(&mut frozen.clone(), &wallet(user), &[], &[ix]);
                steps.check(out.matches(&Expect::Code("Token", 17)) && out.changed.is_empty(), &format!("the {name} escrow is frozen, {what}: refused by {}, {}", out.program, out.error));
                steps.transactions += 1;
            }
            frozen.thaw(escrow);
            let mut sold = Sold::opened(&site);
            sold.buys(10_000_000);
            steps.sells_all(&mut frozen, &site, &mut sold, "alice");
        }
    });
}
