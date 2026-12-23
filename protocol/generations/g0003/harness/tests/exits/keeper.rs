// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool runs into a large loss: an early takeover against waiting for the bankruptcy. Then the end of
// a market and the next one of the same mint, and the exits when an account of the platform is frozen.

const HALVES: [&str; 2] = [TESS, UMA];

impl Life {
    /// The pool is short against two traders with 20 USDC each.
    fn short_pool() -> Self {
        let mut life = Self::new();
        for user in HALVES { life.trader(user, 20 * USDC); }
        for user in HALVES { life.trade(0, user, true, 300_000); }
        life
    }
    /// The loss exceeds the buffer, both winners are cleared and nothing is resolved yet.
    fn after_large_loss() -> Self {
        let mut life = Self::short_pool();
        let pool = life.m[0].portfolio;
        life.drift(0, true, |l, _| l.health(pool).0 < -4_000_000);
        life.liquidates(0, pool);
        for user in HALVES { life.clears(0, portfolio_of(user)); }
        life
    }
    fn holders_redeem_resolved(&mut self) -> u64 { HOLDERS.iter().map(|user| { let shares = self.held(0, user); self.redeems_resolved(0, user, shares) }).sum() }
    fn traders_leave(&mut self) {
        for user in HALVES { self.withdraw(user); }
        self.gone(&HALVES);
    }
}

fn keeper_cases(s: &mut Suite) {
    let short = Life::short_pool();
    let pool = short.m[0].portfolio;

    s.group = "KPR-001";
    let mut taker = short.clone();
    taker.trader(WALT, USDC);
    s.journey("takeover of the pool at the first maintenance breach", "The keeper earns the fee, the holders keep the rest, nobody loses a claim", &taker, |l| {
        let breach = |l: &Life| { let (equity, need) = l.health(pool); equity < need };
        let mut early = l.clone();
        let updates = l.drift(0, true, |l, _| breach(l));
        early.drift(0, true, |_, n| n == updates - 1);
        let mut early = Life { notes: vec![], ..early };
        let ixs = early.ixs_liquidate(0, pool, 1, 0, WALT);
        early.refuse("takeover one update before the breach", "Core", 116, &[WALT], &ixs);
        l.notes.append(&mut early.notes);
        let (mark, raw) = (l.mark(0), l.leg(0, pool).unwrap().raw);
        l.value("mark at the breach", mark);
        l.value("equity of the pool at the breach", l.health(pool).0);
        let ixs = l.ixs_liquidate(0, pool, 1, 0, WALT);
        l.refuse("takeover with 1 USDC of collateral", "Core", 107, &[WALT], &ixs);
        let need = margin(raw, mark, INITIAL) as u64;
        l.value("collateral for the whole position", need);
        let mut part = l.branch();
        let tenth = margin(raw / 10, mark, INITIAL) as u64;
        part.stake(WALT, tenth - USDC);
        part.takes_over(0, pool, WALT, raw / 10);
        let rest = part.leg(0, pool).unwrap().raw;
        part.same("units left after a tenth", rest, raw - raw / 10);
        l.also("a tenth", part);
        let mut waited = l.branch();
        l.stake(WALT, need - USDC - 1);
        l.refuse("takeover one atom short of the margin", "Core", 107, &[WALT], &ixs);
        l.stake(WALT, 1);
        let fee = l.takes_over(0, pool, WALT, 0);
        l.value("fee of the keeper", fee);
        for user in HALVES { l.trade_direct(0, user, WALT, 1, 300_000); }
        l.traders_leave();
        l.withdraw(WALT);
        l.gone(&[WALT]);
        let outcomes = l.everyone_redeems(0);
        l.note(outcomes.into_iter().all(is_paid), "nothing of the holders is locked");
        l.gone(&HOLDERS);
        let left = l.equity(pool);
        l.same("left in the pool", left, 0);
        let more = waited.drift(0, true, |l, _| l.health(pool).0 < 0);
        waited.note(more > 0, format!("{more} updates between the breach and the bankruptcy"));
        l.also("nobody takes over", waited);
    });

    s.group = "KPR-002";
    let mut inside = short.clone();
    inside.trader(WALT, 500 * USDC);
    s.journey("a bankruptcy inside the buffer", "The buffer pays the shortfall, the winners receive everything, the market lives on", &inside, |l| {
        l.drift(0, true, |l, _| l.health(pool).0 < 0);
        let ix = l.world.ix_refresh(&l.m[0], pool);
        l.refuse("RefreshLeg of the bankrupt pool", "Core", 107, &[], &[ix]);
        let ixs = l.ixs_liquidate(0, pool, 1, 0, WALT);
        l.refuse("takeover after the bankruptcy", "Core", 107, &[WALT], &ixs);
        let (missing, charge) = l.liquidates(0, pool);
        l.note(missing > 0 && missing == charge, format!("the pool cannot pay {missing}, the buffer pays {charge}"));
        let status = l.world.status(&l.m[0]);
        l.same("status of the market", status, 0u8);
        for user in HALVES { l.clears(0, portfolio_of(user)); }
        l.traders_leave();
        l.settles_fees(0);
        l.value("fee income left for the holders", l.equity(pool));
        l.until_overdue(0);
        l.winds_down(0);
        l.resolves(0);
        l.settles_fees(0);
        l.holders_redeem_resolved();
        l.gone(&HOLDERS);
    });

    s.group = "KPR-003";
    let large = Life::after_large_loss();
    s.journey("a bankruptcy beyond the buffer", "Every winner carries the same part of the shortfall", &large, |l| {
        let (status, buffer) = (l.world.status(&l.m[0]), l.market_u(0, mkt::BUFFER));
        l.note(status == 1 && buffer == 0, "the market winds down by itself and the buffer is empty");
        l.resolves(0);
        for user in HALVES { l.claims(0, portfolio_of(user)); }
        let cuts = HALVES.map(|user| l.book(portfolio_of(user)).haircut);
        l.note(cuts[0] > 0 && (cuts[0] - cuts[1]).abs() < 10_000, format!("haircuts of {cuts:?}"));
        l.traders_leave();
        let left = l.equity(pool);
        l.same("left in the pool", left, 0);
        l.holders_redeem_resolved();
        l.gone(&HOLDERS);
    });

    s.group = "KPR-004";
    s.journey("fees settled before or after the resolution, buffer used up", "The holders receive the same in both orders; the returned buffer is zero in both", &large, |l| {
        let mut late = l.branch();
        l.settles_fees(0);
        let paid = [&mut *l, &mut late].map(|l| {
            l.resolves(0);
            for user in HALVES { l.claims(0, portfolio_of(user)); }
            l.settles_fees(0);
            l.traders_leave();
            let paid = l.holders_redeem_resolved();
            l.gone(&HOLDERS);
            paid
        });
        l.also("settled after", late);
        l.note(paid[0] > 0 && paid[0] == paid[1], format!("the holders receive {} and {}", paid[0], paid[1]));
    });

    s.group = "EXIT-RELAUNCH";
    let mut old = Life::new();
    old.trader(TESS, 60 * USDC);
    s.journey("the next market of the same mint while claims on the first are open", "The same release opens a market of a higher epoch; every old claim is paid from the first afterwards", &old, |l| {
        let first = l.m[0];
        l.trade(0, TESS, true, 400_000);
        let outcome = l.leaves(0, "alice", 1);
        l.note(is_locked(outcome), "a part of alice is locked");
        l.mark_to(0, START * 104 / 100);
        l.until_overdue(0);
        l.winds_down(0);
        for k in [portfolio_of(TESS), first.portfolio] { l.clears(0, k); }
        let release = l.world.head();
        let record = ix_mark_resolved(&first.site, release, first.market, first.key);
        l.refuse("the Register before the resolution", "Verifier", 1364, &[], std::slice::from_ref(&record));
        l.resolves(0);
        l.step("MarkResolved", &[], &[record]);
        let unpaid = l.pending(0, TESS);
        l.note(unpaid > 0, format!("tess has a claim of {unpaid} on the resolved market"));

        let site = Site::new("mint A", 1);
        l.world.pass(61);
        // Everybody signs and pays alone.
        let open = edited(&ix_open(&l.world, &site), |_, a| a[0].pubkey = at(STRANGER));
        let out = send_by(&mut l.world, &wallet(STRANGER), &[], &[open]);
        l.note(out.accepted, format!("a stranger starts the next pool {}", out.error).trim_end());
        for user in HOLDERS { l.world.creates_shares(user, site.shares(0)); }
        for (user, spend) in HOLDERS.into_iter().zip([10_000_000, 5_000_003, 2 * TARGET]) { l.world.run_by(user, |w| step_buy(w, &site, user, spend)); }
        l.world.pass(61);
        let price = l.world.u(first.reference(), 48);
        let round = l.world.round(site.mint, 0, 5_000_000);
        l.world.deliver(&round);
        l.note(price > 0 && l.world.selected(site.mint) == 1, "the mint selects the same unit again");
        let g = l.world.graduation_of(site);
        let release_now = l.world.head();
        let ixs: Vec<Instruction> = g.ixs().iter().map(|ix| edited(ix, |_, a| for a in a { if a.pubkey == keeper().pubkey() { a.pubkey = at(STRANGER); } })).collect();
        let out = send_by(&mut l.world, &wallet(STRANGER), &[], &ixs);
        l.note(out.accepted, format!("a stranger opens the market {}", out.error).trim_end());
        l.note(release == release_now && g.pool.key != first.key, "the same release, another pool");
        let second = Opening::usual(g.pool, &l.world);
        l.market(&second);
        l.audit("the second graduation");

        l.claims(0, portfolio_of(TESS));
        l.settles_fees(0);
        l.settles(0);
        l.collects(0, "alice", 0, 1);
        for user in ["bob", "carol"] { let shares = l.held(0, user); l.redeems_resolved(0, user, shares); }
        let left = l.equity(first.portfolio);
        l.same("left in the first pool", left, 0);
        l.trade(1, TESS, true, 100_000);
        l.close(1, TESS);
        l.withdraw(TESS);
        for user in HOLDERS { l.leaves(1, user, 1); }
        l.gone(&[TESS, "alice", "bob", "carol"]);
    });
}
