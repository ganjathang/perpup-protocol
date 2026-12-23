// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What stands between a user and the money, how long it lasts and who can end it.

impl Life {
    /// The settlement at a fresh price, tried on a copy.
    fn would_settle(&mut self) -> Outcome { let ix = self.ix_settle(0); self.tries(&[], &[ix]) }
    /// The publisher keeps the market alive and somebody tries to settle at every round.
    fn waits(&mut self, rounds: u64) {
        let (from, mut without, mut unpaid) = (self.world.now().0, 0, 0);
        for _ in 0..rounds {
            self.quiet(8_900);
            self.round(0);
            let out = self.would_settle();
            assert!(out.matches(&Expect::Code("Wrapper", 1443)), "{} from {}", out.error, out.program);
            without += u64::from(self.pool(0).available() == 0);
            unpaid += self.unpaid(0, self.m[0].portfolio);
        }
        let slots = self.world.now().0 - from;
        self.note(true, format!("{rounds} attempts in {slots} slots failed with 1443; in {without} of them nothing at all was redeemable"));
        for (name, v) in [("slots waited", slots), ("failed attempts", rounds), ("rounds with Q = 0", without), ("unpaid pool profit, all rounds", unpaid)] { self.value(name, v); }
    }
    /// Every way out of a blocked settlement, each from the same state.
    fn ways_out(&mut self) {
        let missing = { let v = self.pool(0); v.e - v.available() };
        self.value("locked equity that is not redeemable", missing);

        let mut a = self.branch();
        a.close(0, TESS);
        a.round(0);
        a.settles(0);
        a.all_collect(0, 0);
        a.withdraw(TESS);
        a.gone(&["alice", "bob", "carol", TESS]);
        self.also("the trader closes", a);

        let mut b = self.branch();
        b.trader(UMA, 40 * USDC);
        let raw = b.leg(0, b.m[0].portfolio).unwrap().raw;
        b.trade(0, UMA, false, raw);
        let flat = b.leg(0, b.m[0].portfolio).is_none();
        b.note(flat, "the pool is flat after a third party took its side");
        b.settles(0);
        b.all_collect(0, 0);
        b.gone(&["alice", "bob", "carol"]);
        let (book, used) = (b.book(portfolio_of(UMA)).clone(), b.leg(0, portfolio_of(UMA)).unwrap());
        let locked = b.world.u(portfolio_of(UMA), used.offset + 96);
        self.also("a third party takes the side", b);
        self.value("third party: fees and spread", book.trade_fees - book.spread);
        self.value("third party: collateral locked", locked);

        let with = |life: &Self, amount: u64| {
            let mut d = life.branch();
            let request = d.asks_in(0, &deposit("alice", amount));
            d.round(0);
            d.executes(0, "alice", request);
            let out = d.would_settle();
            assert!(out.accepted || out.matches(&Expect::Code("Wrapper", 1443)), "{} from {}", out.error, out.program);
            (d, out.accepted)
        };
        let (mut low, mut high) = (1, 200 * USDC);
        assert!(with(self, high).1);
        while high - low > 1 {
            let mid = low + (high - low) / 2;
            if with(self, mid).1 { high = mid } else { low = mid }
        }
        let enough = with(self, low).1;
        self.note(!enough, format!("a deposit of {low} does not free the locked shares, {high} does"));
        self.value("smallest deposit that frees the locked shares", high);
        let mut d = with(self, high).0;
        d.settles(0);
        d.all_collect(0, 0);
        for user in ["bob", "carol"] { d.statement(user); }
        self.also("a new deposit", d);

        let mut e = self.branch();
        let last = e.world.now().0 - e.age(0);
        e.alone = true;
        e.caller = "alice";
        e.until_overdue(0);
        e.not_settled(0, "settlement once the wind-down is possible", 1413);
        e.winds_down(0);
        e.not_settled(0, "settlement in the wind-down", 1413);
        e.ends(0);
        e.settles_fees(0);
        e.settles(0);
        e.all_collect(0, 0);
        e.withdraw(TESS);
        e.gone(&["alice", "bob", "carol", TESS]);
        let slots = e.world.now().0 - last;
        let sent = e.transactions - self.transactions;
        self.also("nobody updates the price", e);
        self.value("without an operator: slots since the last price", slots);
        self.value("without an operator: transactions", sent);
    }
    /// alice has asked to redeem everything while `tess` holds a position.
    fn waiting() -> (Self, Address) {
        let mut life = Self::new();
        life.trader(TESS, 60 * USDC);
        life.trade(0, TESS, true, 200_000);
        let shares = life.held(0, "alice");
        let request = life.asks_out(0, &redemption("alice", shares));
        (life, request)
    }
    fn not_executed(&mut self, what: &str, request: Address, code: u32) {
        let ix = self.ix_execute(0, request);
        self.refuse(what, "Wrapper", code, &[], &[ix]);
    }
}

fn obstacle_cases(s: &mut Suite) {
    s.group = "OBS-001";
    s.journey("locked shares wait while the pool holds a position", "No time limit while prices continue; four ways out, one of them without anybody at PerpUp", &Life::with_locked(LARGE), |l| {
        l.not_settled(0, "settlement with the position open", 1443);
        l.waits(24);
        let early = l.ix_wind_down(0);
        l.refuse("wind-down of a live market", "Core", 105, &[], &[early]);
        l.ways_out();
    });
    s.group = "OBS-002";
    s.journey("a leftover position of one unit blocks the payout", "Waits without a limit when nobody acts, and is paid in full after each of four interventions", &Life::with_locked(LARGE), |l| {
        l.trade(0, TESS, false, LARGE - 1);
        let (raw, v) = (l.leg(0, l.m[0].portfolio).unwrap().raw, l.pool(0));
        l.note(raw == 1 && v.i == 10_000, format!("{raw} unit is left and needs {} of initial margin", v.i));
        l.waits(24);
        l.ways_out();
    });

    s.group = "OBS-003";
    let mut stays = Life::new();
    stays.trader(TESS, 60 * USDC);
    s.journey("a leftover position does not block while other holders stay", "The equity of the others covers the reserve", &stays, |l| {
        l.trade(0, TESS, true, LARGE);
        let outcome = l.leaves(0, "alice", 1);
        l.note(is_locked(outcome), "a part of alice is locked");
        l.trade(0, TESS, false, LARGE - 1);
        let raw = l.leg(0, l.m[0].portfolio).unwrap().raw;
        l.same("units left in the pool", raw, 1u64);
        l.settles(0);
        l.collects(0, "alice", 0, 1);
        l.gone(&["alice"]);
    });

    s.group = "OBS-004";
    s.journey("redeemable liquidity of zero", "The request returns the shares, or locks all of them when the holder accepts zero; both wait for the trader or a lower price", &stays, |l| {
        l.trade(0, TESS, true, LARGE);
        let pool = l.m[0].portfolio;
        while l.pool(0).available() > 0 {
            let next = l.mark(0) + START / 10;
            l.mark_to(0, next);
            l.refresh(0, pool);
        }
        let (mark, v) = (l.mark(0), l.pool(0));
        l.note(5 * v.i > v.e, format!("at {mark} five times the initial margin of {} exceed the equity of {}", v.i, v.e));
        l.value("mark at which nothing is redeemable", mark);
        let shares = l.held(0, "alice");
        let request = l.asks_out(0, &Redemption { flags: 0, ..redemption("alice", shares) });
        l.round(0);
        let outcome = l.executes(0, "alice", request);
        l.note(outcome == LpOutcome::Returned && l.held(0, "alice") == shares, "without the flag the shares come back");
        let outcome = l.leaves(0, "alice", 2);
        l.note(matches!(outcome, LpOutcome::Redeemed { pay: 0, lock, .. } if lock == shares), format!("with the flag all are locked: {outcome:?}"));
        l.not_settled(0, "settlement at this price", 1443);
        l.close(0, TESS);
        l.settles(0);
        l.collects(0, "alice", 0, 2);
        l.withdraw(TESS);
        l.gone(&["alice", TESS]);
    });

    let (waiting, request) = Life::waiting();
    let asked = waiting.world.now().0;
    s.group = "OBS-005";
    s.journey("the price goes stale before the execution, pool with a position", "Executable for a minute; a new round makes it executable again, an outage gives the shares back", &waiting, |l| {
        l.round(0);
        l.quiet(EVIDENCE_AGE_SLOTS);
        let pool = l.m[0].portfolio;
        l.refresh(0, pool);
        let mut in_time = l.branch();
        in_time.executes(0, "alice", request);
        l.also("at the slot limit of the round", in_time);
        l.quiet(1);
        l.refresh(0, pool);
        l.not_executed("execution one slot later", request, 1433);
        let mut back = l.branch();
        back.round(0);
        back.executes(0, "alice", request);
        l.also("another round", back);
        l.alone = true;
        l.caller = "alice";
        l.quiet(OUTAGE_AFTER_SLOTS - EVIDENCE_AGE_SLOTS - 2);
        let ix = l.world.ix_cancel(&l.m[0], at("alice"), request, None);
        l.refuse("own cancellation one slot before the outage", "Wrapper", 1435, &["alice"], &[ix]);
        l.quiet(1);
        l.cancels(0, "alice", "alice", request);
        l.value("slots until the shares are back", l.world.now().0 - asked);
        l.statement("alice");
    });

    s.group = "OBS-006";
    s.journey("the price goes stale before the execution, flat pool", "The old round no longer executes; the next one does", &Life::new(), |l| {
        let shares = l.held(0, "alice");
        let request = l.asks_out(0, &redemption("alice", shares));
        l.round(0);
        l.quiet(8_000);
        l.not_executed("execution 8,000 slots after the round", request, 1433);
        l.round(0);
        let outcome = l.executes(0, "alice", request);
        l.note(is_paid(outcome), "nothing is locked");
        l.gone(&["alice"]);
    });

    s.group = "OBS-007";
    s.journey("an old price postpones the wind-down", "Somebody can go on updating with the last round until it is 60 seconds old, and no longer", &Life::new(), |l| {
        l.round(0);
        let published = l.world.now().0;
        l.alone = true;
        l.caller = "alice";
        loop {
            l.quiet(5);
            let ix = l.world.ix_crank(&l.m[0]);
            if !l.tries(&[], std::slice::from_ref(&ix)).accepted {
                l.refuse("an update with a price that is too old", "Adapter", 300, &[], &[ix]);
                break;
            }
            l.crank(0);
        }
        l.value("slots an old price can still be used", l.world.now().0 - l.age(0) - published);
        l.until_overdue(0);
        l.winds_down(0);
        l.resolves(0);
        l.value("slots from the last round to the wind-down", l.world.now().0 - published);
        for user in HOLDERS { let shares = l.held(0, user); l.redeems_resolved(0, user, shares); }
        l.gone(&HOLDERS);
    });

    s.group = "OBS-008";
    s.journey("the mark has not caught up with the price", "Executable at the first update that reaches the price, with the pool settled", &waiting, |l| {
        let (p, pool) = (l.m[0], l.m[0].portfolio);
        l.world.show_toward(&p, START * 105 / 100);
        l.refresh(0, pool);
        l.not_executed("execution before the first update", request, 1418);
        let mut updates = 0;
        while l.mark(0) != START * 105 / 100 {
            l.quiet(2);
            l.crank(0);
            updates += 1;
            if updates == 1 { l.refresh(0, pool); l.not_executed("execution after one update", request, 1418); }
        }
        l.value("updates until a move of 5 % has arrived", updates);
        l.not_executed("execution with the pool not settled", request, 1417);
        l.refresh(0, pool);
        l.executes(0, "alice", request);
        l.value("slots between request and execution", l.world.now().0 - asked);
        l.statement("alice");
    });

    s.group = "OBS-009";
    s.journey("the price limit armed while a request waits", "Neither executed nor cancelled by its owner; at the return limit anybody returns it", &waiting, |l| {
        let p = l.m[0];
        l.world.pass(2);
        l.world.arm(&p);
        l.not_executed("execution while the limit is armed", request, 1432);
        l.quiet(asked + RETURN_AFTER_SLOTS - 1 - l.world.now().0);
        for (caller, code) in [("alice", 1438), ("bob", 1437)] {
            let ix = l.world.ix_cancel(&p, at(caller), request, None);
            l.refuse(&format!("{caller} cancels one slot too early"), "Wrapper", code, &[caller], &[ix]);
        }
        l.quiet(1);
        l.cancels(0, "bob", "alice", request);
        l.value("slots until the shares are back", l.world.now().0 - asked);
        l.statement("alice");
    });

    s.group = "OBS-010";
    let mut unpaid = stays.clone();
    unpaid.joins(DORA);
    s.journey("unpaid pool profit blocks the holders", "A settlement waits, a deposit returns above 5 %, and anybody ends it by settling the loser", &unpaid, |l| {
        let (pool, loser) = (l.m[0].portfolio, portfolio_of(TESS));
        l.trade(0, TESS, true, LARGE);
        let outcome = l.leaves(0, "alice", 1);
        l.note(is_locked(outcome), "a part of alice is locked");
        let into = l.asks_in(0, &deposit(DORA, 50 * USDC));
        let shares = l.held(0, "bob");
        let out = l.asks_out(0, &Redemption { max_forfeit: 0, ..redemption("bob", shares) });
        l.mark_to(0, START * 90 / 100);
        l.refresh(0, pool);
        l.value("unpaid pool profit", l.unpaid(0, pool));
        l.not_settled(0, "settlement with unpaid profit", 1442);
        let mut small = l.branch();
        let outcome = small.executes(0, DORA, into);
        small.note(is_deposited(outcome), "a deposit is executed");
        l.also("unpaid profit below 5 %", small);
        l.mark_to(0, START * 8 / 100);
        l.refresh(0, pool);
        l.value("unpaid pool profit that returns deposits", l.unpaid(0, pool));
        for (user, request) in [(DORA, into), ("bob", out)] {
            let outcome = l.executes(0, user, request);
            l.note(outcome == LpOutcome::Returned, format!("the request of {user} comes back unchanged"));
        }
        for k in [loser, pool] { l.refresh(0, k); }
        let left = l.unpaid(0, pool);
        l.same("unpaid pool profit after two settlements by anybody", left, 0u64);
        l.settles(0);
        l.collects(0, "alice", 0, 1);
        l.gone(&["alice", DORA]);
    });

    let ready = |user: &'static str| {
        let mut l = Life::new();
        l.joins(DORA);
        let request = if user == DORA { l.asks_in(0, &deposit(DORA, 100 * USDC)) } else { let shares = l.held(0, user); l.asks_out(0, &redemption(user, shares)) };
        (l, request)
    };
    s.group = "OBS-011";
    let (missing, request) = ready("alice");
    s.journey("the USDC account is missing at the payout", "The execution leaves a receipt; the owner collects it into another account", &missing, |l| {
        l.round(0);
        let to = l.opens_spare("alice");
        l.closes_tokens("alice", quote_of("alice"), to);
        l.executes(0, "alice", request);
        let ix = l.ix_collect(0, "alice", request, quote_of("alice"));
        l.refuse("collecting into the missing account", "Wrapper", 1428, &["alice"], &[ix]);
        l.collects_receipt(0, "alice", request, to);
        l.gone(&["alice"]);
    });

    s.group = "OBS-012";
    let (frozen, request) = ready("alice");
    s.journey("the USDC account is frozen at a redemption", "The execution leaves a receipt that survives the end of the market", &frozen, |l| {
        l.round(0);
        l.world.freeze(quote_of("alice"));
        let to = l.opens_spare("alice");
        l.executes(0, "alice", request);
        let ix = l.ix_collect(0, "alice", request, quote_of("alice"));
        l.refuse("collecting into the frozen account", "Wrapper", 1428, &["alice"], &[ix]);
        let mut later = l.branch();
        l.collects_receipt(0, "alice", request, to);
        l.gone(&["alice"]);
        later.until_overdue(0);
        later.winds_down(0);
        later.resolves(0);
        later.collects_receipt(0, "alice", request, to);
        later.gone(&["alice"]);
        l.also("after the resolution", later);
    });

    s.group = "OBS-013";
    let mut dearer = Life::new();
    dearer.joins(DORA);
    for user in [TESS, UMA] { dearer.trader(user, 50 * USDC); }
    dearer.round(0);
    s.journey("the USDC account is frozen while a deposit waits", "A deposit that has to go back becomes a receipt, collected in every state of the market", &dearer, |l| {
        // The least number of shares accepted is what the deposit buys now; fee income makes a share dearer.
        let v = l.pool(0);
        let least = floor(&[100 * USDC, v.a], &[v.e]).small().unwrap();
        let request = l.asks_in(0, &Deposit { min_out: least, ..deposit(DORA, 100 * USDC) });
        l.trade_direct(0, TESS, UMA, 0, 246_913);
        l.round(0);
        l.world.freeze(quote_of(DORA));
        let outcome = l.executes(0, DORA, request);
        l.note(outcome == LpOutcome::Returned, "the deposit is not executed");
        let held = l.world.tokens(l.m[0].deposit_escrow);
        l.same("held for the owner", held, 100 * USDC);
        let ix = l.ix_collect(0, DORA, request, quote_of(DORA));
        l.refuse("collecting into the frozen account", "Wrapper", 1428, &[DORA], &[ix]);
        let to = l.opens_spare(DORA);
        let collected = |l: &mut Life, state: &str| {
            let mut now = l.branch();
            now.collects_receipt(0, DORA, request, to);
            now.gone(&[DORA]);
            l.also(state, now);
        };
        collected(l, "active");
        l.until_overdue(0);
        l.winds_down(0);
        collected(l, "wind-down");
        l.ends(0);
        collected(l, "resolved");
        l.world.thaw(quote_of(DORA));
        l.collects_receipt(0, DORA, request, quote_of(DORA));
        l.gone(&[DORA]);
    });

    s.group = "OBS-014";
    let (no_shares, request) = ready(DORA);
    s.journey("the share account is missing when a deposit executes", "The shares wait as a receipt until the owner has an account again", &no_shares, |l| {
        l.round(0);
        let mint = l.world.share_mint(&l.m[0]);
        let account = shares_of(DORA, mint);
        l.pays(DORA, "dora closes the empty share account", &[ix_close_tokens(DORA, account)]);
        l.note(!l.world.exists(account), "the share account is gone");
        let LpOutcome::Deposited { minted, .. } = l.executes(0, DORA, request) else { panic!("the deposit executes") };
        l.note(!l.world.exists(account), "the execution does not create it");
        let created = l.creates_tokens(DORA, mint, "the shares of dora in pool 0");
        l.caller = DORA;
        l.collects_receipt(0, DORA, request, quote_of(DORA));
        let arrived = l.world.tokens(created);
        l.same("shares in the account dora created", arrived, minted);
        let held = l.held(0, DORA);
        l.same("shares of dora", held, minted);
        l.leaves(0, DORA, 2);
        l.gone(&[DORA]);
    });

    s.group = "KEEP-LPEXEC";
    let mut pair = Life::new();
    pair.joins(DORA);
    s.journey("a keeper executes at the first qualifying round", "The owner confirms once; whoever executes pays the network fee and nothing else", &pair, |l| {
        l.round(0);
        let shares = l.held(0, "alice");
        let requests = [(DORA, l.asks_in(0, &deposit(DORA, 100 * USDC))), ("alice", l.asks_out(0, &redemption("alice", shares)))];
        l.quiet(100);
        for (user, request) in requests { l.not_executed(&format!("the request of {user} on the round before it"), request, 1432); }
        l.round(0);
        for (user, request) in requests {
            let ix = l.ix_execute(0, request);
            let signs = ix.accounts.iter().any(|a| a.is_signer && a.pubkey == at(user));
            let before = l.world.lamports(at(STRANGER));
            l.executes(0, user, request);
            let cost = before - l.world.lamports(at(STRANGER));
            l.note(!signs && cost == transaction_fee(1, &[ix]), format!("{user} does not sign again; the keeper pays {cost} lamports, the network fee"));
        }
        l.leaves(0, DORA, 2);
        l.gone(&[DORA, "alice"]);
    });
}
