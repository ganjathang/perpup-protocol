// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How a trader gets collateral and profit back.

impl Life {
    fn pending(&self, i: usize, user: &str) -> u64 { self.unpaid(i, portfolio_of(user)) }
    /// Equity at the marks of now against the maintenance margin of every position.
    fn health(&self, k: Address) -> (i128, i128) {
        let (a, all) = (&self.books.accounts[&k], 0..self.m.len());
        (a.equity() + all.map(|i| self.open_result(i, k)).sum::<N>(), a.legs.iter().map(|(i, l)| self.books.venues[*i].margin(l.side, l.raw, MAINTENANCE)).sum())
    }
    fn bound_note(&mut self) {
        self.note(self.protected > 0, format!("{} transactions carry the assertions before and after their operation; one atom changed in either refuses all of it", self.protected));
        self.bound = None;
    }
    /// AssertPortfolio on the state the client was shown: position, unpaid profit, backing, closeable quantity.
    fn ix_shown(&self, books: &Shadow, i: usize, k: Address) -> Instruction {
        let shown = Claim { market: self.world.u(self.m[i].market, 8), ..books.shown(i, k) };
        // Bit 1 asks that nothing counts as closeable.
        Claim { mask: if shown.effective == 0 { 255 } else { 253 }, ..shown }.ix(&self.m[i], k)
    }
}

/// Three traders whose gain the pool and its buffer cannot pay in full, and their positions.
const PAID_SHORT: [(&str, u64); 3] = [(TESS, 140_001), (UMA, 180_001), (VERA, 279_998)];
impl Life {
    /// Their market is resolved, and nobody has claimed yet.
    fn with_a_haircut() -> Self {
        let mut l = Self::new();
        for (user, quantity) in PAID_SHORT {
            l.trader(user, 20 * USDC);
            l.trade(0, user, true, quantity);
        }
        let pool = l.m[0].portfolio;
        l.drift(0, true, |l, _| l.health(pool).0 < -4_000_000);
        let (missing, charge) = l.liquidates(0, pool);
        l.note(missing > charge && charge == 4_000_000, format!("the pool cannot pay {missing}, the buffer pays {charge}"));
        let ended = l.world.status(&l.m[0]);
        l.same("the market winds down by itself", ended, 1u8);
        for (user, _) in PAID_SHORT { l.clears(0, portfolio_of(user)); }
        l.resolves(0);
        l
    }
}

fn trader_cases(s: &mut Suite) {
    let start = Life::new();
    let mut one = start.clone();
    one.trader(TESS, 40 * USDC);
    s.group = "EXIT-ATOM";
    for (name, price) in [("a trader wins and leaves", START * 102 / 100), ("a trader loses and leaves", START * 98 / 100)] {
        s.journey(name, "Deposit, position, a new price, close and withdrawal reconcile to the atom", &one, |l| {
            l.trade(0, TESS, true, 400_000);
            l.mark_to(0, price);
            l.close(0, TESS);
            l.withdraw(TESS);
            l.gone(&[TESS]);
        });
    }

    s.group = "TRD-001";
    let mut two = start.clone();
    for user in [TESS, UMA] { two.trader(user, 20 * USDC); }
    s.journey("profit stays unpaid after a winning close", "It is paid once anyone settles the loser, and at no earlier time", &two, |l| {
        l.trade_direct(0, TESS, UMA, 0, 300_000);
        l.mark_to(0, START * 110 / 100);
        l.close(0, TESS);
        let unpaid = l.pending(0, TESS);
        l.same("unpaid after the close", unpaid, 1_500_000u64);
        l.withdraw(TESS);
        let from = l.world.now().0;
        for _ in 0..24 { l.quiet(8_900); l.round(0); }
        l.refresh(0, portfolio_of(TESS));
        let still = l.pending(0, TESS);
        l.same(&format!("unpaid after {} slots with prices", l.world.now().0 - from), still, unpaid);
        l.refresh(0, portfolio_of(UMA));
        l.refresh(0, portfolio_of(TESS));
        let rest = l.withdraw(TESS);
        l.same("paid after anyone settled the loser", rest, unpaid);
        l.close(0, UMA);
        l.withdraw(UMA);
        l.gone(&[TESS, UMA]);
    });

    s.group = "TRD-002";
    let mut four = start.clone();
    for user in [TESS, UMA, VERA, WALT] { four.trader(user, 20 * USDC); }
    s.journey("two winners wait until every loser has paid", "The money for one of them is there and is not paid before the rest arrives", &four, |l| {
        l.crank(0);
        l.trade_direct(0, TESS, UMA, 0, 200_000);
        l.trade_direct(0, VERA, WALT, 0, 200_000);
        l.mark_to(0, START * 110 / 100);
        for user in [TESS, VERA, UMA, TESS] { l.refresh(0, portfolio_of(user)); }
        let (paid_in, unpaid) = (l.market_u(0, 176), l.pending(0, TESS));
        l.note(paid_in == 1_000_000 && unpaid == 1_000_000, format!("one loser paid {paid_in} in, {unpaid} of the first winner stay unpaid"));
        for user in [WALT, TESS, VERA] { l.refresh(0, portfolio_of(user)); }
        let open = l.pending(0, TESS) + l.pending(0, VERA);
        l.same("unpaid once both losers have paid", open, 0u64);
        l.trade_direct(0, TESS, UMA, 1, 200_000);
        l.trade_direct(0, VERA, WALT, 1, 200_000);
        for user in [TESS, UMA, VERA, WALT] { l.withdraw(user); }
        l.gone(&[TESS, UMA, VERA, WALT]);
    });

    let markets = Life::with_two_markets();
    s.group = "TRD-003";
    let mut both = markets.clone();
    both.trader(TESS, 50 * USDC);
    s.journey("two markets in one trading account, one of them stale", "Close, clear, claim and withdraw, each step bound to the state the owner was shown", &both, |l| {
        l.bound = Some(TESS);
        l.trade(0, TESS, true, 200_000);
        l.trade(1, TESS, false, 200_000);
        l.mark_to(1, START * 96 / 100);
        l.mark_to(0, START * 105 / 100);
        let bare = ix_collateral(TESS, 7, USDC);
        let markets = edited(&bare, |_, a| a.extend([r(l.m[0].market), r(l.m[1].market)]));
        l.refuse("withdrawal without settling both positions", "Core", 122, &[TESS], &[markets]);
        let live = l.withdraw(TESS);
        l.value("withdrawn with both positions open", live);
        // The first market lives on; nobody updates the second.
        while l.age(1) < STALE_SLOTS { l.quiet(3_000); l.round(0); }
        l.close(0, TESS);
        l.winds_down(1);
        let middle = l.withdraw(TESS);
        l.value("withdrawn while the second market winds down", middle);
        l.ends(1);
        let rest = l.withdraw(TESS);
        l.value("withdrawn after the second market has ended", rest);
        let active = l.world.status(&l.m[0]);
        l.same("status of the first market", active, 0u8);
        l.bound_note();
        l.gone(&[TESS]);
    });

    s.group = "EXIT-MULTI";
    let mut short = markets.clone();
    short.trader(TESS, 12 * USDC);
    for (name, both) in [("a shortfall with a position in a live market", false), ("a shortfall with a position in another market that ends too", true)] {
        s.journey(name, "The other position is settled in the same transaction; without that nothing can be cleared", &short, |l| {
            let own = portfolio_of(TESS);
            l.trade(0, TESS, true, 300_000);
            l.trade(1, TESS, true, 60_000);
            l.drift(0, false, |l, _| l.equity(own) + l.open_result(0, own) < 0);
            // With both markets left alone nobody at PerpUp takes part any more.
            if both { l.alone = true; l.caller = TESS; }
            l.until_overdue(0);
            l.winds_down(0);
            let alone = l.world.ix_clear(&l.m[0], own);
            l.refuse("clearing the bankrupt position alone", "Core", 122, &[], &[alone]);
            if both { l.until_overdue(1); l.winds_down(1); } else { l.round(1); }
            let missing = l.clears(0, own);
            l.note(missing > 0, format!("the owner could not pay {missing}"));
            l.ends(0);
            if both { l.ends(1); } else { l.close(1, TESS); }
            l.withdraw(TESS);
            l.gone(&[TESS]);
        });
    }

    s.group = "EXIT-DELEVERAGED";
    let mut reduced = start.clone();
    reduced.trader(TESS, 80 * USDC);
    for user in [UMA, WALT] { reduced.trader(user, 8 * USDC); }
    s.journey("a position reduced by deleveraging", "Of one unit nothing counts any more, so anybody clears it; the part of the larger position that counts is closed against the pool", &reduced, |l| {
        let (own, loser, small_one) = (portfolio_of(TESS), portfolio_of(WALT), portfolio_of(UMA));
        l.crank(0);
        l.trade_direct(0, TESS, WALT, 0, 200_000);
        l.trade_direct(0, UMA, WALT, 0, 1);
        l.trade(0, TESS, true, 200_000);
        l.drift(0, true, |l, _| l.health(loser).0 < -100_000);
        let (missing, charge) = l.liquidates(0, loser);
        l.note(missing > 0 && charge == missing, format!("the buffer pays {charge}, the loss {WALT} cannot pay"));
        for (user, k, all, still) in [(TESS, own, 400_000, 199_999), (UMA, small_one, 1, 0)] {
            let (raw, counts) = (l.leg(0, k).unwrap().raw, l.closeable(0, k));
            l.note(raw == all && counts == still, format!("of {raw} units of {user} {counts} still count"));
        }
        let price = l.mark(0) / 100_000 * 104_000;
        l.mark_to(0, price);

        // Once the large position is closed, the unit counts again and the prepared clear must not run.
        let mut late = l.branch();
        let prepared = [late.ix_shown(&late.books, 0, small_one), late.world.ix_clear(&late.m[0], small_one)];
        late.close(0, TESS);
        let counts = late.closeable(0, small_one);
        late.same("units of uma that count after the close", counts, 1u64);
        late.refuse("the clear prepared before", "Wrapper", 1461, &[], &prepared);
        late.close(0, UMA);
        for user in [TESS, UMA] { late.withdraw(user); }
        late.gone(&[TESS, UMA, WALT]);
        l.also("the large position first", late);

        l.bound = Some(UMA);
        l.refresh(0, small_one);
        let (raw, counts) = (l.leg(0, small_one).unwrap().raw, l.closeable(0, small_one));
        l.note(raw > 0 && counts == 0, format!("before the clear: {raw} unit, {counts} counts"));
        l.clears(0, small_one);
        let left = l.leg(0, small_one).map_or(0, |l| l.raw);
        l.same("units of uma after the clear", left, 0u64);
        l.withdraw(UMA);
        l.bound = Some(TESS);
        l.close(0, TESS);
        l.withdraw(TESS);
        l.bound_note();
        l.gone(&[TESS, UMA, WALT]);
    });

    s.group = "TRD-004";
    s.journey("resolution with a haircut and a rounding remainder", "Each winner receives the exact share of the proceeds; the remainder becomes fee income", &Life::with_a_haircut(), |l| {
        // Before anybody claims: the money is what the losers paid in and the buffer added, the claims are what
        // the winners are owed, both added up by the books from the first trade on.
        let v = &l.books.venues[0];
        let ([paid_in, open], proceeds, profits) = (v.ratio, v.proceeds, v.profits);
        let owed: N = PAID_SHORT.iter().map(|(user, _)| N::from(l.pending(0, user))).sum();
        l.note(paid_in == proceeds && open == profits && open == owed && 0 < paid_in && paid_in < open, format!("before the first claim: {paid_in} of paid losses and buffer stand against {open} of profit"));
        let (stored, claims) = (l.market_u(0, 272), l.market_u(0, 280));
        l.note((N::from(stored), N::from(claims)) == (paid_in, open), format!("Core stores the ratio {stored} to {claims}"));
        let before = l.market_u(0, mkt::REWARD);
        let mut paid = 0;
        for (user, _) in PAID_SHORT {
            let profit = N::from(l.pending(0, user));
            let got = l.claims(0, portfolio_of(user));
            l.same(&format!("{user} receives the share of {profit}"), N::from(got), floor_i(profit * paid_in, open));
            paid += N::from(got);
        }
        let rest = N::from(l.market_u(0, mkt::REWARD) - before);
        l.note(rest > 0 && paid + rest == paid_in, format!("{paid} are paid, the remainder of {rest} is in the fees"));
        for (user, _) in PAID_SHORT { l.withdraw(user); }
        for user in HOLDERS { if l.held(0, user) > 0 { let shares = l.held(0, user); l.redeems_resolved(0, user, shares); } }
        l.gone(&[TESS, UMA, VERA, "alice", "bob", "carol"]);
        let left = l.equity(l.m[0].portfolio);
        l.same("left in the pool", left, 0);
    });

    s.group = "TRD-005";
    let mut both = markets.clone();
    both.trader(TESS, 10 * USDC);
    both.trader(WALT, 100 * USDC);
    s.journey("a healthy portfolio with a loss in one market and unpaid profit in another", "A takeover below half of the maintenance margin of that position, and later the closing against the buffer; paying the profit first prevents the closing (11.7)", &both, |l| {
        let own = portfolio_of(TESS);
        l.trade(0, TESS, true, 200_000);
        l.trade(1, TESS, false, 380_000);
        l.mark_to(1, START * 90 / 100);
        l.refresh(1, own);
        let unpaid = l.pending(1, TESS);
        l.value("unpaid profit in the second market", unpaid);
        // Free and locked collateral of the position, half of its margin, and what a takeover says.
        let tried = std::cell::RefCell::new(Vec::<(N, N, bool, String)>::new());
        l.drift(0, false, |l, _| {
            let out = { let mut other = l.clone(); let out = other.try_send(&[WALT], &l.ixs_liquidate(0, own, 1, 0, WALT)); assert_eq!(other.wrong, l.wrong); out };
            let leg = l.books.leg(0, own).unwrap();
            let alone = l.books.accounts[&own].free + leg.locked + leg.unpaid + l.open_result(0, own);
            tried.borrow_mut().push((alone, floor_i(l.books.venues[0].margin(leg.side, leg.raw, MAINTENANCE), 2), out.accepted, out.error));
            alone < 0
        });
        let tried = tried.into_inner();
        let (taken, refused): (Vec<_>, Vec<_>) = tried.iter().partition(|t| t.2);
        l.note(!taken.is_empty() && taken.iter().all(|t| 0 <= t.0 && t.0 < t.1), format!("{} takeovers are possible, every one below half of the margin", taken.len()));
        let healthy = |t: &&&(N, N, bool, String)| t.0 >= t.1;
        l.note(!refused.is_empty() && refused.iter().filter(healthy).all(|t| t.3.contains("116")) && refused.iter().filter(|t| !healthy(t)).all(|t| t.0 < 0 && t.3.contains("107")), format!("{} are refused: 116 from half of the margin on, 107 once a loss is missing", refused.len()));
        let (equity, need) = l.health(own);
        l.note(equity > need, format!("the portfolio is healthy: equity {equity}, maintenance margin {need}"));
        // By hand, not from the books. Two fills open the long and four the short: 169,152 of spread and
        // 29,003 of fees. The long loses 0.2 * (50 - 15.234191); the short keeps its maintenance margin locked,
        // 0.38 * 45 * 16.67 %, and what the loss exceeds the rest by is missing. The mark falls by 37 bps a step,
        // 11,274 atoms on this position, so a first shortfall lies between 1 and 11,274.
        let (spent, loss, other_leg) = (169_152 + 29_003, 6_953_162, 2_850_570);
        let mark = l.mark(0);
        l.same("mark of the losing market", mark, 15_234_191u64);
        l.same("equity of the portfolio", equity, 10_000_000 - spent - loss + 1_900_000);
        l.same("its maintenance margin", need, other_leg + 507_909);
        let mut kept = l.branch();
        let (missing, charge) = l.liquidates(0, own);
        l.note(missing > 0 && charge == missing, format!("the closing is accepted and the buffer of the pool's holders pays {charge}"));
        l.same("missing in the leg and charged to the buffer", charge, loss - (10_000_000 - spent - other_leg));
        l.same("the charge the specification states", charge, 1_887u64);
        let still = l.pending(1, TESS);
        l.same("unpaid profit the trader keeps", still, unpaid);
        // The keeper's rule: the profit is paid first.
        let pool = kept.m[1].portfolio;
        kept.refresh(1, pool);
        kept.refresh(1, own);
        for (mode, name) in [(1, "takeover"), (0, "closing against the buffer")] {
            let ixs = kept.ixs_liquidate(0, own, mode, 0, WALT);
            kept.refuse(&format!("{name} once the profit is paid"), "Core", 116, if mode == 1 { &[WALT] } else { &[] }, &ixs);
        }
        // A partial close must leave the initial margin of the rest, which this portfolio no longer has.
        kept.round(0);
        kept.refresh(0, own);
        let mut part = kept.world.ix_fill(&kept.m[0], TESS, own, false, 111_111, 1);
        let mut ixs = kept.beside(0, own, &mut part);
        ixs.push(part);
        kept.refuse("closing a part without more collateral", "Core", 107, &[TESS], &ixs);
        for l in [&mut *l, &mut kept] {
            l.stake(TESS, 10 * USDC);
            if l.leg(0, own).is_some() { l.close(0, TESS); }
            l.close(1, TESS);
            let pool = l.m[1].portfolio;
            l.refresh(1, pool);
            l.refresh(1, own);
            for user in [TESS, WALT] { l.withdraw(user); }
            l.gone(&[TESS, WALT]);
        }
        l.also("profit paid first", kept);
    });

    s.group = "TRD-006";
    let mut funded = markets.clone();
    for (user, stake) in [(TESS, 8 * USDC), (VERA, 20 * USDC), (WALT, 100 * USDC), (UMA, 100 * USDC)] { funded.trader(user, stake); }
    s.journey("unpaid profit in one market opens a position in another", "It counts as far as losses paid in there cover it, for the opening trade only (upstream #342)", &funded, |l| {
        let own = portfolio_of(TESS);
        l.trade(1, VERA, true, 100_000);
        l.trade(1, TESS, false, 300_000);
        l.mark_to(1, START * 90 / 100);
        l.round(0);
        l.refresh(1, portfolio_of(VERA));
        l.refresh(1, own);
        // The pool has not settled its loss, so the proceeds are those of one trader.
        let (unpaid, all, paid_in) = (N::from(l.pending(1, TESS)), l.books.venues[1].profits, l.books.venues[1].proceeds);
        l.note(0 < paid_in && paid_in < unpaid && unpaid == all, format!("{paid_in} are paid in for {unpaid} of profit"));
        let direct = |l: &Life, mode: u8, other: &str, quantity: N, price: u64| {
            let data = [&[11, mode][..], &small(quantity).to_le_bytes(), &price.to_le_bytes()].concat();
            core_ix(data, vec![w(dex()), w(l.m[0].market), w(own), rs(at(TESS)), w(portfolio_of(other)), rs(at(other)), r(l.m[1].market)])
        };
        // The largest position: collateral after the fee, and the gain, against the initial margin of both.
        let (have, other_leg) = { let a = &l.books.accounts[&own]; (a.own(), a.sum(|l| l.initial)) };
        let fits = |l: &Life, gain: N, q: N| {
            let v = &l.books.venues[0];
            have - fee_of(q, v.mark) + gain >= other_leg + ceil_i(value_of(q, v.mark) * INITIAL, 10_000)
        };
        let largest = |l: &Life, gain: N| { let (mut low, mut high) = (0, 1_000_000); while high - low > 1 { let q = (low + high) / 2; if fits(l, gain, q) { low = q } else { high = q } } low };
        let (alone, more) = (largest(l, 0), largest(l, paid_in));
        l.note(0 < alone && alone < more, format!("without the gain {alone} units, with it {more}"));
        let over = direct(l, 0, WALT, more + 1, 0);
        l.refuse("one unit more", "Core", 107, &[TESS, WALT], &[over]);
        let mut least = l.branch();
        let ix = direct(&least, 0, WALT, alone + 1, 0);
        least.step("the first position that needs the gain", &[TESS, WALT], &[ix]);
        l.also("one unit above", least);
        let ix = direct(l, 0, WALT, more, 0);
        l.step("the largest position", &[TESS, WALT], &[ix]);
        let out = l.ix_withdraw(TESS, 1);
        l.refuse("a withdrawal", "Core", 107, &[TESS], &[out]);
        let mark = l.mark(0);
        let below = direct(l, 2, UMA, 10_000, mark - mark / 1_000);
        l.refuse("handing a part over below the mark", "Core", 107, &[TESS, UMA], &[below]);
        let at_mark = direct(l, 2, UMA, 10_000, 0);
        l.step("handing a part over at the mark", &[TESS, UMA], &[at_mark]);
    });

    s.group = "TRD-007";
    s.journey("the takeover of a position of a healthy portfolio at half of its margin", "Refused at half of the maintenance margin of the position, rounded down, and possible with one atom less, for an even and an odd margin (upstream #366)", &both, |l| {
        let own = portfolio_of(TESS);
        l.trade(0, TESS, true, 200_000);
        l.trade(1, TESS, false, 380_000);
        l.mark_to(1, START * 90 / 100);
        l.refresh(1, own);
        // Collateral that counts for the position of market 0 alone, and its maintenance margin.
        let alone = |l: &Life| {
            let leg = l.books.leg(0, own).unwrap();
            let have = l.books.accounts[&own].free + leg.locked + leg.unpaid + l.open_result(0, own);
            (have, l.books.venues[0].margin(leg.side, leg.raw, MAINTENANCE))
        };
        let courses = std::cell::RefCell::new([None::<Life>, None]);
        l.drift(0, false, |l, _| {
            let (have, need) = alone(l);
            let (half, odd) = (floor_i(need, 2), usize::from(need % 2 == 1));
            if 0 <= have && have + 1 < half && courses.borrow()[odd].is_none() {
                let mut course = l.branch();
                let (equity, all) = course.health(own);
                course.note(equity > all, format!("the portfolio is healthy: equity {equity}, maintenance margin {all}"));
                let mut at_half = course.branch();
                at_half.stake(TESS, small(half - have));
                at_half.same("collateral of the position", alone(&at_half).0, half);
                at_half.note(2 * half + N::from(odd == 1) == need, format!("{half} is half of the margin of {need}, rounded down"));
                let ixs = at_half.ixs_liquidate(0, own, 1, 0, WALT);
                at_half.refuse("the takeover", "Core", 116, &[WALT], &ixs);
                course.also("at half of the margin", at_half);
                let mut below = course.branch();
                below.stake(TESS, small(half - have - 1));
                below.same("collateral of the position", alone(&below).0, half - 1);
                below.takes_over(0, own, WALT, 0);
                let gone = below.leg(0, own).is_none();
                below.note(gone, "the position is taken over");
                course.also("one atom below", below);
                courses.borrow_mut()[odd] = Some(course);
            }
            have < 0 || courses.borrow().iter().all(Option::is_some)
        });
        let courses = courses.into_inner();
        for (course, name) in courses.into_iter().zip(["an even margin", "an odd margin"]) {
            l.note(course.is_some(), format!("a step with {name} is found"));
            if let Some(course) = course { l.also(name, course); }
        }
    });

    s.group = "TRD-008";
    s.journey("a takeover of the position that covers its own margin while another is below", "Refused for the covering position, possible for the losing one (upstream #338)", &both, |l| {
        let own = portfolio_of(TESS);
        l.trade(0, TESS, true, 200_000);
        l.trade(1, TESS, false, 100_000);
        l.drift(0, false, |l, _| { let (equity, need) = l.health(own); equity < need });
        l.refresh(0, own);
        let (equity, need) = l.health(own);
        l.note(equity < need, format!("the portfolio is below its margin: equity {equity}, maintenance margin {need}"));
        let (have, hedge) = { let (a, leg) = (&l.books.accounts[&own], l.books.leg(1, own).unwrap()); (a.free + leg.locked + leg.unpaid, l.books.venues[1].margin(leg.side, leg.raw, MAINTENANCE)) };
        l.note(have >= hedge, format!("the other position covers its own margin: {have} against {hedge}"));
        let ixs = l.ixs_liquidate(1, own, 1, 0, WALT);
        l.refuse("the takeover of the covering position", "Core", 116, &[WALT], &ixs);
        l.takes_over(0, own, WALT, 0);
        let (losing, kept) = (l.leg(0, own).is_none(), l.leg(1, own).is_some());
        l.note(losing && kept, "the losing position is taken over and the other one stays");
    });
}
