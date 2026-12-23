// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the ways out cost in time, in USDC and in transactions.

const CROWD: [&str; 20] = ["trader 01", "trader 02", "trader 03", "trader 04", "trader 05", "trader 06", "trader 07", "trader 08", "trader 09", "trader 10",
    "trader 11", "trader 12", "trader 13", "trader 14", "trader 15", "trader 16", "trader 17", "trader 18", "trader 19", "trader 20"];

fn cost_cases(s: &mut Suite) {
    s.group = "COST-CATCH-UP";
    let mut open = Life::new();
    open.trader(TESS, 40 * USDC);
    open.trade(0, TESS, true, 200_000);
    for percent in [3, 5, 10, 20] {
        for up in [true, false] {
            let price = if up { START * (100 + percent) / 100 } else { START * (100 - percent) / 100 };
            let name = format!("a move of {percent} % {}", if up { "up" } else { "down" });
            s.journey(&name, "Updates until the mark is at the price, one every second slot, sent by the trader", &open, |l| {
                let p = l.m[0];
                l.world.show_toward(&p, price);
                l.alone = true;
                l.caller = TESS;
                let twice = l.world.ix_crank(&p);
                l.quiet(2);
                l.refuse("two updates in one transaction", "Core", 126, &[], &[twice.clone(), twice]);
                let (from, mut updates) = (l.world.now().0 - 2, 0);
                while l.mark(0) != price { if updates > 0 { l.quiet(2); } l.crank(0); updates += 1; }
                let slots = l.world.now().0 - from;
                l.value("updates", updates);
                l.value("slots", slots);
                l.value("milliseconds at 400 per slot", slots * 400);
                l.close(0, TESS);
                l.withdraw(TESS);
                l.gone(&[TESS]);
            });
        }
    }

    s.group = "COST-IN-AND-OUT";
    let mut owed = Life::new();
    owed.trader(TESS, 60 * USDC);
    owed.trade(0, TESS, true, LARGE);
    owed.leaves(0, "alice", 1);
    owed.joins(DORA);
    let mut deposit_waits = owed.clone();
    let request = deposit_waits.asks_in(0, &deposit(DORA, 100 * USDC));
    // The pool wins as the price falls, and nobody settles the trader.
    let pool = owed.m[0].portfolio;
    let mut percent = 90;
    loop {
        let mut next = deposit_waits.clone();
        next.mark_to(0, START * percent / 100);
        next.refresh(0, pool);
        let v = next.pool(0);
        if 20 * v.r > v.e + v.r { break; }
        deposit_waits = next;
        percent -= 1;
    }
    for (name, paid) in [("the profit is still unpaid when the holder leaves", false), ("the profit is paid in between", true)] {
        s.journey(&format!("in and out of a pool that is owed just under 5 %: {name}"), "What a holder loses who puts 100 USDC in and asks for everything at once", &deposit_waits, |l| {
            let v = l.pool(0);
            l.note(20 * v.r <= v.e + v.r, format!("the pool is owed {} beside an equity of {}", v.r, v.e));
            l.value("owed, in basis points", 10_000 * v.r / (v.e + v.r));
            let outcome = l.executes(0, DORA, request);
            l.note(is_deposited(outcome), "the deposit is executed");
            if paid { for k in [portfolio_of(TESS), pool] { l.refresh(0, k); } }
            let outcome = l.leaves(0, DORA, 2);
            let LpOutcome::Redeemed { pay, lock, forfeit } = outcome else { panic!("the redemption pays") };
            l.value("paid at once", pay);
            l.value("shares locked", lock);
            l.value("unpaid profit given up", forfeit);
            for k in [portfolio_of(TESS), pool] { l.refresh(0, k); }
            l.close(0, TESS);
            l.settles(0);
            let late = if lock > 0 { l.collects(0, DORA, 0, 2) } else { 0 };
            l.value("paid after the trader closed", late);
            let back = pay + late;
            if back < 100 * USDC { l.value("loss of the holder", 100 * USDC - back); } else { l.value("gain of the holder", back - 100 * USDC); }
            l.gone(&[DORA]);
        });
    }

    s.group = "COST-END";
    for count in [1usize, 5, 20] {
        let users = &CROWD[..count];
        let mut crowd = Life::new();
        for user in users { crowd.trader(user, 10 * USDC); }
        for user in users { crowd.trade(0, user, true, 20_000); }
        crowd.mark_to(0, START * 102 / 100);
        s.journey(&format!("the end of a market with {count} traders"), "Transactions and network fees until the last owner has the money", &crowd, |l| {
            l.until_overdue(0);
            l.alone = true;
            l.caller = "alice";
            let (sent, signed) = (l.transactions, l.signatures);
            l.winds_down(0);
            // The loser first; every winner then has a claim.
            l.clears(0, pool);
            for user in users { l.clears(0, portfolio_of(user)); }
            l.resolves(0);
            for user in users { l.claims(0, portfolio_of(user)); }
            l.settles_fees(0);
            let by_anyone = (l.transactions - sent, l.signatures - signed);
            l.value("transactions anybody can send", by_anyone.0);
            l.value("lamports of network fees for them", by_anyone.1 * 5_000);
            for user in users {
                l.caller = user;
                let free = l.free(portfolio_of(user));
                let ix = l.ix_withdraw(user, free);
                l.step("withdrawal", &[user], &[ix]);
            }
            for user in HOLDERS { l.caller = user; let shares = l.held(0, user); l.redeems_resolved(0, user, shares); }
            l.value("transactions until the last owner is paid", l.transactions - sent);
            l.value("lamports of network fees in total", (l.signatures - signed) * 5_000);
            l.gone(users);
            l.gone(&HOLDERS);
        });
    }

    s.group = "COST-REST";
    let mut rest = Life::new();
    for user in [TESS, UMA] { rest.trader(user, 20 * USDC); }
    rest.round(0);
    rest.trade_direct(0, TESS, UMA, 0, 200_000);
    rest.mark_to(0, START * 105 / 100);
    rest.close(0, TESS);
    rest.withdraw(TESS);
    s.journey("a trading account with a rest that is paid later", "It cannot be closed before; then collecting and closing are one signature of the owner", &rest, |l| {
        let (own, unpaid) = (portfolio_of(TESS), l.pending(0, TESS));
        l.note(unpaid > 0, format!("{unpaid} are not paid yet"));
        let close = core_ix(vec![19], vec![w(own), rs(at(TESS)), w(at(TESS))]);
        l.caller = TESS;
        l.refuse("closing with a rest", "Core", 119, &[TESS], std::slice::from_ref(&close));
        let result = l.book(own).result();
        let ixs = [l.world.ix_refresh(&l.m[0], portfolio_of(UMA)), l.world.ix_refresh(&l.m[0], own), ix_collateral(TESS, 7, unpaid), close];
        let (before, rent) = (l.world.lamports(at(TESS)), l.world.lamports(own));
        let out = l.try_send(&[TESS], &ixs);
        l.transactions += 1;
        l.note(out.accepted && !l.world.exists(own), format!("settling the loser, collecting and closing in one transaction of {} bytes and {} units", out.bytes, out.cu));
        let fee = transaction_fee(1, &ixs);
        l.same("lamports of the owner", l.world.lamports(at(TESS)), before + rent - fee);
        l.audit("the closing");
        let (start, wallet) = (i128::from(WALLET_QUOTE), l.world.tokens(quote_of(TESS)));
        l.same("wallet", wallet, start + result);
    });
}
