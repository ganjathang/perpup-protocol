// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The SOL every action of a user needs, and what of it comes back. Each action is one transaction whose
// fee payer is the person who acts; what others pay is sent by the helper.

/// Everything `user` has spent and got back in SOL since `start`.
struct Purse { start: u64, fees: u64 }
impl Purse {
    fn of(world: &World) -> Self { Self { start: world.lamports(at(DORA)), fees: 0 } }
}

impl Suite {
    /// An action of the user; `by_account` are the lamports each named account gained (or lost).
    #[allow(clippy::too_many_arguments)]
    fn action(&mut self, world: &mut World, purse: &mut Purse, name: &str, proves: &str, ixs: &[Instruction], names: &Names, by_account: &[(&str, i128)]) {
        let flow = self.paid_by(world, &dora(), name, proves, ixs, names);
        purse.fees += flow.fee;
        self.went(&flow, by_account);
    }
    /// The same with the second books beside it.
    #[allow(clippy::too_many_arguments)]
    fn acts(&mut self, b: &mut Booked, purse: &mut Purse, name: &str, proves: &str, ixs: &[Instruction], names: &Names, by_account: &[(&str, i128)]) {
        let said = b.says(ixs);
        self.action(&mut b.world, purse, name, proves, ixs, names, by_account);
        self.reconciles(b, said);
    }
    /// The same by somebody who is not the user.
    #[allow(clippy::too_many_arguments)]
    fn by_other(&mut self, world: &mut World, payer: &Keypair, name: &str, proves: &str, ixs: &[Instruction], names: &Names, by_account: &[(&str, i128)]) {
        let flow = self.paid_by(world, payer, name, proves, ixs, names);
        self.went(&flow, by_account);
    }
    fn went(&mut self, flow: &Flow, by_account: &[(&str, i128)]) {
        let others = flow.moved.iter().filter(|(n, _)| !["user", "helper", "opener"].contains(&n.as_str())).count();
        let ok = by_account.iter().all(|(name, by)| flow.of(name) == *by) && others == by_account.len();
        self.rows.last_mut().unwrap().check(ok, "exactly these accounts gained or lost the rent of their size");
    }
    /// After the last action of a journey the user has everything back but the fees and `kept`.
    fn settled_purse(&mut self, world: &World, purse: &Purse, kept: u64, what: &str) {
        let missing = purse.start - world.lamports(at(DORA));
        self.rows.last_mut().unwrap().check(missing == purse.fees + kept, &format!("since the start the user has spent the network fees and {what}")).metric("journeyFees", purse.fees).metric("journeyKept", kept);
    }
}

fn sol_cases(s: &mut Suite) {
    let p = pool_a();
    filling(s);
    starting(s);
    putting_in(s, &p);
    leaving(s, &p);
    trading_sol(s, &p);
}
fn everyone(p: &Pool, user: &str) -> Names { [user_names(user, p.site.shares(0)), pool_names(p), curve_names(&p.site)].concat() }
fn plus(world: &World, size: usize) -> i128 { world.rent(size).into() }

/// B.8: a pool that is filling.
fn filling(s: &mut Suite) {
    s.group = "SOL-FILLING";
    let (site, mint) = (site_a(), site_a().shares(0));
    let mut world = World::with_head(&[]);
    world.run(step_open);
    world.newcomer(DORA, SOL);
    let names = everyone(&pool_a(), DORA);
    let mut purse = Purse::of(&world);
    let token = plus(&world, 165);
    let ixs = [ix_share_account(DORA, mint), ix_buy(&world, &site, DORA, 50 * USDC)];
    s.action(&mut world, &mut purse, "first purchase, with the share account", "The first part in a pool costs the rent of one token account", &ixs, &names, &[("share account", token)]);
    world.pass(1);
    let ix = ix_buy(&world, &site, DORA, 20 * USDC);
    s.action(&mut world, &mut purse, "second purchase", "A second purchase costs the network fee only", &[ix], &names, &[]);
    let held = world.tokens(shares_of(DORA, mint));
    let ixs = [ix_sell(&world, &site, DORA, held, false), ix_close_tokens(DORA, shares_of(DORA, mint))];
    let mut apart = world.clone();
    s.action(&mut world, &mut purse, "sale of everything, with the closing of the share account", "The rent comes back with the last sale when the transaction closes the account", &ixs, &names, &[("share account", -token)]);
    s.settled_purse(&world, &purse, 0, "nothing else");
    let mut other = Purse::of(&apart);
    s.action(&mut apart, &mut other, "sale of everything", "A sale alone returns no rent", &ixs[..1], &names, &[]);
    s.action(&mut apart, &mut other, "closing of the empty share account", "The owner can close it at any later time", &ixs[1..], &names, &[("share account", -token)]);
}

/// B.11: starting a pool, opening its market, unlocking.
fn starting(s: &mut Suite) {
    s.group = "SOL-START";
    let site = site_a();
    let mut world = World::with_head(&[]);
    let names = everyone(&pool_a(), DORA);
    let spent = |world: &World| world.lamports(opener().pubkey());
    let start = spent(&world);
    let curve = |w: &World| vec![("curve", plus(w, w.data(site.key).len())), ("share mint", plus(w, 82)), ("curve escrow", plus(w, 165)), ("curve fee escrow", plus(w, 165))];
    let ix = ix_open(&world, &site);
    let mut opened = world.clone();
    opened.must(std::slice::from_ref(&ix), &[&opener()]);
    let mut expected = curve(&opened);
    expected.push(("mint slot", plus(&world, 160)));
    s.by_other(&mut world, &opener(), "start a coin's first pool", "The starter pays the rent of the curve, its mint, two escrows and the coin's slot", &[ix], &names, &expected);
    let first_open = start - spent(&world);
    world.fill(&site);
    // A full pool without a market can be unlocked by anyone after ten minutes.
    let mut frozen = world.clone();
    frozen.pass(600);
    s.by_other(&mut frozen, &opener(), "unlock a full pool that did not open", "Unlocking costs the network fee only", &[ix_reopen(&site)], &names, &[]);
    // The FEED's accounts of a coin are created once, by whoever publishes for it.
    let price_accounts = {
        let mut w = world.clone();
        w.init_reference(site.mint);
        let round = w.round(site.mint, 0, 5_000_000);
        w.deliver(&round);
        w.init_price(site.mint, 1);
        [ref_key(site.mint), round.record(1), round.record(2), price_key(site.mint, 1)].map(|k| w.lamports(k)).iter().sum::<u64>()
    };
    world.init_reference(site.mint);
    let round = world.round(site.mint, 0, 5_000_000);
    world.deliver(&round);
    world.init_price(site.mint, 1);
    let g = world.graduation();
    let sizes = [("pool", 640), ("market", 464), ("adapter state", 312), ("trading account of the pool", 976), ("matcher context", 1_856), ("deposit escrow", 165), ("share escrow", 165), ("release escrow", 165), ("fee escrow", 165), ("market record", 320)];
    let names: Names = names.into_iter().map(|(k, n)| (k, if k == g.pool.portfolio { "trading account of the pool".into() } else { n })).collect();
    let expected: Vec<(&str, i128)> = sizes.iter().map(|(n, size)| (*n, plus(&world, *size))).collect();
    s.by_other(&mut world, &keeper(), "open the market", "The helper pays the rent of the market's accounts", &g.ixs(), &names, &expected);
    s.rows.last_mut().unwrap().metric("rentOfThePriceAccountsBefore", price_accounts);
    let token = plus(&world, 165);
    s.by_other(&mut world, &keeper(), "sweep the curve after the market has opened", "The two escrows close and their rent goes to the starter of the pool", &[ix_sweep(&site)], &names, &[("curve escrow", -token), ("curve fee escrow", -token)]);
    let back = first_open - (start - spent(&world));
    s.rows.last_mut().unwrap().check(i128::from(back) == 2 * token, "the starter has the rent of two token accounts back").metric("starterPaid", first_open).metric("starterGotBack", back);
    // A second pool of the same coin, after the first market has ended.
    let p = g.pool;
    world.pass(1);
    world.end_market(&p);
    world.must(&[ix_mark_resolved(&site, world.head(), p.market, p.key)], &[]);
    let later = Site::new("mint A", 1);
    let names = everyone(&Pool::new(later, 1), DORA);
    let ix = ix_open(&world, &later);
    let expected = vec![("curve", plus(&world, world.data(site.key).len())), ("share mint", plus(&world, 82)), ("curve escrow", token), ("curve fee escrow", token)];
    s.by_other(&mut world, &opener(), "start a later pool of the same coin", "The coin's slot exists, so its rent is not paid again", &[ix], &names, &expected);
}

/// B.9: a request to put money into an open pool.
fn putting_in(s: &mut Suite, p: &Pool) {
    s.group = "SOL-PUT-IN";
    let mint = p.site.shares(0);
    let mut world = World::graduated();
    world.newcomer(DORA, SOL);
    let names = with_requests(p, DORA);
    let (token, request) = (plus(&world, 165), plus(&world, 208));
    let start = Purse::of(&world);
    for (name, min_out, wait) in [("completed", 0, false), ("returned", MAX, false), ("expired", 0, true)] {
        let mut world = world.clone();
        let mut purse = Purse { ..start };
        let ask = world.ix_request_deposit(p, &Deposit { min_out, ..deposit(DORA, 50 * USDC) });
        s.action(&mut world, &mut purse, &format!("ask to put in, with the share account ({name})"), "A newcomer pays the rent of the request and of the share account", &[ix_share_account(DORA, mint), ask], &names, &[("request", request), ("share account", token)]);
        let k = p.request(at(DORA), 101).0;
        if wait { world = world.aged(k, EXPIRY); } else { world = world.executable(p); }
        let ix = world.ix_execute(p, keeper().pubkey(), k);
        s.by_other(&mut world, &keeper(), &format!("the request to put in is {name}"), "The rent of the request goes back to the user, whoever sends the transaction", &[ix], &names, &[("request", -request)]);
        s.settled_purse(&world, &purse, token as u64, "the rent of the share account");
        s.rows.last_mut().unwrap().check((world.tokens(shares_of(DORA, mint)) > 0) == (name == "completed"), "shares arrive only when the request is completed");
        if name != "completed" {
            s.action(&mut world, &mut purse, &format!("closing of the unused share account ({name})"), "The rest comes back when the user closes the account", &[ix_close_tokens(DORA, shares_of(DORA, mint))], &names, &[("share account", -token)]);
            s.settled_purse(&world, &purse, 0, "nothing else");
        }
    }
}

fn with_requests(p: &Pool, user: &str) -> Names {
    let own = |n: u32| [(p.request(at(user), n).0, "request".to_string()), (p.lot(at(user), 7).0, "lot".to_string())];
    [everyone(p, user), own(1).into(), own(101).into(), vec![(p.epoch_end(0), "epoch end".into())]].concat()
}

/// B.10: a request to leave.
fn leaving(s: &mut Suite, p: &Pool) {
    s.group = "SOL-LEAVE";
    let mint = p.site.shares(0);
    let mut base = World::graduated();
    base.newcomer(DORA, SOL);
    base.must(&[ix_share_account(DORA, mint), base.ix_request_deposit(p, &deposit(DORA, 50 * USDC))], &[&dora()]);
    base = base.executable(p);
    base.executes(p, p.request(at(DORA), 101).0);
    base.trader("tess", 1_000 * USDC);
    base.next_round(p, START);
    let mut busy = base.clone();
    busy.trade(p, "tess", true, 600_000);
    let alone = busy.clone();
    for user in HOLDERS { busy.leaves_at_once(p, user); }
    let names = with_requests(p, DORA);
    let (request, lot, end) = (plus(&base, 208), plus(&base, 104), plus(&base, 32));
    let shares = base.tokens(shares_of(DORA, mint));
    for (name, world, flags, min_out, wait) in [
        ("nothing locked, no lock allowed", &base, ACCEPT_ZERO | NO_LOCK, 0, false), ("nothing locked", &base, ACCEPT_ZERO, 0, false), ("partly locked", &busy, ACCEPT_ZERO, 0, false),
        ("returned", &base, ACCEPT_ZERO, MAX, false), ("expired", &base, ACCEPT_ZERO, 0, true),
    ] {
        let mut world = world.clone();
        let mut purse = Purse::of(&world);
        let may_lock = flags & NO_LOCK == 0;
        let ask = world.ix_request_redeem(p, &Redemption { flags, min_out, ..redemption(DORA, shares) });
        let mut expected = vec![("request", request)];
        if may_lock { expected.push(("lot", lot)); }
        s.action(&mut world, &mut purse, &format!("ask to leave ({name})"), if may_lock { "The user pays the rent of the request and of the lot that may be needed" } else { "Without a lock the user pays the rent of the request only" }, &[ask], &names, &expected);
        let k = p.request(at(DORA), 1).0;
        if wait { world = world.aged(k, EXPIRY); } else { world = world.executable(p); }
        let ix = world.ix_execute(p, keeper().pubkey(), k);
        let locked = name == "partly locked";
        let mut back = vec![("request", -request)];
        if may_lock && !locked { back.push(("lot", -lot)); }
        s.by_other(&mut world, &keeper(), &format!("the request to leave ends: {name}"), "The rent goes back to the user, except that of a lot in use", &[ix], &names, &back);
        s.settled_purse(&world, &purse, if locked { lot as u64 } else { 0 }, if locked { "the rent of the lot" } else { "nothing else" });
        if locked { locked_part(s, p, &mut world, &mut purse, &names, lot, end, "the locked part"); }
        if name == "nothing locked" {
            s.action(&mut world, &mut purse, "closing of the empty share account after leaving", "The rent of the first part comes back", &[ix_close_tokens(DORA, shares_of(DORA, mint))], &names, &[("share account", -plus(&base, 165))]);
        }
    }
    // One share atom is worth less than one atom of USDC, so a cohort of that size ends at zero.
    let mut world = alone;
    let mut purse = Purse::of(&world);
    world.must(&[world.ix_request_redeem(p, &redemption(DORA, 1))], &[&dora()]);
    world = world.executable(p);
    world.executes(p, p.request(at(DORA), 1).0);
    locked_part(s, p, &mut world, &mut purse, &names, lot, end, "a locked part that ends at zero");
    s.rows.last_mut().unwrap().check(world.tokens(quote_of(DORA)) == WALLET_QUOTE - 50 * USDC, "no USDC arrived");
}

impl World {
    /// The holder redeems what the pool can pay now and keeps the rest locked.
    fn leaves_at_once(&mut self, p: &Pool, user: &'static str) {
        let shares = self.balance_of(p, user);
        let request = self.redeems(p, &redemption(user, shares));
        *self = self.clone().executable(p);
        self.executes(p, request);
    }
}

/// The trader closes, anyone pays the cohort out, and the user collects.
#[allow(clippy::too_many_arguments)]
fn locked_part(s: &mut Suite, p: &Pool, world: &mut World, purse: &mut Purse, names: &Names, lot: i128, end: i128, what: &str) {
    let raw = world.open_position(p, portfolio_of("tess")).unwrap().raw;
    world.trade(p, "tess", false, raw);
    let ix = world.ix_settle_locked(p);
    s.by_other(world, &opener(), &format!("pay out {what}, for everyone waiting"), "Whoever sends it pays the rent of the record of this epoch", &[ix], names, &[("epoch end", end)]);
    let before = world.tokens(quote_of(DORA));
    let ix = world.ix_collect_locked(p, DORA, 0, 7);
    s.action(world, purse, &format!("collect {what}"), "Collecting closes the lot and returns its rent", &[ix], names, &[("lot", -lot)]);
    let paid = world.tokens(quote_of(DORA)) - before;
    s.settled_purse(world, purse, 0, "nothing else");
    s.rows.last_mut().unwrap().metric("paid", paid);
}

/// B.12: the trading account.
fn trading_sol(s: &mut Suite, p: &Pool) {
    s.group = "SOL-TRADE";
    let mut world = Booked::new();
    world.newcomer(DORA, SOL);
    let names = everyone(p, DORA);
    let mut purse = Purse::of(&world);
    let rent = plus(&world, 976);
    let ixs = [world.ixs_trading_account(DORA).to_vec(), vec![ix_collateral(DORA, 6, STAKE)]].concat();
    s.acts(&mut world, &mut purse, "create the trading account and pay in", "The first trade costs the rent of the trading account", &ixs, &names, &[("trading account", rent)]);
    s.sends(&mut world.clone(), "close the trading account while it holds a balance", "Only an empty account closes", &[ix_close_trading(DORA)], Expect::Code("Core", 119), "the account still holds collateral");
    let out = ix_collateral(DORA, 7, STAKE);
    s.acts(&mut world, &mut purse, "withdraw everything and close the trading account", "An empty trading account can be closed by its owner, and the rent comes back", &[out, ix_close_trading(DORA)], &names, &[("trading account", -rent)]);
    s.settled_purse(&world, &purse, 0, "nothing else");
    // Close the trade, pay the wallet and close the account with one signature.
    world.trades_again(p);
    let mut purse = Purse::of(&world);
    let quantity = world.open_position(p, portfolio_of(DORA)).unwrap().raw;
    // "At least" leaves a rest, and with a rest the account does not close.
    let mut least = closing(&world, p, DORA, quantity, false, &[], Payout::AtLeast);
    let mut later = world.clone();
    later.must(&least.ixs, &[&dora()]);
    let mut spent = Purse::of(&later);
    let rest = later.free(portfolio_of(DORA));
    least.ixs.push(ix_close_trading(DORA));
    s.sends(&mut world.clone(), "close the trade, take at least the shown amount and close the trading account", "The rest above the shown amount keeps the account open; the whole transaction fails and the trade stays", &least.ixs, Expect::Code("Core", 119), "the account still holds the rest")
        .metric("rest", rest);
    let out = ix_collateral(DORA, 7, rest);
    s.acts(&mut later, &mut spent, "take the rest of an earlier payout and close the trading account", "One later signature takes the rest and returns the rent", &[out, ix_close_trading(DORA)], &names, &[("trading account", -rent)]);
    let mut c = closing(&world, p, DORA, quantity, false, &[], Payout::Exact);
    c.ixs.push(ix_close_trading(DORA));
    s.acts(&mut world, &mut purse, "close the trade, be paid and close the trading account", "One signature ends everything and returns the rent", &c.ixs, &names, &[("trading account", -rent)]);
}
impl Booked {
    fn trades_again(&mut self, p: &Pool) {
        let mut ixs = self.ixs_trading_account(DORA).to_vec();
        ixs.push(ix_collateral(DORA, 6, STAKE));
        self.must(&ixs, &[&dora()]);
        self.opens(p, DORA, true, 4);
        self.next_round(p, START);
        self.crank(p);
    }
}
