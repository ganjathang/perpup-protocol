// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Resolved markets, equity without shares, and the fee settlement with the returned buffer
// (sections 11.1, 11.5, 11.6 and 11.10).

impl After {
    /// No share is locked and no margin is, so the whole equity is available.
    fn resolved_redemption(&mut self, user: &str, shares: u64) -> u64 {
        self.fees();
        let v = self.values();
        let pay = floor(&[shares, v.e], &[v.a]).small().unwrap();
        let account = self.before.shares(&self.pool, user);
        self.tokens(account, "share account", shares, false);
        self.shares(-i128::from(shares));
        self.capital(quote_of(user), pay, false);
        pay
    }
    fn recovered(&mut self) -> u64 {
        self.fees();
        let (p, amount) = (self.pool, self.values().available());
        self.capital(p.fee_escrow, amount, false);
        self.treasury(amount);
        self.count(pol::OWNERLESS, amount);
        amount
    }
}

fn resolution_cases(s: &mut Suite) {
    let p = pool_a();
    redemption_cases(s, &p);
    claimed_cases(s, &p);
    resolved_order(s, &p);
    orphan_cases(s, &p);
    orphan_order(s, &p);
    fee_cases(s, &p);
    buffer_cases(s, &p);
}

fn redemption_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-RESOLVED";
    let mut world = World::graduated();
    let bob = wallet("bob");
    let held = world.balance_of(p, "bob");
    s.code(&world, "the market is Active", world.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1407, "ordinary requests serve an Active market");
    let mut winding = world.clone();
    winding.wind_down(p);
    s.code(&winding, "the market is in wind-down", winding.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1407, "the market is not resolved yet");
    world.end_market(p);
    for (name, shares) in [("zero shares", 0), ("one share more than held", held + 1)] {
        s.code(&world, name, world.ix_redeem_resolved(p, "bob", shares, 0, 1), &[&bob], 1431, "the shares come from the holder's account");
    }
    let mut frozen = world.clone();
    frozen.freeze(quote_of("bob"));
    s.code(&frozen, "a frozen quote account", frozen.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1428, "the holder names an account that can receive");
    let pay = After::new(&world, p).resolved_redemption("bob", held);
    s.code(&world, "minOut one atom above the payment", world.ix_redeem_resolved(p, "bob", held, pay + 1, 0), &[&bob], 1430, "the minimum is a floor");
    for user in ["bob", "alice", "carol"] {
        let shares = world.balance_of(p, user);
        let mut after = After::new(&world, p);
        let pay = after.resolved_redemption(user, shares);
        let ix = world.ix_redeem_resolved(p, user, shares, pay, 0);
        s.leaves(&mut world, &format!("{user} redeems everything, minOut met exactly"), "Each holder receives the part of the terminal equity", &[ix], &[&wallet(user)], &after);
    }
    let left = world.u(p.portfolio, pfl::CAPITAL);
    s.rows.last_mut().unwrap().check(left == 0, "the last shares receive the rest");

    s.group = "LP-RESOLVED (constructed)";
    let mut poor = World::graduated();
    poor.end_market(p);
    poor.must(&[poor.ix_settle_fees(p)], &[]);
    poor.patch_u64(p.portfolio, pfl::CAPITAL, 1);
    s.code(&poor, "a terminal payment of zero, not accepted", poor.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1446, "flag bit 0 accepts a payment of zero");
    let mut after = After::new(&poor, p);
    let pay = after.resolved_redemption("bob", held);
    let ix = poor.ix_redeem_resolved(p, "bob", held, 0, 1);
    s.leaves(&mut poor, "a terminal payment of zero, accepted", "The shares burn and no withdrawal is made", &[ix], &[&bob], &after);
    s.rows.last_mut().unwrap().check(pay == 0, "the payment is zero");
}

/// The pool's own profit is claimed on the way, with the same result as a separate claim.
fn claimed_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-RESOLVED";
    let (bob, tess) = (wallet("bob"), portfolio_of("tess"));
    let mut profit = World::with_pending_profit();
    profit.wind_down(p);
    profit.resolve(p, &[tess, p.portfolio]);
    let open = profit.u(p.market, mkt::TOTAL_PROFIT);
    let ix = profit.ix_redeem_resolved(p, "bob", 1_000_000, 0, 1);
    let (mut direct, mut apart) = (profit.clone(), profit);
    s.case(&mut direct, "the pool still has a claim", "The claim of the pool runs first, then the fees, then the payment", &[ix.clone()], &[&bob], Expect::Ok, "");
    if open > 0 { apart.claim(p, p.portfolio); }
    apart.must(&[ix], &[&bob]);
    let same = [p.key, p.portfolio, p.market, p.fee_escrow, quote_of("bob"), dex()].iter().all(|k| direct.data(*k) == apart.data(*k));
    s.rows.last_mut().unwrap().check(open > 0, "the pool's profit was open").check(same, "pool, portfolio, market, DEX and payment equal those after a separate claim");

    // The buffer comes back only when nobody has open profit: here the trader does.
    let mut winning = World::with_largest_long();
    winning.market_at(p, START * 11 / 10);
    winning.wind_down(p);
    winning.resolve(p, &[tess, p.portfolio]);
    let ix = winning.ix_redeem_resolved(p, "bob", 1_000_000, 0, 1);
    s.code(&winning, "somebody else still has a claim", ix.clone(), &[&bob], 1412, "the returned buffer is not known yet");
    winning.claim(p, tess);
    let mut after = After::new(&winning, p);
    after.resolved_redemption("bob", 1_000_000);
    s.leaves(&mut winning, "after the last claim of somebody else", "Every holder is paid once the market is swept", &[ix], &[&bob], &after);
}

fn resolved_order(s: &mut Suite, p: &Pool) {
    let mut world = World::graduated();
    world.end_market(p);
    let held = world.balance_of(p, "bob");
    let ix = world.ix_redeem_resolved(p, "bob", held, 1, 0);
    let (pool, portfolio, market) = (p.key, p.portfolio, p.market);
    let mut faults = prefix(&ix, 1, &[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]);
    faults.insert(1, fault(1403, "an unknown flag bit", |_, ix| ix.data[17] = 2));
    faults.push(wrote(1422, "a share account of somebody else", world.shares(p, "bob"), 32, vec![1, 2]));
    faults.push(fault(1431, "more shares than held", move |_, ix| put(&mut ix.data, 1, &(held + 1).to_le_bytes())));
    faults.push(wrote(1407, "a market in wind-down", market, mkt::STATUS, vec![1]));
    faults.push(fault(1415, "a cohort that is not settled", move |world, _| world.patch_u64(pool, pol::LOCKED, 1)));
    faults.extend(fee_faults(p).drain(..3));
    faults.push(fault(1446, "a pool without equity", move |world, _| {
        world.patch_u64(portfolio, pfl::CAPITAL, 0);
        world.patch(pool, |a| a.data[pol::BUFFER_RECORDED] = 1);
        world.patch_u64(market, mkt::REWARD, 0);
    }));
    faults.push(fault(1430, "minOut above the payment", |_, ix| put(&mut ix.data, 9, &[255; 8])));
    faults.push(wrote(1428, "a frozen destination", quote_of("bob"), 108, vec![2]));
    s.order(&world, &ix, &[&wallet("bob")], faults);
}

fn orphan_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-ORPHAN";
    let mut world = World::graduated();
    s.code(&world, "shares exist", world.ix_recover_orphan(p), &[], 1444, "the equity has owners");
    for (i, user) in ["alice", "bob", "carol"].into_iter().enumerate() {
        let shares = world.balance_of(p, user);
        let request = world.redeems(p, &Redemption { nonce: i as u32, flags: ACCEPT_ZERO | NO_LOCK, ..redemption(user, shares) });
        world = world.executable(p);
        world.executes(p, request);
    }
    s.code(&world, "no shares and no equity", world.ix_recover_orphan(p), &[], 1444, "there is nothing to recover");
    let none = world.supply(world.share_mint(p)) == 0;
    s.rows.last_mut().unwrap().check(none, "no share exists");
    let mut waiting = world.clone();
    waiting.deposits(p, &deposit("alice", 9 * USDC));
    waiting.end_market(p);
    s.code(&waiting, "a request still waits", waiting.ix_recover_orphan(p), &[], 1444, "a pending request has a claim");
    world.end_market(p);
    let mut after = After::new(&world, p);
    let amount = after.recovered();
    let ix = world.ix_recover_orphan(p);
    s.leaves(&mut world, "the returned buffer of a pool without shares", "Equity without owner goes to the treasury's part of the fee escrow", &[ix.clone()], &[], &after);
    s.rows.last_mut().unwrap().check(amount > 0, "an amount above zero");
    s.code(&world, "recovered again", ix, &[], 1444, "nothing is left");
}

fn orphan_order(s: &mut Suite, p: &Pool) {
    s.group = "LP-ORPHAN (constructed)";
    let mut world = World::graduated();
    let mint = world.share_mint(p);
    world.next_round(p, START);
    world.patch_u64(mint, 36, 0);
    let mut after = After::new(&world, p);
    after.recovered();
    let ix = world.ix_recover_orphan(p);
    s.leaves(&mut world.clone(), "equity of an Active market without shares", "Recovery works in every market state", &[ix.clone()], &[], &after);
    // The evidence, the position and the mark are asked for while the pool holds a position.
    let mut world = World::with_largest_long();
    world.patch_u64(mint, 36, 0);
    let ix = world.ix_recover_orphan(p);
    let (pool, portfolio) = (p.key, p.portfolio);
    let mut faults = prefix(&ix, 0, &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]);
    faults.push(wrote(1444, "a share", mint, 36, vec![1]));
    for (name, at) in [("locked shares", pol::LOCKED), ("a pending deposit", pol::PENDING_DEPOSIT), ("a pending redemption", pol::PENDING_REDEEM), ("owed quote", pol::OWED_QUOTE), ("owed shares", pol::OWED_SHARES)] {
        faults.push(fault(1444, name, move |world, _| world.patch_u64(pool, at, 1)));
    }
    faults.push(clock_fault(1470));
    faults.extend(evidence_faults(&world, p, 1433));
    faults.extend(position_faults(&world, p));
    faults.push(mark_fault(&world, p));
    faults.extend(fee_faults(p).drain(..3));
    // The fees of the trade already raise the held amount, before the equity is read.
    faults.push(fault(1448, "the treasury's held amount at its end", move |world, _| world.patch_u64(pool, pol::HELD, MAX)));
    faults.push(fault(1444, "no equity", move |world, _| world.patch_u64(portfolio, pfl::CAPITAL, 0)));
    s.order(&world, &ix, &[], faults);
}

impl Suite {
    fn settles_fees(&mut self, world: &mut World, p: &Pool, name: &str, proves: &str) {
        let mut after = After::new(world, p);
        after.fees();
        let ix = world.ix_settle_fees(p);
        self.leaves(world, name, proves, &[ix], &[], &after);
    }
}

fn fee_cases(s: &mut Suite, p: &Pool) {
    s.group = "FEE-CARRY";
    let mut world = World::graduated();
    s.settles_fees(&mut world, p, "no reward", "Nothing moves and the call succeeds");
    s.treasury_leaves(&world, p, "no reward");
    world.trader("tess", 1_000 * USDC);
    world.next_round(p, START);
    for (i, (buy, quantity)) in [(true, 100_003), (false, 77_777), (true, 200_001)].into_iter().enumerate() {
        world.trade(p, "tess", buy, quantity);
        let earned = world.u(p.market, mkt::REWARD);
        s.settles_fees(&mut world, p, &format!("the fees of trade {}", i + 1), "The LP part joins the pool's capital, the rest is the treasury's, the carry goes on");
        s.rows.last_mut().unwrap().check((earned > 0) == buy, "Core charges a fee for opening a position only");
        s.treasury_leaves(&world, p, &format!("the fees of trade {}", i + 1));
    }

    s.group = "FEE-HELD";
    let mut totals = World::graduated();
    totals.trader("tess", 1_000 * USDC);
    totals.next_round(p, START);
    totals.trade(p, "tess", true, 100_003);
    totals.patch_u64(p.key, pol::ACCRUED, MAX);
    totals.patch_u64(p.key, pol::PAID, MAX);
    let mut wrapped = totals.clone();
    s.settles_fees(&mut wrapped, p, "lifetime totals at their end", "They wrap and refuse nothing");
    s.treasury_leaves(&wrapped, p, "lifetime totals at their end");
    totals.patch_u64(p.key, pol::HELD, MAX);
    s.code(&totals, "the held amount at its end", totals.ix_settle_fees(p), &[], 1448, "what is outstanding is checked");
    s.treasury_leaves(&totals, p, "the held amount at its end");
    let ix = world.ix_settle_fees(p);
    let mut faults = prefix(&ix, 0, &[1, 2, 3, 4, 5, 6, 7, 8, 9]);
    faults.extend(fee_faults(p).drain(..3));
    s.order(&world, &ix, &[], faults);
}

/// The returned buffer of 11.6, and what Core sweeps beside it, which is fee income.
fn buffer_cases(s: &mut Suite, p: &Pool) {
    s.group = "FEE-BUFFER";
    let mut ended = World::graduated();
    ended.end_market(p);
    let swept = ended.clone();
    s.settles_fees(&mut ended, p, "the first settlement after the sweep", "The returned buffer is recorded once and belongs to the pool in full");
    s.treasury_leaves(&ended, p, "the first settlement after the sweep");
    s.settles_fees(&mut ended, p, "the second settlement after the sweep", "It is not recorded twice");
    s.treasury_leaves(&ended, p, "the second settlement after the sweep");
    s.group = "FEE-BUFFER (constructed)";
    let mut more = swept.clone();
    for (k, at) in [(p.market, mkt::REWARD), (dex(), dexf::VAULT), (dex(), dexf::REWARDS), (vault(), 64)] { let v = more.u(k, at) + 7; more.patch_u64(k, at, v); }
    s.settles_fees(&mut more, p, "seven atoms beside the returned buffer", "A donated remainder is fee income: only that part is split");
    s.treasury_leaves(&more, p, "seven atoms beside the returned buffer");
    let mut short = swept.clone();
    short.patch_u64(p.key, pol::BUFFER_SEED, u64::from(u32::MAX) * 1_000);
    s.settles_fees(&mut short, p, "a buffer above the reward", "It is recorded as zero with a flag, and the reward counts as fee income");
    s.treasury_leaves(&short, p, "a buffer above the reward");
    let mut charged = swept.clone();
    let debt = charged.u(p.key, pol::BUFFER_SEED);
    charged.patch_u64(p.market, mkt::BAD_DEBT, debt + 1);
    s.settles_fees(&mut charged, p, "a buffer that bad debt used up", "The returned buffer is zero and never negative");
    s.treasury_leaves(&charged, p, "a buffer that bad debt used up");
    let mut partly = swept;
    partly.patch_u64(p.market, mkt::BAD_DEBT, debt / 3);
    s.settles_fees(&mut partly, p, "a buffer that bad debt used in part", "What the debt left is the returned buffer, the rest of the reward is fee income");
    s.treasury_leaves(&partly, p, "a buffer that bad debt used in part");
}
