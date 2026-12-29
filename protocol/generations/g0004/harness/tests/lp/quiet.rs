// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Requests that cannot be filled as signed, and the smallest positions of a market.

const NOT_FILLED: Expect = Expect::Code("Wrapper", 1473);

fn ix_bilateral(p: &Pool, long: &str, short: &str, quantity: u64) -> Instruction {
    core_ix([&[11, 0, 0][..], &quantity.to_le_bytes(), &0u64.to_le_bytes()].concat(),
        vec![r(dex()), w(portfolio_of(long)), w(portfolio_of(short)), rs(at(long)), rs(at(short)), w(p.market)])
}

impl World {
    /// A market of a curve that raised `target`, whose shares are Alice's.
    fn market_at(target: u64, trading_fee: u16) -> (World, Pool) {
        let site = Site::with(named("mint A"), Offer { target, trading_fee, ..OFFER }, 0);
        let mut world = World::with_head(&[]);
        world.run(|w| step_open_at(w, &site));
        world.run(|w| step_buy(w, &site, "alice", 2 * target));
        world.init_reference(site.mint);
        world.round_at(&site, 5_000_000, DEPTH);
        world.init_price(site.mint, 1);
        world.publish(&site);
        world.must(&[world.ix_reserve(&site, 7)], &[]);
        world.pass(1);
        let g = world.graduation_of(site, 7);
        world.must(&g.ixs(), &[]);
        (world, g.pool)
    }
    fn ix_take_over(&self, p: &Pool, loser: &str, taker: &str) -> Vec<Instruction> {
        vec![self.ix_refresh(p, portfolio_of(loser)), core_ix([&[15][..], &MAX.to_le_bytes()].concat(),
            vec![r(dex()), w(portfolio_of(loser)), w(portfolio_of(taker)), rs(at(taker)), w(p.market)])]
    }
    /// Leaves `user` nothing but the margin.
    fn keeps_only_the_margin(&mut self, p: &Pool, user: &str) {
        let k = portfolio_of(user);
        let amount = self.u(k, pfl::CAPITAL) + self.u(k, pfl::LOCKED) - self.u(k, pfl::IM);
        let ix = core_ix([&[7][..], &amount.to_le_bytes()].concat(), vec![r(dex()), w(k), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN), r(p.market)]);
        self.must(&[ix], &[&wallet(user)]);
    }
    /// Somebody else is refused and nothing changes; the holder gets back what went in.
    #[track_caller]
    fn stays_the_holders(&self, p: &Pool, request: Address, user: &str) {
        let asked = u64_at(&self.data(request), 144);
        let deposit = self.data(request)[10] == 0 && self.data(request)[8] == 0;
        let holds = |w: &World| (w.tokens(quote_of(user)), w.held(p, user));
        let mut other = self.clone();
        let ix = other.ix_execute(p, request);
        let out = send(&mut other, &[], &[compute_limit(1_400_000), ix]);
        assert!(out.matches(&NOT_FILLED), "{} {}", out.error, out.program);
        assert_eq!((holds(&other), other.exists(request)), (holds(self), true));
        let mut own = self.clone();
        let ix = own.ix_execute_by(p, user, request);
        own.ok("ExecuteLpRequest", ix, &[&wallet(user)]);
        let back = (holds(&own).0 - holds(self).0, holds(&own).1 - holds(self).1);
        assert!(back == (asked, 0) || back == (0, asked), "{back:?} of {asked}, deposit {deposit}");
        assert!(!own.exists(request));
    }
    /// The same request at slot 1,499 after it was made, and from slot 1,500, when anybody returns it.
    #[track_caller]
    fn waits_until_the_window_ends(&self, p: &Pool, request: Address) {
        let made = u64_at(&self.data(request), 160);
        for (slot, returns) in [(1_499, false), (1_500, true)] {
            let mut late = self.clone();
            // A round shortly before, so that the price is no reason.
            let (now_slot, now) = late.now();
            if made + 1_300 > now_slot { late.clock(made + 1_300, now + i64::try_from(made + 1_300 - now_slot).unwrap() * 2 / 5); }
            let mark = late.mark(p);
            late.next_round(p, mark);
            late.crank(p);
            let (_, now) = late.now();
            late.clock(made + slot, now);
            let ix = late.ix_execute(p, request);
            let out = send(&mut late, &[], &[compute_limit(1_400_000), ix]);
            assert_eq!((out.accepted, late.exists(request)), (returns, !returns), "slot {slot}: {} {}", out.error, out.program);
        }
    }
}

#[test]
fn a_request_that_misses_its_limit_stays_the_holders() {
    // A deposit above its signed loss, and one below its least number of shares.
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &Deposit { max_loss: 30 * USDC, ..deposit("bob", 1_000 * USDC) });
    world.donate(&p, "alice", true, 5_000 * USDC);
    world.priced_round(&p);
    world.stays_the_holders(&p, request, "bob");
    world.waits_until_the_window_ends(&p, request);
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &Deposit { min_out: MAX, ..deposit("bob", 1_000 * USDC) });
    world.priced_round(&p);
    world.stays_the_holders(&p, request, "bob");
    // A redemption below its least payment, and one that gives up more unpaid gain than signed.
    for flags in [0, TAKE_FREE] {
        let (mut world, p) = World::graduated();
        let shares = world.held(&p, "bob") / 10;
        let request = world.requests_redemption(&p, &Redemption { flags, min_out: MAX / 1_000_000, ..redemption("bob", shares) });
        world.priced_round(&p);
        world.stays_the_holders(&p, request, "bob");
        world.waits_until_the_window_ends(&p, request);
        let (mut world, p) = World::graduated();
        world.trader("tom", 100 * USDC);
        world.priced_round(&p);
        world.trade(&p, "tom", true, false, world.capacity(&p));
        let request = world.requests_redemption(&p, &Redemption { flags, max_forfeit: 0, ..redemption("bob", shares) });
        let mark = world.mark(&p);
        world.mark_to(&p, mark - mark / 1_000);
        world.stays_the_holders(&p, request, "bob");
        // The end of the market returns it to anybody's execution.
        world.wind_down(&p);
        let ix = world.ix_execute(&p, request);
        world.ok("ExecuteLpRequest", ix, &[]);
        assert!(!world.exists(request));
    }
}

#[test]
fn a_waiting_request_is_filled_within_its_limit() {
    let (mut world, p) = World::graduated();
    let shares = world.held(&p, "bob") / 10;
    let m = world.money(&p);
    let gross = part(shares, m.equity(), world.total(&p));
    let least = gross - gross / 500 + 1_000;
    let request = world.requests_redemption(&p, &Redemption { min_out: least, ..redemption("bob", shares) });
    world.priced_round(&p);
    let cash = world.tokens(quote_of("bob"));
    let ix = world.ix_execute(&p, request);
    world.refused("below the least payment", ix, &[], "Wrapper", 1473);
    // The pool gains money, and the same request is filled by anybody, not below what was signed.
    world.donate(&p, "alice", false, m.equity() / 100);
    world.executes(&p, request);
    assert!(world.tokens(quote_of("bob")) - cash >= least && !world.exists(request));
}

#[test]
fn a_small_position_does_not_end_a_market() {
    let (fresh, p) = World::graduated();
    for long_loses in [true, false] {
        let mut world = fresh.clone();
        for user in ["big", "rest", "short"] { world.trader(user, 60 * USDC); }
        let mark = world.mark(&p);
        let pair = |a: &str, b: &str, q: u64| if long_loses { ix_bilateral(&p, a, b, q) } else { ix_bilateral(&p, b, a, q) };
        let quantity = part(55_000, 1_000_000, mark);
        world.must(&[compute_limit(1_400_000), pair("big", "short", quantity)], &[&wallet("big"), &wallet("short")]);
        world.must(&[compute_limit(1_400_000), pair("rest", "short", 1)], &[&wallet("rest"), &wallet("short")]);
        assert!(world.u(portfolio_of("big"), pfl::IM) >= USDC, "a position locks at least one USDC");
        world.keeps_only_the_margin(&p, "big");
        let moves: [u64; 6] = if long_loses { [90, 80, 70, 60, 50, 40] } else { [110, 120, 130, 150, 170, 190] };
        for percent in moves {
            world.mark_to(&p, mark / 100 * percent);
            let out = send(&mut world.clone(), &[], &[core_ix(vec![12], vec![r(dex()), w(portfolio_of("big")), w(p.market)])]);
            assert!(!out.accepted, "at {percent} percent");
            assert_eq!(world.status(&p), 0);
        }
    }
}

#[test]
fn the_taker_of_a_small_position_is_paid() {
    for fee in [10u16, 30, 100, 300] {
        let (mut world, p) = World::market_at(500 * USDC, fee);
        for user in ["tom", "taker"] { world.trader(user, 1_000 * USDC); }
        world.priced_round(&p);
        let mark = world.mark(&p);
        world.trade(&p, "tom", true, false, part(3_200_000, 1_000_000, mark));
        world.keeps_only_the_margin(&p, "tom");
        world.mark_to(&p, mark / 100 * 76);
        let had = world.money_of("taker");
        let ixs = world.ix_take_over(&p, "tom", "taker");
        let out = send(&mut world, &[&wallet("taker")], &ixs);
        assert!(out.accepted, "{fee}: {} {}", out.error, out.program);
        let took = world.position(&p, portfolio_of("taker")).expect("a position").raw;
        world.trade(&p, "taker", false, true, took);
        println!("[balances] taken and closed at {fee} bps: {}", world.money_of("taker") - had);
        assert!(world.money_of("taker") > had, "{fee}");
    }
}

#[test]
fn one_contract_atom_leaves_a_small_pool_usable() {
    for target in [1u64, 20, 500] {
        let (mut world, p) = World::market_at(target * USDC, 10);
        world.trader("tom", 1_000 * USDC);
        world.priced_round(&p);
        for k in [p.portfolio, portfolio_of("tom")] { world.refresh(&p, k); }
        let ix = world.ix_trade(&p, "tom", true, false, 1);
        world.must(&[compute_limit(1_400_000), ix], &[&wallet("tom")]);
        for amount in [100_000u64, USDC] {
            let mut pool = world.clone();
            let had = pool.money_of("bob");
            let request = pool.requests_deposit(&p, &Deposit { max_loss: amount * 3 / 100, ..deposit("bob", amount) });
            pool.priced_round(&p);
            pool.executes(&p, request);
            let got = pool.held(&p, "bob");
            assert!(got > 0, "pool {target}: {amount}");
            let request = pool.requests_redemption(&p, &Redemption { flags: 0, nonce: 9, ..redemption("bob", got) });
            pool.priced_round(&p);
            let ix = pool.ix_execute(&p, request);
            let out = send(&mut pool, &[], &[compute_limit(1_400_000), ix]);
            assert!(out.accepted, "pool {target}: {amount}: {} {}", out.error, out.program);
            assert!(had - pool.money_of("bob") <= i128::from(amount / 100), "pool {target}: {amount}");
        }
    }
}
