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
    /// What a refusal leaves as it was: the request, the pool's records and money, and what `user` holds.
    fn as_left(&self, p: &Pool, request: Address, user: &str) -> (Vec<u8>, Vec<u8>, [u64; 6]) {
        let money = [self.capital(p), self.total(p), self.u(p.market, mkt::BUFFER), self.tokens(vault()), self.tokens(quote_of(user)), self.held(p, user)];
        (self.data(request), self.data(p.key), money)
    }
    /// An execution by somebody else is refused with the code of a request that cannot be filled, and nothing changes.
    #[track_caller]
    fn refuses_a_stranger(&mut self, p: &Pool, request: Address, user: &str) {
        let before = self.as_left(p, request, user);
        let ix = self.ix_execute(p, request);
        let out = send(self, &[], &[compute_limit(1_400_000), ix]);
        assert!(out.matches(&NOT_FILLED), "{} {}", out.error, out.program);
        assert_eq!(self.as_left(p, request, user), before);
    }
    /// `back`, the quote and the shares that went in, returns to `user`; the pool's money and supply stay.
    #[track_caller]
    fn returns(&mut self, p: &Pool, ix: Instruction, signers: &[&Keypair], request: Address, user: &str, back: (u64, u64)) {
        let (_, _, before) = self.as_left(p, request, user);
        self.ok("ExecuteLpRequest", ix, signers);
        let after = [self.capital(p), self.total(p), self.u(p.market, mkt::BUFFER), self.tokens(quote_of(user)), self.held(p, user)];
        assert_eq!(after, [before[0], before[1], before[2], before[4] + back.0, before[5] + back.1]);
        assert!(!self.exists(request));
    }
    /// Somebody else is refused; the holder gets back what went in.
    #[track_caller]
    fn stays_the_holders(&self, p: &Pool, request: Address, user: &str, back: (u64, u64)) {
        self.clone().refuses_a_stranger(p, request, user);
        let mut own = self.clone();
        let ix = own.ix_execute_by(p, user, request);
        own.returns(p, ix, &[&wallet(user)], request, user, back);
    }
    /// Somebody else is still refused at slot 1,499 after the request was made; from slot 1,500 their execution
    /// returns it.
    #[track_caller]
    fn waits_until_the_window_ends(&self, p: &Pool, request: Address, user: &str, back: (u64, u64)) {
        let made = u64_at(&self.data(request), 160);
        let mut late = self.clone();
        // A round shortly before, so that the price is no reason.
        let (now_slot, now) = late.now();
        if made + 1_300 > now_slot { late.clock(made + 1_300, now + i64::try_from(made + 1_300 - now_slot).unwrap() * 2 / 5); }
        let mark = late.mark(p);
        late.next_round(p, mark);
        late.crank(p);
        let (_, now) = late.now();
        late.clock(made + 1_499, now);
        late.refuses_a_stranger(p, request, user);
        late.clock(made + 1_500, now);
        let ix = late.ix_execute(p, request);
        late.returns(p, ix, &[], request, user, back);
    }
    /// The keeper's execution as it is, with no other to follow.
    #[track_caller]
    fn keeper_fills(&mut self, p: &Pool, request: Address) {
        let ix = self.ix_execute(p, request);
        let out = send(self, &[], &[compute_limit(1_400_000), ix]);
        assert!(out.accepted && !self.exists(request), "{} {}", out.error, out.program);
    }
}

#[test]
fn a_request_that_misses_its_limit_stays_the_holders() {
    // A deposit above its signed loss, and one below its least number of shares.
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &Deposit { max_loss: 30 * USDC, ..deposit("bob", 1_000 * USDC) });
    world.donate(&p, "alice", true, 5_000 * USDC);
    world.priced_round(&p);
    world.stays_the_holders(&p, request, "bob", (1_000 * USDC, 0));
    world.waits_until_the_window_ends(&p, request, "bob", (1_000 * USDC, 0));
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &Deposit { min_out: MAX, ..deposit("bob", 1_000 * USDC) });
    world.priced_round(&p);
    world.stays_the_holders(&p, request, "bob", (1_000 * USDC, 0));
    // A redemption below its least payment, and one that gives up more unpaid gain than signed.
    for flags in [0, TAKE_FREE] {
        let (mut world, p) = World::graduated();
        let shares = world.held(&p, "bob") / 10;
        let request = world.requests_redemption(&p, &Redemption { flags, min_out: MAX / 1_000_000, ..redemption("bob", shares) });
        world.priced_round(&p);
        world.stays_the_holders(&p, request, "bob", (0, shares));
        world.waits_until_the_window_ends(&p, request, "bob", (0, shares));
        let (mut world, p) = World::graduated();
        world.trader("tom", 100 * USDC);
        world.priced_round(&p);
        world.trade(&p, "tom", true, false, world.capacity(&p));
        let request = world.requests_redemption(&p, &Redemption { flags, max_forfeit: 0, ..redemption("bob", shares) });
        let mark = world.mark(&p);
        world.mark_to(&p, mark - mark / 1_000);
        // The fees that wait and what Core settles are in the pool before the figures are read.
        world.priced_round(&p);
        world.refresh(&p, p.portfolio);
        world.must(&[world.ix_settle_fees(&p)], &[]);
        world.stays_the_holders(&p, request, "bob", (0, shares));
        // The end of the market returns it to anybody's execution.
        world.wind_down(&p);
        let cash = (world.tokens(quote_of("bob")), world.held(&p, "bob"));
        world.keeper_fills(&p, request);
        assert_eq!((world.tokens(quote_of("bob")), world.held(&p, "bob")), (cash.0, cash.1 + shares));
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
    world.refuses_a_stranger(&p, request, "bob");
    // The pool gains money, and the same request is filled by anybody, not below what was signed.
    world.donate(&p, "alice", false, m.equity() / 100);
    world.keeper_fills(&p, request);
    assert!(world.tokens(quote_of("bob")) - cash >= least);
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
        assert!(world.u(portfolio_of("big"), pfl::IM) >= USDC, "a position needs at least one USDC of margin");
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
            pool.keeper_fills(&p, request);
            let got = pool.held(&p, "bob");
            assert!(got > 0, "pool {target}: {amount}");
            let request = pool.requests_redemption(&p, &Redemption { flags: 0, nonce: 9, ..redemption("bob", got) });
            pool.priced_round(&p);
            pool.keeper_fills(&p, request);
            assert!(had - pool.money_of("bob") <= i128::from(amount / 100), "pool {target}: {amount}");
        }
    }
}
