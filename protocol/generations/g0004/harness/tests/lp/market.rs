// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A pool with a position: fees, locks, prices, donations and a pool that cannot pay.

const ERR_WIND_DOWN: u32 = 1413;
const ERR_MARK: u32 = 1418;
const ERR_DEPOSIT_STALE: u32 = 1419;
const ERR_COHORT_PENDING: u32 = 1442;
const ERR_ILLIQUID: u32 = 1443;
const ERR_SETTLE_STALE: u32 = 1471;

/// A tenth below the mark at graduation.
const DOWN: u64 = 45_000_000;

impl World {
    /// Tom is long one largest opening against the pool, and the mark has moved to `price`. Fees are
    /// settled, so that the pool's money is what the next instruction reads.
    fn positioned(price: u64) -> (Self, Pool) { Self::positioned_with(&[], price) }
    fn positioned_with(replaced: &[(&str, &str)], price: u64) -> (Self, Pool) {
        let (mut world, p) = Self::graduated_with(replaced);
        world.trader("tom", 1_000 * USDC);
        world.trade(&p, "tom", true, false, world.capacity(&p));
        if price != world.mark(&p) { world.mark_to(&p, price); }
        world.must(&[world.ix_settle_fees(&p)], &[]);
        (world, p)
    }
    /// What a redemption of `shares` must give, from the values as they stand: cash paid and shares locked.
    fn redeems_for(&self, p: &Pool, shares: u64) -> (u64, u64) {
        let (m, total, ordinary) = (self.money(p), self.total(p), self.pool_supply(p));
        let cover = u128::from(shares) * u128::from(m.available()) * u128::from(total) / (u128::from(ordinary) * u128::from(m.equity()));
        let paid = u64::try_from(cover.min(u128::from(shares))).unwrap();
        (part(paid, m.equity(), total), shares - paid)
    }
    /// Tom closes; the pool and Tom are settled.
    fn closes(&mut self, p: &Pool) {
        self.priced_round(p);
        self.trade(p, "tom", false, true, self.capacity(p).min(self.position(p, portfolio_of("tom")).unwrap().raw));
        for k in [portfolio_of("tom"), p.portfolio, portfolio_of("tom")] { self.refresh(p, k); }
    }
}

#[test]
fn fees_go_four_fifths_to_the_pool_and_the_buffer_stays() {
    let (mut world, p) = World::graduated();
    world.trader("tom", 200 * USDC);
    world.trade(&p, "tom", true, false, world.capacity(&p) / 2);
    world.priced_round(&p);
    world.trade(&p, "tom", false, true, world.capacity(&p) / 2);
    let reward = world.u(p.market, mkt::REWARD);
    let buffer = world.u(p.market, mkt::BUFFER);
    world.refresh(&p, p.portfolio);
    let capital = world.capital(&p);
    assert!(reward > 4);
    let ix = world.ix_settle_fees(&p);
    world.ok("SettleFees", ix, &[]);
    let pool_part = part(reward, 8_000, 10_000);
    assert_eq!(world.capital(&p) - capital, pool_part);
    assert_eq!((world.u(p.key, pol::HELD), world.u(p.key, pol::ACCRUED)), (reward - pool_part, reward - pool_part));
    assert_eq!(world.tokens(p.fee_escrow), reward - pool_part);
    assert_eq!((world.u(p.market, mkt::REWARD), world.u(p.market, mkt::BUFFER)), (0, buffer), "the buffer backs the market");
    let treasury_before = world.tokens(treasury());
    let ix = world.ix_claim_fees(&p);
    world.ok("ClaimFees", ix, &[]);
    assert_eq!(world.tokens(treasury()) - treasury_before, reward - pool_part);
    assert_eq!(world.u(p.key, pol::HELD), 0);
}

#[test]
fn a_redemption_with_a_position_pays_what_is_free_and_locks_the_rest_until_the_cohort_settles() {
    let (mut world, p) = World::positioned(50_000_000);
    // Carol holds every share, so that the payment is all the pool can give.
    for user in ["alice", "bob"] {
        let ix = ix_token_transfer(user, world.shares(&p, user), world.shares(&p, "carol"), world.held(&p, user));
        world.must(&[ix], &[&wallet(user)]);
    }
    let shares = world.held(&p, "carol");
    let request = world.requests_redemption(&p, &redemption("carol", shares));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let before = world.money(&p);
    assert!(before.im > 0 && before.profit == 0, "{before:?}");
    let (pay, lock) = world.redeems_for(&p, shares);
    assert!(lock > 0 && pay > 0 && pay <= before.available() && before.available() - pay <= 1, "pays what is free with the position open: {pay} {lock} {before:?}");
    let (cash, total) = (world.tokens(quote_of("carol")), world.total(&p));
    world.executes(&p, request);
    assert_eq!(world.tokens(quote_of("carol")) - cash, pay);
    assert_eq!((world.u(p.key, pol::LOCKED), world.total(&p)), (lock, total - (shares - lock)));
    assert!(world.exists(p.lot(at("carol"), 7)));

    let settle = world.ix_settle_locked(&p);
    world.priced_round(&p);
    world.refused("no quote for the cohort", settle.clone(), &[&opener()], "Wrapper", ERR_ILLIQUID);
    world.closes(&p);
    world.priced_round(&p);
    world.must(&[world.ix_settle_fees(&p)], &[]);
    let (equity, total, release) = (world.money(&p).equity(), world.total(&p), world.tokens(p.release_escrow));
    assert_eq!(world.money(&p).profit, 0);
    world.ok("SettleLocked", settle, &[&opener()]);
    let cohort = part(lock, equity, total);
    assert_eq!(world.tokens(p.release_escrow) - release, cohort);
    assert_eq!((world.u(p.key, pol::LOCKED), world.u(p.key, pol::EPOCH), world.u(p.key, pol::UNPAID)), (0, 1, cohort));
    let cash = world.tokens(quote_of("carol"));
    let ix = world.ix_collect_locked(&p, "carol", 0, 7);
    world.ok("CollectLocked", ix, &[&wallet("carol")]);
    assert_eq!(world.tokens(quote_of("carol")) - cash, cohort);
    assert_eq!(world.u(p.key, pol::UNPAID), 0);
}

#[test]
fn a_pool_with_a_position_is_priced_only_at_the_mark_the_evidence_shows() {
    let (mut world, p) = World::positioned(50_000_000);
    let request = world.requests_deposit(&p, &deposit("alice", 10 * USDC));
    world.next_round(&p, 49_900_000);
    let ix = world.ix_execute(&p, request);
    world.refused("the mark has not taken the price", ix.clone(), &[], "Wrapper", ERR_MARK);
    world.crank(&p);
    world.executes(&p, request);
}

#[test]
fn a_joiner_pays_the_gain_that_is_still_unpaid_and_a_large_one_sends_the_deposit_back() {
    let (mut world, p) = World::positioned(DOWN);
    let request = world.requests_deposit(&p, &deposit("alice", 100 * USDC));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let m = world.money(&p);
    assert!(m.profit > 0, "Tom has not paid yet: {m:?}");
    let base = m.equity() + m.profit + m.buffer;
    let (held, total, cash) = (world.held(&p, "alice"), world.total(&p), world.tokens(quote_of("alice")));
    world.executes(&p, request);
    let minted = if m.profit > base / 20 { 0 } else { part(100 * USDC, total, base) };
    assert_eq!(world.held(&p, "alice") - held, minted);
    if minted == 0 { assert_eq!(world.tokens(quote_of("alice")) - cash, 100 * USDC); }
}

#[test]
fn a_redemption_that_would_give_up_more_than_its_limit_returns_the_shares() {
    let (mut world, p) = World::positioned(DOWN);
    let shares = world.held(&p, "alice") / 10;
    let q = Redemption { max_forfeit: 0, ..redemption("alice", shares) };
    let request = world.requests_redemption(&p, &q);
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    assert!(world.money(&p).profit > world.total(&p) / shares);
    let (held, capital) = (world.held(&p, "alice"), world.capital(&p));
    world.executes(&p, request);
    assert_eq!((world.held(&p, "alice") - held, world.capital(&p)), (shares, capital));
}

/// Alice joins and later Carol leaves at one mark. Whether Tom settles his loss first or last, the
/// joiner pays the same, and Bob, who stays, ends with no less.
#[test]
fn the_order_of_refreshes_takes_nothing_from_those_who_stay() {
    let (mut world, p) = World::positioned(DOWN);
    let join = world.requests_deposit(&p, &deposit("alice", 20 * USDC));
    let leave = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol") / 10));
    world.priced_round(&p);
    let ends: Vec<(u64, u64)> = [true, false].map(|loser_first| {
        let mut world = world.clone();
        if loser_first {
            world.refresh(&p, portfolio_of("tom"));
        }
        let held = world.held(&p, "alice");
        world.executes(&p, join);
        world.executes(&p, leave);
        for k in [portfolio_of("tom"), p.portfolio] { world.refresh(&p, k); }
        let joined = world.held(&p, "alice") - held;
        world.wind_down(&p);
        world.resolve(&p, &["tom"]);
        if world.u(p.key, pol::LOCKED) != 0 {
            let ix = world.ix_settle_locked(&p);
            world.ok("SettleLocked (resolved)", ix, &[&opener()]);
        }
        let cash = world.tokens(quote_of("bob"));
        let ix = world.ix_redeem_resolved(&p, "bob", world.held(&p, "bob"));
        world.ok("RedeemResolved", ix, &[&wallet("bob")]);
        (joined, world.tokens(quote_of("bob")) - cash)
    }).to_vec();
    let [(first_shares, first_bob), (last_shares, last_bob)] = ends[..] else { unreachable!() };
    assert!(first_shares.abs_diff(last_shares) <= 1, "the price of a deposit: {ends:?}");
    assert!(first_bob.abs_diff(last_bob) <= 2 || last_bob > first_bob, "the stayer: {ends:?}");
}

#[test]
fn donations_belong_to_the_holders_and_the_buffer_to_the_market_until_it_ends() {
    let (mut world, p) = World::positioned(50_000_000);
    world.trader("dana", 50 * USDC);
    let before = world.money(&p);
    world.donate(&p, "dana", false, 7 * USDC);
    world.donate(&p, "dana", true, 3 * USDC);
    for escrow in [p.fee_escrow, p.deposit_escrow, p.release_escrow] {
        let ix = Instruction { program_id: TOKEN, accounts: vec![w(quote_of("dana")), w(escrow), rs(at("dana"))], data: [&[3][..], &USDC.to_le_bytes()].concat() };
        world.must(&[ix], &[&wallet("dana")]);
    }
    world.refresh(&p, p.portfolio);
    let after = world.money(&p);
    assert_eq!((after.equity() - before.equity(), after.buffer - before.buffer), (7 * USDC, 3 * USDC));
    let shares = world.held(&p, "alice") / 100;
    let request = world.requests_redemption(&p, &redemption("alice", shares));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let (pay, _) = world.redeems_for(&p, shares);
    let cash = world.tokens(quote_of("alice"));
    world.executes(&p, request);
    assert_eq!(world.tokens(quote_of("alice")) - cash, pay);
    assert_eq!(world.u(p.market, mkt::BUFFER), after.buffer);
}

#[test]
fn an_old_market_takes_no_deposit_and_settles_no_cohort_and_a_winding_one_returns_requests() {
    let (mut world, p) = World::positioned(50_000_000);
    let shares = world.held(&p, "carol");
    let request = world.requests_redemption(&p, &redemption("carol", shares));
    world.priced_round(&p);
    world.executes(&p, request);
    assert!(world.u(p.key, pol::LOCKED) > 0);
    world.closes(&p);
    // Rounds go on, the market's own price does not: 287 slots, then more than 9,000.
    let settle = world.ix_settle_locked(&p);
    world.pass(120);
    world.next_round(&p, 50_000_000);
    world.refused("the market is a little old", settle.clone(), &[&opener()], "Wrapper", ERR_SETTLE_STALE);
    let join = world.requests_deposit(&p, &deposit("alice", USDC));
    world.pass(3_700);
    world.next_round(&p, 50_000_000);
    let ix = world.ix_execute(&p, join);
    world.refused("the market could be wound down", ix, &[], "Wrapper", ERR_DEPOSIT_STALE);
    world.refused("the same for a cohort", settle.clone(), &[&opener()], "Wrapper", ERR_WIND_DOWN);
    let leave = world.requests_redemption(&p, &Redemption { nonce: 5, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("bob", 1_000) });

    world.wind_down(&p);
    world.refused("winding down", settle, &[&opener()], "Wrapper", ERR_WIND_DOWN);
    let (cash, held, capital) = (world.tokens(quote_of("alice")), world.held(&p, "bob"), world.capital(&p));
    world.executes(&p, join);
    world.executes(&p, leave);
    assert_eq!((world.tokens(quote_of("alice")) - cash, world.held(&p, "bob") - held, world.capital(&p)), (USDC, 1_000, capital));
    let ix = world.ix_redeem_resolved(&p, "bob", 1_000);
    world.refused("not resolved", ix, &[&wallet("bob")], "Wrapper", 1407);
}

/// The pool is short more than its money can lose. Nothing prices it while it cannot pay, and the end of
/// the market still lets every holder out. The reserve keeps a pool from getting here by its redemptions
/// within one price unit, so the loss of money is written into the account.
#[test]
fn a_pool_that_cannot_pay_prices_nothing_and_strands_nobody() {
    let (mut world, p) = World::positioned(50_000_000);
    world.patch_u64(p.portfolio, pfl::CAPITAL, USDC);
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.mark_to(&p, 70_000_000);
    world.priced_round(&p);
    let ix = world.ix_execute(&p, request);
    let out = send(&mut world.clone(), &[], &[compute_limit(1_400_000), ix]);
    assert_eq!((out.accepted, out.program.as_str()), (false, "Core"), "{}", out.error);
    let join = deposit("alice", USDC);
    let join = world.requests_deposit(&p, &join);
    world.priced_round(&p);
    let ix = world.ix_execute(&p, join);
    let out = send(&mut world.clone(), &[], &[compute_limit(1_400_000), ix]);
    assert_eq!((out.accepted, out.program.as_str()), (false, "Core"), "{}", out.error);
    world.wind_down(&p);
    world.executes(&p, request);
    world.executes(&p, join);
    // Core's close of a position that cannot pay, then the resolution.
    for k in [portfolio_of("tom"), p.portfolio] {
        let close = core_ix(vec![12], vec![r(dex()), w(k), w(p.market)]);
        let refresh = world.ix_refresh(&p, k);
        if k == p.portfolio { world.must(&[close], &[]) } else { world.must(&[refresh], &[]) }
    }
    world.resolve(&p, &["tom"]);
    // Tom's gain is claimed first, by anyone.
    let ix = world.ix_redeem_resolved(&p, "alice", world.held(&p, "alice"));
    world.refused("before every claim", ix, &[&wallet("alice")], "Wrapper", 1412);
    world.claim(&p, portfolio_of("tom"));
    let mut left = world.total(&p);
    for user in ["alice", "bob", "carol"] {
        let shares = world.held(&p, user);
        let equity = world.money(&p).equity();
        let cash = world.tokens(quote_of(user));
        let ix = world.ix_redeem_resolved(&p, user, shares);
        world.ok("RedeemResolved", ix, &[&wallet(user)]);
        assert!(world.tokens(quote_of(user)) - cash >= part(shares, equity, left));
        left -= shares;
    }
    assert_eq!((world.total(&p), world.capital(&p)), (0, 0));
}
