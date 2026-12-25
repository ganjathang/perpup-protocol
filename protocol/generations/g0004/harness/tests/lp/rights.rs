// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Who may return a request without its owner, what a donation changes after trading ended, and the way out
// of a market that was closed.

#[test]
fn without_a_round_for_the_outage_time_anyone_returns_the_request() {
    let (mut world, p) = World::graduated();
    let cash = world.tokens(quote_of("carol"));
    let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    let (slot, now) = world.now();
    world.clock(slot + 3_428, now + 1_400);
    let stranger = world.ix_cancel(&p, at("bob"), request);
    world.refused("one slot short", stranger.clone(), &[&wallet("bob")], "Wrapper", 1437);
    world.clock(slot + 3_429, now + 1_401);
    world.ok("CancelLpRequest", stranger, &[&wallet("bob")]);
    assert_eq!(world.tokens(quote_of("carol")), cash);
    assert!(!world.exists(request));
}

#[test]
fn once_the_wind_down_started_only_the_owner_cancels() {
    let (mut world, p) = World::graduated();
    let held = world.held(&p, "carol");
    let request = world.requests_redemption(&p, &redemption("carol", held));
    world.wind_down(&p);
    let stranger = world.ix_cancel(&p, at("bob"), request);
    world.refused("by a stranger", stranger, &[&wallet("bob")], "Wrapper", 1437);
    let ix = world.ix_cancel(&p, at("carol"), request);
    world.ok("CancelLpRequest", ix, &[&wallet("carol")]);
    assert_eq!(world.held(&p, "carol"), held);
    assert!(!world.exists(p.lot(at("carol"), 7)), "the reserved lot is closed");
}

/// A donation after trading ended belongs to the shares that are there, like every other money of the pool.
#[test]
fn donations_after_the_end_of_trading_go_to_the_holders() {
    for resolved in [false, true] {
        let (mut world, p) = World::graduated();
        world.trader("dana", 50 * USDC);
        world.wind_down(&p);
        if resolved { world.resolve(&p, &[]); }
        world.donate(&p, "dana", false, 3 * USDC);
        if !resolved {
            world.donate(&p, "dana", true, 4 * USDC);
            world.resolve(&p, &[]);
        }
        let worth = world.capital(&p) + world.u(p.market, mkt::BUFFER) + part(world.u(p.market, mkt::REWARD), 8_000, 10_000);
        let mut paid = 0;
        for user in ["alice", "bob", "carol"] {
            let cash = world.tokens(quote_of(user));
            let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
            world.ok("RedeemResolved", ix, &[&wallet(user)]);
            paid += world.tokens(quote_of(user)) - cash;
        }
        assert_eq!((paid, world.capital(&p), world.total(&p)), (worth, 0, 0), "resolved: {resolved}");
    }
}

#[test]
fn a_closed_market_takes_nothing_from_the_holders_who_come_later() {
    let (mut world, p) = World::positioned(50_000_000);
    world.wind_down(&p);
    world.resolve(&p, &["tom"]);
    world.claim(&p, portfolio_of("tom"));
    let cash = world.tokens(quote_of("alice"));
    let ix = world.ix_redeem_resolved(&p, "alice", world.held(&p, "alice"));
    world.ok("RedeemResolved", ix, &[&wallet("alice")]);
    let first = world.tokens(quote_of("alice")) - cash;
    assert!(first > 0);
    let (capital, total) = (world.capital(&p), world.total(&p));
    let close = core_ix(vec![26], vec![w(p.market), w(keeper().pubkey())]);
    world.must(&[close], &[]);
    assert!(!world.exists(p.market));
    let mut paid = 0;
    for user in ["bob", "carol"] {
        let cash = world.tokens(quote_of(user));
        let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
        world.ok("RedeemResolved (closed market)", ix, &[&wallet(user)]);
        paid += world.tokens(quote_of(user)) - cash;
    }
    assert_eq!((paid, world.capital(&p), world.total(&p)), (capital, 0, 0));
    assert!(total > 0);
}

/// After the expiry an execution prices nothing: it gives the asset back, whoever asks.
#[test]
fn an_expired_request_goes_back_without_a_price() {
    let (mut world, p) = World::graduated();
    let held = world.held(&p, "carol");
    let cash = world.tokens(quote_of("alice"));
    let join = world.requests_deposit(&p, &deposit("alice", 25 * USDC));
    let leave = world.requests_redemption(&p, &redemption("carol", held));
    let (slot, now) = world.now();
    world.clock(slot + 411_429, now + 150_000);
    world.executes(&p, join);
    world.executes(&p, leave);
    assert_eq!((world.tokens(quote_of("alice")), world.held(&p, "carol")), (cash, held));
    assert!(!world.exists(join) && !world.exists(leave) && !world.exists(p.lot(at("carol"), 7)));
}

#[test]
fn a_round_that_can_price_a_request_ends_the_right_to_cancel_it() {
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    let early = world.ix_execute(&p, request);
    world.refused("before a round", early, &[], "Wrapper", 1432);
    world.pass(200);
    world.priced_round(&p);
    let cancel = world.ix_cancel(&p, at("carol"), request);
    world.refused("after a round", cancel, &[&wallet("carol")], "Wrapper", 1435);
    world.executes(&p, request);
    assert!(!world.exists(request));
}

/// While a move beyond the price limit is being reported, the owner cannot take a request back before the
/// return limit.
#[test]
fn an_armed_limit_keeps_the_owner_waiting_until_the_return_limit() {
    let (mut world, p) = World::graduated();
    world.pass(4);
    world.priced_round(&p);
    let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    let (slot, now) = world.now();
    world.pass(4);
    let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, 65_000_000) };
    world.deliver(&round);
    assert_eq!(world.data(p.reference())[13], 1, "the limit is armed");
    world.clock(slot + 300, now + 120);
    let owner = world.ix_cancel(&p, at("carol"), request);
    world.refused("armed", owner.clone(), &[&wallet("carol")], "Wrapper", 1438);
    let stranger = world.ix_cancel(&p, at("bob"), request);
    world.refused("a stranger", stranger, &[&wallet("bob")], "Wrapper", 1437);
    world.clock(slot + 3_429, now + 1_400);
    world.ok("CancelLpRequest", owner, &[&wallet("carol")]);
}

/// After the expiry a request without a round is anyone's to return; one with a round stays the owner's.
#[test]
fn a_strangers_cancel_after_the_expiry() {
    for priced in [false, true] {
        let (mut world, p) = World::graduated();
        let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
        if priced {
            world.pass(200);
            world.priced_round(&p);
        }
        let (slot, now) = world.now();
        world.clock(slot + 411_429, now + 150_000);
        let stranger = world.ix_cancel(&p, at("bob"), request);
        if priced {
            world.refused("a stranger", stranger, &[&wallet("bob")], "Wrapper", 1437);
            let owner = world.ix_cancel(&p, at("carol"), request);
            world.ok("CancelLpRequest", owner, &[&wallet("carol")]);
        } else {
            world.ok("CancelLpRequest", stranger, &[&wallet("bob")]);
        }
        assert!(!world.exists(request));
    }
}

/// A round qualified, then none came for the outage time: the owner may cancel, a stranger may not.
#[test]
fn after_an_outage_the_owner_cancels_a_request_that_had_a_round() {
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    world.pass(200);
    world.priced_round(&p);
    let owner = world.ix_cancel(&p, at("carol"), request);
    world.refused("rounds continue", owner.clone(), &[&wallet("carol")], "Wrapper", 1435);
    let (slot, now) = world.now();
    world.clock(slot + 3_429, now + 1_400);
    let stranger = world.ix_cancel(&p, at("bob"), request);
    world.refused("a stranger", stranger, &[&wallet("bob")], "Wrapper", 1437);
    world.ok("CancelLpRequest", owner, &[&wallet("carol")]);
}

#[test]
fn evidence_that_is_too_old_prices_nothing() {
    let (mut world, p) = World::graduated();
    let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    world.pass(4);
    world.priced_round(&p);
    let (slot, now) = world.now();
    world.clock(slot + 287, now + 115);
    let ix = world.ix_execute(&p, request);
    world.refused("old evidence", ix, &[], "Wrapper", 1433);
}
