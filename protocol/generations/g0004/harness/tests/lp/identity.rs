// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool's market is one instance. Core closes a market that holds and owes nothing, and anyone can
// then reserve a market of the same pool and number at the same address. For the pool that is gone, as
// a closed account is.

impl World {
    /// Core CloseMarket (26): anyone closes a resolved market that holds and owes nothing.
    fn close_market(&mut self, p: &Pool) {
        let receiver = key_at(&self.data(p.market), 176);
        self.must(&[core_ix(vec![26], vec![w(p.market), w(receiver)])], &[]);
        assert!(!self.exists(p.market));
    }
    /// The market of the pool's reservation once more, at the same address.
    fn reserve_again(&mut self, p: &Pool) {
        let before = self.u(p.key, pol::MARKET_ID);
        self.pass(1);
        let ix = self.ix_reserve(&site_a(), 7);
        self.must(&[ix], &[]);
        assert_ne!(self.u(p.market, mkt::ID), before);
        assert_eq!(self.status(p), 0);
    }
}

#[test]
fn another_market_at_the_pools_address_counts_as_gone() {
    let (mut world, p) = World::positioned(DOWN);
    // Locked shares and held shares are both outstanding when the address is taken again.
    for (user, keep) in [("alice", 10), ("bob", u64::MAX)] {
        let ix = ix_token_transfer(user, world.shares(&p, user), world.shares(&p, "carol"), world.held(&p, user) - world.held(&p, user) / keep);
        world.must(&[ix], &[&wallet(user)]);
    }
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    assert_ne!(world.u(p.key, pol::LOCKED), 0);

    let release = world.head();
    let recommend = ix_recommend_pool(&world, &p);
    let resolved = ix_mark_resolved(&p.site, release, p.market, p.key);
    world.ok("RecommendMarket", recommend.clone(), &[&operator()]);
    world.wind_down(&p);
    world.resolve(&p, &["tom"]);
    world.claim(&p, portfolio_of("tom"));
    world.claim(&p, p.portfolio);
    world.must(&[world.ix_settle_fees(&p)], &[]);
    world.close_market(&p);
    world.reserve_again(&p);

    let leave = redemption("alice", world.held(&p, "alice"));
    world.refused("no request for a market that ended", world.ix_request_redeem(&p, &leave), &[&wallet("alice")], "Wrapper", 1406);
    let new_market = world.data(p.market);
    assert_eq!(world.settlement_agrees(&p, "another market"), 0);
    world.ok("SettleLocked", world.ix_settle_locked(&p), &[&opener()]);
    let held = world.held(&p, "alice");
    assert_eq!(world.redemption_agrees(&p, "another market", held, 0, ACCEPT_ZERO), 0);
    world.ok("RedeemResolved", world.ix_redeem_resolved(&p, "alice", held), &[&wallet("alice")]);
    world.refused("the new market is not the pool's", recommend, &[&operator()], "Verifier", 1515);
    world.ok("MarkResolved", resolved, &[]);
    assert_eq!(world.data(p.market), new_market, "the pool leaves the new market alone");
}

/// The same money is still reachable when Core has closed the market before anyone recovered it.
#[test]
fn what_nobody_owns_is_recovered_after_the_market_was_closed() {
    let (mut world, p) = World::graduated();
    world.wind_down(&p);
    world.resolve(&p, &[]);
    for user in ["alice", "bob", "carol"] {
        let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
        world.ok("RedeemResolved", ix, &[&wallet(user)]);
    }
    world.trader("dana", 50 * USDC);
    world.donate(&p, "dana", false, 2 * USDC);
    world.must(&[world.ix_settle_fees(&p)], &[]);
    let left = world.capital(&p);
    assert_ne!(left, 0);
    world.close_market(&p);
    let ix = world.ix_recover_orphan(&p);
    world.ok("RecoverOrphan", ix, &[]);
    assert_eq!(world.capital(&p), 0);
    assert_eq!(world.u(p.key, pol::HELD), left);
}
