// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Locked shares, a resolved market and a pool without shares.

#[test]
fn settling_and_collecting_locked_shares() {
    let (mut world, p) = World::graduated();
    world.trader("tom", 1_000 * USDC);
    world.trade(&p, "tom", true, false, world.capacity(&p));
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    assert!(world.u(p.key, pol::LOCKED) > 0);
    world.priced_round(&p);
    world.trade(&p, "tom", false, true, world.capacity(&p));
    for k in [p.portfolio, portfolio_of("tom")] { world.refresh(&p, k); }
    world.priced_round(&p);

    let carol = quote_of("carol");
    let settle = world.ix_settle_locked(&p);
    world.under_freeze("SettleLocked", std::slice::from_ref(&settle), &[&opener()], carol, [TOKEN_FROZEN, Works, Works], &money_of(&p, "carol"));
    world.must(&[settle], &[&opener()]);
    let collect = world.ix_collect_locked(&p, "carol", 0, 7);
    let refused = Refused("Wrapper", ERR_DESTINATION);
    world.under_freeze("CollectLocked", std::slice::from_ref(&collect), &[&wallet("carol")], carol, [Works, Works, refused], &money_of(&p, "carol"));
    let due = world.tokens(p.release_escrow);
    let second = world.second_account("carol's second quote account", at("carol"));
    world.freeze(carol);
    world.must(&[redirected(&collect, carol, second)], &[&wallet("carol")]);
    assert_eq!((world.tokens(second), world.tokens(p.release_escrow)), (due, 0));
}

#[test]
fn redeeming_out_of_a_resolved_market() {
    let (mut world, p) = World::graduated();
    world.wind_down(&p);
    world.resolve(&p, &[]);
    let alice = quote_of("alice");
    let redeem = world.ix_redeem_resolved(&p, "alice", world.held(&p, "alice"));
    let refused = Refused("Wrapper", ERR_DESTINATION);
    world.under_freeze("RedeemResolved", std::slice::from_ref(&redeem), &[&wallet("alice")], alice, [TOKEN_FROZEN, Works, refused], &money_of(&p, "alice"));
    let mut control = world.clone();
    control.must(std::slice::from_ref(&redeem), &[&wallet("alice")]);
    let due = control.tokens(alice) - world.tokens(alice);
    let second = world.second_account("alice's second quote account", at("alice"));
    world.freeze(alice);
    world.must(&[redirected(&redeem, alice, second)], &[&wallet("alice")]);
    assert_eq!(world.tokens(second), due);
}

#[test]
fn recovering_what_nobody_owns() {
    let (mut world, p) = World::graduated();
    for (i, user) in ["alice", "bob", "carol"].into_iter().enumerate() {
        let q = Redemption { nonce: i as u32, flags: ACCEPT_ZERO | NO_LOCK, ..redemption(user, world.held(&p, user)) };
        let request = world.requests_redemption(&p, &q);
        world.priced_round(&p);
        world.executes(&p, request);
    }
    assert_eq!(world.total(&p), 0);
    world.wind_down(&p);
    world.resolve(&p, &[]);
    let recover = world.ix_recover_orphan(&p);
    world.under_freeze("RecoverOrphan", &[recover], &[], quote_of("alice"), [TOKEN_FROZEN, Works, Works], &money_of(&p, "alice"));
}
