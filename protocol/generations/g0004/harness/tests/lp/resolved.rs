// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The end of a market: the pool's claim, the pots, every holder and what nobody owns.

/// A resolved market with a locked cohort, an unpaid gain of the pool, a buffer and a reward, and the
/// holders leaving in every order: everyone gets the same, the sums add up to the atom and the market closes.
#[test]
fn every_order_out_of_a_resolved_market_pays_the_same_and_leaves_nothing() {
    let (mut world, p) = World::positioned(50_000_000);
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    let locked = world.u(p.key, pol::LOCKED);
    assert!(locked > 0);
    world.mark_to(&p, DOWN);
    world.refresh(&p, p.portfolio);
    assert!(world.money(&p).profit > 0);
    world.wind_down(&p);
    world.resolve(&p, &["tom"]);

    let total = world.total(&p);
    let m = world.money(&p);
    let gain = part(m.profit, world.u(p.market, mkt::RES_NUM), world.u(p.market, mkt::RES_DEN));
    assert!(world.u(p.market, mkt::BUFFER) > 0);

    // What the pool will have: its money, its claim at the resolution's ratio, both pots.
    let (reward, held) = (world.u(p.market, mkt::REWARD), world.u(p.key, pol::HELD));
    let treasury_part = held + reward - part(reward, 8_000, 10_000);
    let worth = m.equity() + gain + part(reward, 8_000, 10_000) + world.u(p.market, mkt::BUFFER);
    let steps = ["alice", "bob", "cohort"];
    let mut paid: Vec<Vec<u64>> = vec![];
    for order in [[0, 1, 2], [2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1], [1, 0, 2]] {
        let mut world = world.clone();
        let mut got = vec![0; 3];
        let settled = order.iter().position(|i| steps[*i] == "cohort").unwrap();
        let mut order = order.to_vec();
        // A holder's redemption waits for the open cohort.
        order.swap(0, settled);
        for i in order {
            if steps[i] == "cohort" {
                let ix = world.ix_settle_locked(&p);
                world.ok("SettleLocked (resolved)", ix, &[&opener()]);
                let cash = world.tokens(quote_of("carol"));
                let ix = world.ix_collect_locked(&p, "carol", 0, 7);
                world.ok("CollectLocked", ix, &[&wallet("carol")]);
                got[i] = world.tokens(quote_of("carol")) - cash;
            } else {
                let cash = world.tokens(quote_of(steps[i]));
                let ix = world.ix_redeem_resolved(&p, steps[i], world.held(&p, steps[i]));
                world.ok("RedeemResolved", ix, &[&wallet(steps[i])]);
                got[i] = world.tokens(quote_of(steps[i])) - cash;
            }
        }
        assert_eq!((world.total(&p), world.capital(&p)), (0, 0), "the last holder takes what is left");
        assert_eq!(got.iter().sum::<u64>(), worth);
        assert_eq!([world.u(p.market, mkt::BUFFER), world.u(p.market, mkt::REWARD), world.u(p.market, mkt::TOTAL_PROFIT)], [0, 0, 0]);
        assert_eq!((world.tokens(p.release_escrow), world.tokens(p.deposit_escrow), world.tokens(p.share_escrow)), (0, 0, 0));
        assert_eq!(world.tokens(p.fee_escrow), world.u(p.key, pol::HELD), "the treasury's part only, none of the buffer");
        assert_eq!(world.u(p.key, pol::HELD), treasury_part);
        paid.push(got);
    }
    let shares = [world.held(&p, "alice"), world.held(&p, "bob"), locked];
    for got in &paid {
        for (i, value) in got.iter().enumerate() {
            let fair = part(shares[i], worth, total);
            assert!(value.abs_diff(fair) <= 2, "{}: {value} of {fair}", steps[i]);
        }
    }
}

/// Every share has left a running market: what stays in it is nobody's and goes to the treasury.
#[test]
fn what_nobody_owns_goes_to_the_treasury() {
    let (mut world, p) = World::graduated();
    let holders = ["alice", "bob", "carol"];
    for (i, user) in holders.iter().enumerate() {
        let q = Redemption { nonce: i as u32, flags: ACCEPT_ZERO | NO_LOCK, ..redemption(user, world.held(&p, user)) };
        let request = world.requests_redemption(&p, &q);
        world.priced_round(&p);
        world.executes(&p, request);
    }
    assert_eq!((world.total(&p), world.capital(&p)), (0, 0), "the last holder takes the capital");
    world.trader("dana", 50 * USDC);
    world.donate(&p, "dana", false, 2 * USDC);
    world.donate(&p, "dana", true, 3 * USDC);
    let join = world.requests_deposit(&p, &deposit("alice", USDC));
    let cash = world.tokens(quote_of("alice"));
    world.priced_round(&p);
    world.executes(&p, join);
    assert_eq!(world.tokens(quote_of("alice")) - cash, USDC, "a pool without shares mints none");
    let ix = world.ix_recover_orphan(&p);
    world.ok("RecoverOrphan", ix, &[]);
    assert_eq!((world.capital(&p), world.u(p.key, pol::HELD), world.u(p.key, pol::OWNERLESS)), (0, 2 * USDC, 2 * USDC));
    let buffer = world.u(p.market, mkt::BUFFER);
    world.wind_down(&p);
    world.resolve(&p, &[]);
    let ix = world.ix_recover_orphan(&p);
    world.ok("RecoverOrphan", ix, &[]);
    assert_eq!((world.u(p.market, mkt::BUFFER), world.u(p.key, pol::OWNERLESS)), (0, 2 * USDC + buffer));
    let before = world.tokens(treasury());
    let ix = world.ix_claim_fees(&p);
    world.ok("ClaimFees", ix, &[]);
    assert_eq!(world.tokens(treasury()) - before, 2 * USDC + buffer);
}
