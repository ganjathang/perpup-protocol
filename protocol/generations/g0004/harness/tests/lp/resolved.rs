// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The end of a market: the pool's claim, the pots, every holder and what nobody owns.

/// A resolved market with a locked cohort, an unpaid gain of the pool, two outside gains, a buffer and a
/// reward, left in six different orders. Before every step the client is asked: what it says waits, the
/// program refuses with that code, and the amounts it names are the amounts paid. Every order pays the
/// same, up to rounding, and leaves nothing.
#[test]
fn every_order_out_of_a_resolved_market_pays_the_same_and_leaves_nothing() {
    let (mut world, p) = World::graduated();
    let quantity = world.capacity(&p);
    world.trader("tom", 1_000 * USDC);
    world.trade(&p, "tom", true, false, quantity);
    for user in ["uma", "wes"] {
        world.trader(user, 1_000 * USDC);
        world.trade(&p, user, false, false, quantity / 8);
    }
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    let locked = world.u(p.key, pol::LOCKED);
    assert!(locked > 0);
    world.mark_to(&p, DOWN);
    // The winners are booked before the loser pays, so that their gains stay open.
    world.refresh(&p, p.portfolio);
    world.wind_down(&p);
    world.resolve(&p, &["uma", "wes", "tom"]);
    world.claim(&p, portfolio_of("tom"));
    assert!(world.position(&p, portfolio_of("uma")).is_some_and(|l| l.profit > 0), "an outside gain is open");
    assert!(world.u(p.market, mkt::BUFFER) > 0);

    let total = world.total(&p);
    let shares = [world.held(&p, "alice"), world.held(&p, "bob"), locked];
    let orders = [
        ["uma", "wes", "cohort", "alice", "bob", "fees"], ["wes", "uma", "fees", "cohort", "bob", "alice"],
        ["fees", "uma", "wes", "cohort", "alice", "bob"], ["uma", "fees", "wes", "cohort", "bob", "alice"],
        ["wes", "fees", "uma", "cohort", "alice", "bob"], ["fees", "wes", "uma", "cohort", "bob", "alice"],
    ];
    let mut paid: Vec<[u64; 3]> = vec![];
    for order in orders {
        let mut world = world.clone();
        let mut got = [0; 3];
        let mut waited = [0; 2];
        for (at_step, step) in order.iter().enumerate() {
            let told = |world: &World, ask: serde_json::Value| world.answer(&p, None, serde_json::json!({}), ask);
            if !order[..at_step].contains(&"cohort") {
                let answer = told(&world, serde_json::json!({ "clock": world.clock_asked() }))["settlement"].clone();
                if let Some(code) = answer["waits"]["code"].as_u64() {
                    world.refused("settlement waits", world.ix_settle_locked(&p), &[&opener()], "Wrapper", code as u32);
                    waited[0] += 1;
                }
                let answer = told(&world, serde_json::json!({ "redeem": { "shares": "1000" } }))["redemption"].clone();
                let code = answer["waits"]["code"].as_u64().expect("an open cohort");
                let ix = world.ix_redeem_resolved(&p, "alice", world.held(&p, "alice"));
                world.refused("redemption waits", ix, &[&wallet("alice")], "Wrapper", code as u32);
                waited[1] += 1;
            }
            match *step {
                "uma" | "wes" => world.claim(&p, portfolio_of(step)),
                "fees" => world.must(&[world.ix_settle_fees(&p)], &[]),
                "cohort" => {
                    let answer = told(&world, serde_json::json!({ "clock": world.clock_asked() }))["settlement"].clone();
                    assert!(answer["waits"].is_null(), "{answer}");
                    let release = world.tokens(p.release_escrow);
                    let ix = world.ix_settle_locked(&p);
                    world.ok("SettleLocked (resolved)", ix, &[&opener()]);
                    assert_eq!(world.tokens(p.release_escrow) - release, number(&answer["payment"]), "{order:?}");
                    let cash = world.tokens(quote_of("carol"));
                    let ix = world.ix_collect_locked(&p, "carol", 0, 7);
                    world.ok("CollectLocked", ix, &[&wallet("carol")]);
                    got[2] = world.tokens(quote_of("carol")) - cash;
                }
                holder => {
                    let mine = world.held(&p, holder);
                    let answer = told(&world, serde_json::json!({ "redeem": { "shares": mine.to_string() } }))["redemption"].clone();
                    let cash = world.tokens(quote_of(holder));
                    let ix = world.ix_redeem_resolved(&p, holder, mine);
                    world.ok("RedeemResolved", ix, &[&wallet(holder)]);
                    let pay = world.tokens(quote_of(holder)) - cash;
                    assert_eq!(pay, number(&answer["pay"]), "{order:?} {holder}");
                    got[usize::from(holder == "bob")] = pay;
                }
            }
        }
        assert!(waited[0] > 0 && waited[1] > 0, "{order:?}");
        assert_eq!((world.total(&p), world.capital(&p)), (0, 0), "the last holder takes what is left");
        assert_eq!([world.u(p.market, mkt::BUFFER), world.u(p.market, mkt::TOTAL_PROFIT)], [0, 0]);
        assert_eq!((world.tokens(p.release_escrow), world.tokens(p.deposit_escrow), world.tokens(p.share_escrow)), (0, 0, 0));
        assert_eq!(world.tokens(p.fee_escrow), world.u(p.key, pol::HELD), "the treasury's part only, none of the buffer");
        paid.push(got);
    }
    let sum: u64 = paid[0].iter().sum();
    for got in &paid {
        assert!(got.iter().sum::<u64>().abs_diff(sum) <= 1, "{paid:?}");
        for (i, value) in got.iter().enumerate() {
            assert!(value.abs_diff(part(shares[i], sum, total)) <= 2, "{i}: {paid:?}");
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
