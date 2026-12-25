// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The client's two answers with an amount, `settlement` and `resolvedRedemption`, against the program in
// drawn states: it names the amount that is paid, or the code the program refuses with. A step that it
// names succeeds, and where it names none it says what is missing and who supplies it.

impl World {
    fn ix_redeem_signed(&self, p: &Pool, user: &str, shares: u64, min_out: u64, flags: u8) -> Instruction {
        let mut ix = self.ix_redeem_resolved(p, user, shares);
        ix.data = [&[7][..], &shares.to_le_bytes(), &min_out.to_le_bytes(), &[flags]].concat();
        ix
    }
    /// The program does with `ix` what `answer` says: `paid` moves by the amount, or it is refused with the
    /// code, the Wrapper's or, below 1,000, Core's. Returns the code.
    #[track_caller]
    fn agrees(&self, what: &str, answer: &serde_json::Value, amount: &str, ix: Instruction, signer: &Keypair, paid: Address) -> u64 {
        let mut after = self.clone();
        let before = after.tokens(paid);
        let out = send(&mut after, &[signer], &[compute_limit(1_400_000), ix]);
        match answer["waits"]["code"].as_u64() {
            Some(code) => {
                let program = if code < 1_000 { "Core" } else { "Wrapper" };
                assert!(out.matches(&Expect::Code(program, u32::try_from(code).unwrap())), "{what}: told {answer}, got {} from {}", out.error, out.program);
                code
            }
            None => {
                assert!(out.accepted, "{what}: told {answer}, got {} from {}", out.error, out.program);
                assert_eq!(after.tokens(paid) - before, number(&answer[amount]), "{what}");
                0
            }
        }
    }
    /// Takes the step the client names, or checks that it says what is missing. Refusals of the signed
    /// numbers themselves (1403, 1431), no locked shares (1441) and an unreadable market name neither.
    #[track_caller]
    fn takes_the_step(&self, p: &Pool, what: &str, waits: &serde_json::Value) -> String {
        if waits.is_null() { return String::new(); }
        let Some(step) = waits["send"].as_str() else {
            assert!(waits["needs"]["from"].is_string() || [1403, 1431, 1441].contains(&waits["code"].as_u64().unwrap()),
                "{what}: nothing to do and nothing missing in {waits}");
            return format!("needs {}", waits["needs"]["from"].as_str().unwrap_or("nothing"));
        };
        println!("{what}: {step}");
        let mut after = self.clone();
        let portfolios: Vec<Address> = [p.portfolio, portfolio_of("tom")].into_iter().filter(|k| after.sim.get_account(k).is_some()).collect();
        match step {
            "requestRedeem" => {
                let q = Redemption { nonce: 4_000, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("alice", 1) };
                after.requests_redemption(p, &q);
            }
            "startWindDown" => { after.must(&[core_ix(vec![14], vec![w(p.market)])], &[]); }
            "resolve" => { after.must(&[core_ix(vec![16], vec![w(p.market)])], &[]); }
            "clearPosition" => for k in portfolios {
                if after.position(p, k).is_some_and(|l| l.side != 0) {
                    after.must(&[after.ix_refresh(p, k)], &[]);
                    after.must(&[core_ix(vec![13], vec![w(p.market), w(k)])], &[]);
                }
            },
            "claimResolved" => for k in portfolios { after.claim(p, k) },
            "settleFees" => { after.must(&[compute_limit(1_400_000), after.ix_settle_fees(p)], &[]); }
            "liquidate" => { after.must(&[core_ix(vec![12], vec![r(dex()), w(p.portfolio), w(p.market)])], &[]); }
            "crank" => after.crank(p),
            "refresh" => for k in portfolios { after.refresh(p, k) },
            "settleLocked" => { after.must(&[compute_limit(1_400_000), after.ix_settle_locked(p)], &[&opener()]); }
            other => panic!("{what}: unknown step {other}"),
        }
        step.to_string()
    }
    fn settlement_agrees(&self, p: &Pool, what: &str) -> u64 {
        let ask = serde_json::json!({ "clock": self.clock_asked() });
        let answer = self.answer(p, None, serde_json::json!({}), ask)["settlement"].clone();
        self.takes_the_step(p, what, &answer["waits"]);
        self.agrees(what, &answer, "payment", self.ix_settle_locked(p), &opener(), p.release_escrow)
    }
    fn redemption_agrees(&self, p: &Pool, what: &str, shares: u64, min_out: u64, flags: u8) -> u64 {
        let held = self.held(p, "alice");
        let ask = serde_json::json!({ "redeem": { "shares": shares.to_string(), "held": held.to_string(), "minOut": min_out.to_string(), "flags": flags },
            "clock": self.clock_asked() });
        let answer = self.answer(p, None, serde_json::json!({}), ask)["redemption"].clone();
        self.takes_the_step(p, what, &answer["waits"]);
        self.agrees(what, &answer, "pay", self.ix_redeem_signed(p, "alice", shares, min_out, flags), &wallet("alice"), quote_of("alice"))
    }
}

/// One drawn state: a flat pool or one with a position, maybe with locked shares, then one of the things
/// that can happen to a market and its evidence.
fn drawn(draw: &mut Draw, kind: u64) -> (World, Pool, String) {
    let positioned = kind % 2 == 1;
    let price = [50_000_000, DOWN, 47_000_000, 53_000_000][draw.below(4) as usize];
    let (mut world, p) = if positioned { World::positioned(price) } else { World::graduated() };
    let locked = draw.below(4) != 0;
    if locked {
        // A flat pool can pay everything, so its lock is made while a position is open, which then closes.
        let flat = !positioned;
        if flat {
            world.trader("tom", 1_000 * USDC);
            world.trade(&p, "tom", true, false, world.capacity(&p));
        }
        // Carol gets most of the shares, so that the pool cannot pay them all with a position open.
        for (user, keep) in [("alice", 10), ("bob", u64::MAX)] {
            let ix = ix_token_transfer(user, world.shares(&p, user), world.shares(&p, "carol"), world.held(&p, user) - world.held(&p, user) / keep);
            world.must(&[ix], &[&wallet(user)]);
        }
        let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
        world.priced_round(&p);
        world.executes(&p, request);
        if flat { world.closes(&p); }
    }
    let event = draw.below(8);
    let what = format!("kind {kind}, price {price}, locked {locked}, event {event}");
    match event {
        // Nothing, or the pool's position is closed.
        0 => {}
        1 => if positioned { world.closes(&p) },
        // Time passes: the evidence or the market is old.
        2 => world.pass([30, 90, 130, 4_000, 10_000][draw.below(5) as usize]),
        // A fresh market with a price that it has not taken, or with evidence that is too old.
        3 => {
            world.priced_round(&p);
            let (slot, now) = world.now();
            world.clock(slot + 10, now + 61);
            if draw.below(2) == 0 {
                let shown = world.u(p.price(), 73);
                let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, shown - shown / 50) };
                world.deliver(&round);
                world.must(&[ix_publish(p.site.mint, p.unit)], &[]);
            }
        }
        4 => world.wind_down(&p),
        // Resolved, with the trader's claim still open or done.
        5 | 6 => {
            let traders: &[&str] = if world.sim.get_account(&portfolio_of("tom")).is_some() { &["tom"] } else { &[] };
            // The trader wins, so that there is a gain to claim.
            if event == 5 && !traders.is_empty() && positioned {
                world.mark_to(&p, 60_000_000);
                world.refresh(&p, p.portfolio);
            }
            world.wind_down(&p);
            world.resolve(&p, traders);
            if event == 6 && !traders.is_empty() { world.claim(&p, portfolio_of("tom")); }
        }
        // No cash is left in the pool.
        _ => {
            world.wind_down(&p);
            world.resolve(&p, if world.sim.get_account(&portfolio_of("tom")).is_some() { &["tom"] } else { &[] });
            if world.sim.get_account(&portfolio_of("tom")).is_some() { world.claim(&p, portfolio_of("tom")); }
            world.must(&[world.ix_settle_fees(&p)], &[]);
            world.patch_u64(p.portfolio, pfl::CAPITAL, 0);
        }
    }
    world.refresh(&p, p.portfolio);
    (world, p, what)
}

#[test]
fn the_client_and_the_program_agree_in_drawn_states() {
    let mut draw = Draw(0x2545_f491_4f6c_dd1d);
    let mut seen = std::collections::BTreeMap::new();
    for case in 0..192u64 {
        let (world, p, what) = drawn(&mut draw, case);
        let code = world.settlement_agrees(&p, &what);
        *seen.entry(("settlement", code)).or_insert(0) += 1;
        let held = world.held(&p, "alice");
        let shares = [held, held, 1 + draw.below(held), 1, 0, held + 1][draw.below(6) as usize];
        let min_out = [0, 0, 0, u64::MAX][draw.below(4) as usize];
        let flags = [ACCEPT_ZERO, ACCEPT_ZERO, 0, 0, NO_LOCK][draw.below(5) as usize];
        let code = world.redemption_agrees(&p, &what, shares, min_out, flags);
        *seen.entry(("redemption", code)).or_insert(0) += 1;
    }
    println!("{seen:?}");
    for code in [0, 1413, 1418, 1433, 1441, 1471] {
        assert!(seen.contains_key(&("settlement", code)), "settlement {code} was not drawn: {seen:?}");
    }
    for code in [0, 1403, 1407, 1412, 1415, 1430, 1431, 1446] {
        assert!(seen.contains_key(&("redemption", code)), "redemption {code} was not drawn: {seen:?}");
    }
}

/// Every share is gone: the client answers as the program does instead of dividing by zero.
#[test]
fn a_pool_without_shares_answers_a_redemption() {
    let (mut world, p) = World::graduated();
    world.wind_down(&p);
    world.resolve(&p, &[]);
    for user in ["alice", "bob", "carol"] {
        let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
        world.ok("RedeemResolved", ix, &[&wallet(user)]);
    }
    assert_eq!(world.total(&p), 0);
    for shares in [0, 1] {
        assert_eq!(world.redemption_agrees(&p, "empty", shares, 0, ACCEPT_ZERO), 1431);
    }
}

/// The pool is short more than its money can lose: Core refuses its refresh, and the client names Core's
/// liquidation wherever Core takes it. The loss of money is written into the account, as in `market.rs`.
#[test]
fn the_client_names_the_liquidation_of_a_pool_that_cannot_pay() {
    let (mut world, p) = World::positioned(50_000_000);
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    assert!(world.u(p.key, pol::LOCKED) > 0);
    world.patch_u64(p.portfolio, pfl::CAPITAL, USDC);
    world.mark_to(&p, 70_000_000);

    let told = |world: &World, what: &str, step: &str| {
        let ask = serde_json::json!({ "clock": world.clock_asked(), "redeem": { "shares": "1", "held": world.held(&p, "alice").to_string() } });
        let answer = world.answer(&p, None, serde_json::json!({}), ask);
        for name in ["settlement", "redemption"] { assert_eq!(answer[name]["waits"]["send"], step, "{what}: {answer}"); }
        let refresh = send(&mut world.clone(), &[], &[compute_limit(1_400_000), world.ix_refresh(&p, p.portfolio)]);
        assert!(!refresh.accepted, "{what}: the pool can be refreshed");
        (world.settlement_agrees(&p, what), world.redemption_agrees(&p, what, 1, 0, ACCEPT_ZERO))
    };
    assert_eq!(told(&world, "active", "liquidate"), (107, 1407));
    let mut later = world.clone();
    later.pass(120);
    assert_eq!(told(&later, "active, a little old", "liquidate"), (1471, 1407));
    let mut old = world.clone();
    old.pass(10_000);
    assert_eq!(told(&old, "active, too old", "startWindDown"), (1413, 1407));
    world.wind_down(&p);
    assert_eq!(told(&world, "winding down", "liquidate"), (1413, 1407));
}

/// The pool lacks one atom for its loss and its market's reward is not settled: the fee settlement, which
/// refreshes nothing, credits what is missing, and the client names it instead of the liquidation.
#[test]
fn the_client_names_the_fee_settlement_that_keeps_a_pool_from_liquidation() {
    let (mut world, p) = World::positioned(50_000_000);
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    assert!(world.u(p.key, pol::LOCKED) > 0);
    // Only an opening pays a fee: a second trader sells a little, which reduces the pool's position.
    world.trader("ann", 100 * USDC);
    world.trade(&p, "ann", false, false, world.capacity(&p) / 100);
    world.mark_to(&p, 70_000_000);
    assert!(world.u(p.market, mkt::REWARD) > 1, "the trade left no reward");
    // Core's loss of the pool's short position, one atom more than the unpaid gain, the lock and the capital.
    let (own, market) = (world.data(p.portfolio), world.data(p.market));
    let leg = pfl::LEGS + usize::from(world.position(&p, p.portfolio).unwrap().place) * pfl::LEG;
    let [units, entry, gain, lock] = [48, 56, 64, 88].map(|at| u128::from(u64_at(&own, leg + at)));
    let lost = (units * (entry - u128::from(u64_at(&market, 312)))).div_ceil(10_000_000_000);
    world.patch_u64(p.portfolio, pfl::CAPITAL, u64::try_from(lost - gain - lock - 1).unwrap());

    let mut winding = world.clone();
    winding.wind_down(&p);
    for (mut world, what, code, next) in [(world, "active", 107, None), (winding, "winding down", 1413, Some("clearPosition"))] {
        let ask = |world: &World| {
            let ask = serde_json::json!({ "clock": world.clock_asked(), "redeem": { "shares": "1", "held": world.held(&p, "alice").to_string() } });
            world.answer(&p, None, serde_json::json!({}), ask)
        };
        let told = ask(&world);
        for name in ["settlement", "redemption"] { assert_eq!(told[name]["waits"]["send"], "settleFees", "{what}: {told}"); }
        let refresh = send(&mut world.clone(), &[], &[compute_limit(1_400_000), world.ix_refresh(&p, p.portfolio)]);
        assert!(!refresh.accepted, "{what}: the pool can be refreshed before the settlement");
        assert_eq!(world.settlement_agrees(&p, what), code);
        assert_eq!(world.redemption_agrees(&p, what, 1, 0, ACCEPT_ZERO), 1407);
        world.must(&[compute_limit(1_400_000), world.ix_settle_fees(&p)], &[]);
        world.refresh(&p, p.portfolio);
        let told = ask(&world);
        for name in ["settlement", "redemption"] {
            let step = told[name]["waits"]["send"].as_str();
            assert!(step != Some("settleFees") && step != Some("liquidate"), "{what}: {told}");
            if let Some(next) = next { assert_eq!(step, Some(next), "{what}: {told}"); }
        }
        world.settlement_agrees(&p, what);
        world.redemption_agrees(&p, what, 1, 0, ACCEPT_ZERO);
    }
}
