// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The client's two answers with an amount, `settlement` and `resolvedRedemption`, against the program in
// drawn states: it names the amount that is paid, or the code the program refuses with.

impl World {
    fn ix_redeem_signed(&self, p: &Pool, user: &str, shares: u64, min_out: u64, flags: u8) -> Instruction {
        let mut ix = self.ix_redeem_resolved(p, user, shares);
        ix.data = [&[7][..], &shares.to_le_bytes(), &min_out.to_le_bytes(), &[flags]].concat();
        ix
    }
    /// The program does with `ix` what `answer` says: `paid` moves by the amount, or the Wrapper refuses
    /// with the code. Returns the code.
    #[track_caller]
    fn agrees(&self, what: &str, answer: &serde_json::Value, amount: &str, ix: Instruction, signer: &Keypair, paid: Address) -> u64 {
        let mut after = self.clone();
        let before = after.tokens(paid);
        let out = send(&mut after, &[signer], &[compute_limit(1_400_000), ix]);
        match answer["waits"]["code"].as_u64() {
            Some(code) => {
                assert!(out.matches(&Expect::Code("Wrapper", u32::try_from(code).unwrap())), "{what}: told {answer}, got {} from {}", out.error, out.program);
                code
            }
            None => {
                assert!(out.accepted, "{what}: told {answer}, got {} from {}", out.error, out.program);
                assert_eq!(after.tokens(paid) - before, number(&answer[amount]), "{what}");
                0
            }
        }
    }
    fn settlement_agrees(&self, p: &Pool, what: &str) -> u64 {
        let ask = serde_json::json!({ "clock": self.clock_asked() });
        let answer = self.answer(p, None, serde_json::json!({}), ask)["settlement"].clone();
        self.agrees(what, &answer, "payment", self.ix_settle_locked(p), &opener(), p.release_escrow)
    }
    fn redemption_agrees(&self, p: &Pool, what: &str, shares: u64, min_out: u64, flags: u8) -> u64 {
        let held = self.held(p, "alice");
        let ask = serde_json::json!({ "redeem": { "shares": shares.to_string(), "held": held.to_string(), "minOut": min_out.to_string(), "flags": flags } });
        let answer = self.answer(p, None, serde_json::json!({}), ask)["redemption"].clone();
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
        2 => world.pass([30, 90, 130, 4_000][draw.below(4) as usize]),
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
