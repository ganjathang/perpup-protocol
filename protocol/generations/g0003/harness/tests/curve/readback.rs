// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Curve reads balances, supply and authority back after its calls. The real Token program never
// makes these differ, so a faulty test program stands at its address here. Every case is constructed.

/// Replaces the Token program. `keep` is the amount up to which transfers do nothing; `decimals` of
/// the share mint choose the fault of SetAuthority.
fn with_faulty_token(world: &World, keep: u64, decimals: u8) -> World {
    let mut world = world.clone();
    world.patch_u64(quote(), 36, keep);
    world.patch(site_a().shares(0), |a| a.data[44] = decimals);
    world.sim.add_program(TOKEN, &elf("TOKEN"));
    world
}

fn readback_cases(s: &mut Suite) {
    s.group = "CRV-READBACK";
    let site = site_a();
    let (base, g) = prepared();
    let due = base.curve(&site).buffer_due();
    s.graduation_code(&with_faulty_token(&base, u64::MAX, 6), "read back: reserve does not move", &g, 1138, "the reserve receiver does not hold the reserve");
    s.graduation_code(&with_faulty_token(&base, due, 6), "read back: buffer does not move", &g, 1139, "the buffer receiver does not hold the buffer contribution");
    s.graduation_code(&with_faulty_token(&base, 0, 7), "read back: share authority does not move", &g, 1140, "the pool is not the mint authority");
    s.graduation_code(&with_faulty_token(&base, 0, 8), "read back: share supply changes", &g, 1141, "the supply changed with the authority");
    let funded = World::funded();
    let burned = ownerless();
    let mut donated = funded.clone();
    donated.run(|w| step_donation(w, "carol", site.escrow(), 5));
    for (name, world, ix, signer, keep) in [
        ("purchase, no transfer", &funded, ix_buy(&funded, &site, "alice", 1_000_000), Some("alice"), u64::MAX),
        ("purchase, no fee", &funded, ix_buy(&funded, &site, "alice", 1_000_000), Some("alice"), 500_000),
        ("purchase, no new shares", &funded, ix_buy(&funded, &site, "alice", 1_000_000), Some("alice"), 0),
        ("sale, no transfer", &funded, ix_sell(&funded, &site, "alice", 1_000_000_000, false), Some("alice"), u64::MAX),
        ("sale, no burn", &funded, ix_sell(&funded, &site, "alice", 1_000_000_000, false), Some("alice"), 0),
        ("recovery, no transfer", &burned, ix_recovery(&burned, &site), None, u64::MAX),
        ("sweep, no transfer", &donated, ix_sweep(&site), None, u64::MAX),
    ] {
        let keys: Vec<Keypair> = signer.iter().map(|u| wallet(u)).collect();
        s.code(&with_faulty_token(world, keep, 6), &format!("read back: {name}"), ix, &keys.iter().collect::<Vec<_>>(), 1189, "a balance or the supply differs from the expected value");
    }

    // The sale of the last shares of a reopened curve: nothing is restored unless the money moved.
    let mut last = World::full();
    for user in USERS {
        let burned = last.tokens(shares_of(user, site.shares(0))) - u64::from(user == "alice");
        last.run(|w| step_burn(w, user, site.shares(0), burned));
    }
    last.wait(600);
    last.run(|w| step_reopen(w, &site));
    for (name, keep) in [("no transfer", u64::MAX), ("no burn", 0)] {
        let faulty = with_faulty_token(&last, keep, 6);
        let mut tried = faulty.clone();
        s.case(&mut tried, &format!("read back: last sale, {name}"), "A last sale whose calls did not do their work restores nothing", &[ix_sell(&last, &site, "alice", 1, false)], &[&wallet("alice")],
            Expect::Code("Curve", 1189), "a balance or the supply differs from the expected value")
            .check([site.key, site.shares(0), site.escrow(), site.fee_escrow(), shares_of("alice", site.shares(0)), quote_of("alice")].iter().all(|k| tried.data(*k) == faulty.data(*k)),
                "curve, supply and balances have the same bytes as before");
    }
    let step = step_sell(&mut last, &site, "alice", 1, false);
    s.step(&mut last, "read back: last sale again", "The same sale succeeds with the real Token program", &step)
        .check(last.curve(&site).is_at_opening(), "the curve is at its opening state");
}
