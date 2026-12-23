// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// RecoveryResetV1 (section 7.5).

/// Alice holds shares of a curve whose reserve is exactly `reserve`; an hour has passed.
fn with_reserve(reserve: u64) -> World {
    let mut world = World::open();
    // The smallest maximum spend whose net amount is `reserve`.
    let spend = (u128::from(reserve) * (BPS + u128::from(FEE_BPS))).div_ceil(BPS) as u64;
    world.run(|w| step_buy(w, &site_a(), "alice", spend));
    assert_eq!(world.curve(&site_a()).u(crv::RESERVE), reserve);
    world.wait(3_600);
    world
}

fn recovery_cases(s: &mut Suite) {
    s.group = "CRV-RECOVERY";
    let site = site_a();
    let base = ownerless();
    let ix = ix_recovery(&base, &site);
    let at = |position: usize, k: Address| edited(&ix, |_, a| a[position].pubkey = k);
    for (position, name) in [(4, "quote mint"), (5, "token program")] {
        s.code(&base, &format!("recovery: another {name}"), at(position, named("another account")), &[], 1152, &format!("account {position} is not the {name}"));
    }
    for (position, name) in [(1, "share mint"), (2, "reserve escrow"), (3, "fee escrow")] {
        s.code(&base, &format!("recovery: another {name}"), at(position, quote_of("alice")), &[], 1168, &format!("account {position} is not the curve's {name}"));
    }
    let funded = World::funded();
    s.code(&funded, "recovery: shares exist", ix_recovery(&funded, &site), &[], 1193, "a reserve with holders is never taken");
    let mut world = World::funded();
    let mint = site.shares(0);
    for user in ["alice", "bob"] {
        let burned = world.tokens(shares_of(user, mint)) - u64::from(user == "bob");
        world.run(|w| step_burn(w, user, mint, burned));
    }
    s.code(&world, "recovery: one share atom exists", ix_recovery(&world, &site), &[], 1193, "one share atom is still a holder");
    let step = step_sell(&mut world, &site, "bob", 1, false);
    s.step(&mut world, "sell: the last share atom", "The holder of the last share atom receives the whole reserve", &step);
    let step = step_recovery(&mut World::open(), &site);
    s.step(&mut World::open(), "recovery: empty curve", "Without reserve and shares nothing moves", &step);
    let mut world = base.clone();
    let before = world.curve(&site);
    world.run(|w| step_donation(w, "carol", site.escrow(), 12_345));
    let step = step_recovery(&mut world, &site);
    s.step(&mut world, "recovery: with a donation in the escrow", "Exactly the contractual reserve moves; the donation stays in the escrow", &step)
        .check(world.tokens(site.escrow()) == 12_345, "the donation is still there");
    let after = world.curve(&site);
    s.rows.last_mut().unwrap().check([crv::OPENED, crv::TARGET, crv::FEE_BPS, crv::TERMS].iter().all(|at| after.u(*at) == before.u(*at)) && after.nonce() == 0 && after.key(crv::SHARES) == mint,
        "opening time, terms, nonce and share mint are unchanged");
    let step = step_recovery(&mut world, &site);
    s.step(&mut world, "recovery: again after a total burn", "With reserve zero the recovery reset succeeds and moves nothing", &step);
    // The four levels of the acceptance list: 2, 5 and 50 percent, and full after reopening. Only users sign and pay.
    for (percent, name) in [(2u64, "2 percent"), (5, "5 percent"), (50, "50 percent"), (100, "a full, reopened curve")] {
        let mut world = with_reserve(TARGET / 100 * percent);
        let held = world.tokens(shares_of("alice", mint));
        if percent == 100 {
            world.run_by("alice", |w| step_burn(w, "alice", mint, held));
            s.code(&world, "recovery: frozen curve", ix_recovery(&world, &site), &[], 1182, "a frozen curve is reopened first");
            world.wait(600);
            world.run_by("alice", |w| step_reopen(w, &site));
        } else {
            world.run_by("alice", |w| step_burn(w, "alice", mint, held));
        }
        let step = step_recovery(&mut world, &site);
        s.step_by(&mut world, &wallet("alice"), &format!("recovery: {name}"), "The reserve without holders becomes ownerless money of the fee escrow, and the curve starts again", &step);
        let step = step_buy(&mut world, &site, "bob", 1_000_000);
        s.step_by(&mut world, &wallet("bob"), &format!("recovery: purchase after {name}"), "The restarted curve sells at the opening price", &step);
    }
    price_path_cases(s);
    lifetime_cases(s);
}

/// Lifetime counters are totals: at their limit they wrap and refuse nothing (section 5.2).
fn lifetime_cases(s: &mut Suite) {
    s.group = "CRV-LIFETIME";
    let site = site_a();
    let mint = site.shares(0);
    let mut world = World::funded();
    let held = world.tokens(shares_of("alice", mint));
    world.run(|w| step_sell(w, &site, "alice", held, false));
    world.patch_u64(site.key, crv::FEE_ACCRUED, u64::MAX);
    let (reserve, before) = (world.curve(&site).u(crv::RESERVE), world.tokens(quote_of("bob")));
    let held = world.tokens(shares_of("bob", mint));
    let step = step_sell(&mut world, &site, "bob", held, false);
    let fee = (reserve * FEE_BPS).div_ceil(10_000);
    s.step(&mut world, "sell: last holder with feeAccrued at its limit", "A full total of fees does not keep a holder in the curve", &step)
        .check(world.tokens(quote_of("bob")) - before == reserve - fee, "the last holder got the whole reserve less the fee")
        .check(world.curve(&site).u(crv::FEE_ACCRUED) == fee - 1, "feeAccrued went on from zero");
    let step = step_buy(&mut world, &site, "bob", 1_000_000);
    s.step(&mut world, "buy: after feeAccrued wrapped", "The curve goes on trading", &step);
    let mut world = ownerless();
    world.patch_u64(site.key, crv::OWNERLESS_ACCRUED, u64::MAX);
    let reserve = world.curve(&site).u(crv::RESERVE);
    let step = step_recovery(&mut world, &site);
    s.step(&mut world, "recovery: ownerlessAccrued at its limit", "A full total of ownerless money does not stop the recovery reset", &step)
        .check(world.curve(&site).u(crv::OWNERLESS_ACCRUED) == reserve - 1 && world.curve(&site).u(crv::OWNERLESS_HELD) == reserve, "the total wrapped and the held amount is exact");
    let mut world = ownerless();
    world.patch_u64(site.key, crv::OWNERLESS_HELD, u64::MAX);
    s.code(&world, "recovery: ownerlessHeld at its limit", ix_recovery(&world, &site), &[], 1190, "a held counter stays checked");
}

/// The lowest price path a curve reaches, and one that no sequence of instructions reaches: the
/// state with 19 virtual shares is written directly and tests the arithmetic only (section 7.2).
fn price_path_cases(s: &mut Suite) {
    let site = site_a();
    let mint = site.shares(0);
    let mut world = World::open();
    let step = step_buy(&mut world, &site, "alice", 2 * TARGET);
    s.step(&mut world, "buy: lowest reachable price path", "A purchase of the whole target takes 200 share atoms per quote atom and leaves 3,800", &step)
        .check(world.supply(mint) == 200 * TARGET && world.curve(&site).u(crv::VS) == 3_800 * TARGET, "a twentieth of the virtual shares was sold");
    let mut world = World::open();
    world.patch_u64(site.key, crv::VS, 19);
    world.share_account("alice", mint);
    s.code(&world, "buy: price path with 19 virtual shares", ix_buy(&world, &site, "alice", 2 * TARGET), &[&wallet("alice")], 1174, "even the whole target buys less than one share atom");
    let step = step_recovery(&mut world, &site);
    s.step(&mut world, "recovery: price path with 19 virtual shares", "The recovery reset restores the opening price path whatever it was", &step);
    let step = step_buy(&mut world, &site, "alice", 1_000_000);
    s.step(&mut world, "recovery: purchase after an exhausted price path", "The restarted curve sells again", &step);
}
