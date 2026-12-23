// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP-SIGNED: times are signed numbers in every comparison (section 11). The FEED stores no negative
// time and a request keeps none, so every state here is constructed. LP-REFMINT: the mint that the
// reference stores.

fn signed_cases(s: &mut Suite) {
    let p = pool_a();
    s.group = "LP-SIGNED";
    let bob = wallet("bob");
    let mut world = World::graduated();
    world.next_round(&p, START);
    let request = world.redeems(&p, &redemption("bob", 1_000_000));
    world.patch_u64(request, req::TIME, 0);
    let asked = world.clone();
    world.next_round(&p, START);
    let world = world.aged(request, CANCEL_AFTER_SLOTS);
    let with_times = |time: i64| {
        let mut world = world.clone();
        for (k, at) in [(p.price(), 93), (p.reference(), 64)] { world.patch_u64(k, at, time as u64); }
        world
    };
    for (name, time) in [("minus one", -1), ("the least number", i64::MIN), ("zero", 0)] {
        let world = with_times(time);
        s.not_executed(&world, &p, request, &format!("a round of the time {name}, a request of the time zero, executed"), 1432, "the round is not newer than the request");
        s.cancelled(&world, &p, &bob, request, None, &format!("a round of the time {name}, a request of the time zero, cancelled"), "Neither test finds a newer round");
    }
    let newer = with_times(1);
    s.not_executed(&newer, &p, request, "a round of the time one, a request of the time zero, executed", 1433, "the round is newer, and far too old");
    s.not_cancelled(&newer, &p, &bob, request, "a round of the time one, a request of the time zero, cancelled", 1435, "the round is newer");

    // Armed one second before 1970: the 1,200 seconds end at 1,199.
    let slot = asked.u(request, req::SLOT) + CANCEL_AFTER_SLOTS;
    let armed = |since: i64, now: i64| {
        let mut world = asked.clone();
        world.patch(p.reference(), |a| { a.data[13] = 1; put(&mut a.data, 136, &since.to_le_bytes()); });
        world.clock(slot, now);
        world
    };
    s.not_cancelled(&armed(-1, 1_198), &p, &bob, request, "armed at minus one, 1,199 seconds later", 1438, "the arming holds for 1,200 seconds");
    s.cancelled(&armed(-1, 1_199), &p, &bob, request, None, "armed at minus one, 1,200 seconds later", "The arming has lapsed");
    s.cancelled(&armed(i64::MIN, 5), &p, &bob, request, None, "armed at the least number", "An arming that is far in the past has lapsed");
    s.cancelled(&armed(6, 5), &p, &bob, request, None, "armed one second from now", "An arming of the future does not count");

    // The age of evidence, seen by an instruction that asks for no newer round.
    let ready = World::graduated().with_more_capital(&p, 1);
    for (name, time, usable) in [("sixty seconds ago", -50, true), ("sixty-one seconds ago", -51, false), ("at the least number", i64::MIN, false), ("thirty seconds ahead", 40, true), ("thirty-one seconds ahead", 41, false)] {
        let mut world = ready.clone();
        for (k, at) in [(p.price(), 93), (p.reference(), 64)] { world.patch_u64(k, at, time as u64); }
        world.clock(world.now().0, 10);
        let expect = if usable { Expect::Ok } else { Expect::Code(PROGRAM, 1453) };
        let ix = world.ix_refresh_capacity(&p);
        s.case(&mut world, &format!("evidence of {name}, ten seconds after 1970"), "The age of evidence is a signed difference", &[ix], &[&opener()], expect, "the evidence is not usable");
    }
    reference_mint_cases(s, &p, &asked, request);
}

fn reference_mint_cases(s: &mut Suite, p: &Pool, world: &World, request: Address) {
    s.group = "LP-REFMINT";
    let bob = wallet("bob");
    let mut other = world.aged(request, RETURN_AFTER_SLOTS);
    other.patch(p.reference(), |a| a.data[16] ^= 1);
    for (who, by) in [("the owner", &bob), ("a stranger", &stranger())] {
        s.code(&other, &format!("{who} cancels, the reference stores another mint"), other.ix_cancel(p, by.pubkey(), request, None), &[by], 1405, "the stored mint is the pool's");
    }
    other.wind_down(p);
    s.cancelled(&other, p, &bob, request, None, "the same in wind-down", "Outside an Active market the reference is not read");
}
