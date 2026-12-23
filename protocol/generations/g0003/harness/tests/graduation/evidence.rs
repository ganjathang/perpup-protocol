// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Graduations against rounds of the real FEED: one round behind, old, armed, and with a publisher
// whose clock differs from the cluster's.

fn evidence_cases(s: &mut Suite) {
    s.group = "GRAD-ROUND";
    let refused = |s: &mut Suite, world: &World, g: &Graduation, name: &str, (program, code): (&'static str, u32), condition: &str| {
        s.graduation(world, name, g, Expect::Code(program, code), condition);
    };
    let mut world = World::ready();
    world.pass(2);
    let next = world.round(site_a().mint, 0, 5_100_000);
    world.deliver(&next);
    let mut g = world.graduation();
    world.must(&[ix_publish(site_a().mint, 1)], &[]);
    world.pass(2);
    let next = world.round(site_a().mint, 0, 5_200_000);
    world.deliver(&next);
    g.publish = false;
    refused(s, &world, &g, "evidence one round behind", ("Verifier", 1368), "the price account shows the round before the current one");
    g.publish = true;
    s.graduates(&mut world, "the same state with Publish", "Publish in the same transaction brings the price account to the current round", &g, 52_000_000, 2 * DEPTH);

    // The price account is current, then nothing is published for a while. The Curve judges the age
    // first, at the handover; the Verifier's own bounds are in the group VER-EVIDENCE.
    let mut world = World::ready();
    world.must(&[ix_publish(site_a().mint, 1)], &[]);
    let (slot, now) = world.now();
    for (name, slots, seconds, code, condition) in [("a round one slot too old", EVIDENCE_AGE_SLOTS + 1, 30, ("Curve", 1128), "the signed slot is one slot beyond the limit"), ("a round 61 s old", 100, 61, ("Curve", 1126), "the observation is 61 s old")] {
        let mut world = world.clone();
        world.clock(slot + slots, now + seconds);
        refused(s, &world, &world.graduation(), name, code, condition);
    }
    world.clock(slot + EVIDENCE_AGE_SLOTS, now + 60);
    let g = world.graduation();
    s.graduates(&mut world, "a round at both age limits", "The oldest round that graduates", &g, 50_000_000, 2 * DEPTH);

    // A movement above the limit arms the reference; the last accepted round stays.
    let mut world = World::ready();
    world.pass(2);
    let jump = world.round(site_a().mint, 0, 9_000_000);
    world.deliver(&jump);
    assert_eq!(world.data(ref_key(site_a().mint))[13], 1, "the movement limit is armed");
    refused(s, &world, &world.graduation(), "a price jump of 80 % two seconds ago", ("Verifier", 1361), "the FEED's movement limit is armed");

    s.group = "GRAD-CLOCK";
    for offset in [10, 30, -60] {
        let mut world = World::ready();
        world.pass(120);
        let mut round = world.round(site_a().mint, 0, 5_000_000);
        round.time += offset;
        world.deliver(&round);
        let g = world.graduation();
        s.graduates(&mut world, &format!("publisher clock {offset:+} s"), "A publisher within the bounds of section 9.4 does not stop a graduation", &g, 50_000_000, 2 * DEPTH);
    }
    for (offset, bound) in [(45, "30 s ahead"), (31, "30 s ahead"), (-61, "60 s behind")] {
        let mut world = World::ready();
        world.pass(120);
        let mut round = world.round(site_a().mint, 0, 5_000_000);
        round.time += offset;
        let ixs = ix_observe(&world, &round, 1);
        s.case(&mut world, &format!("publisher clock {offset:+} s"), "The FEED refuses the message, so no such round reaches a graduation", &ixs, &[], Expect::Code("Feed", 1010), &format!("the observation is more than {bound}"));
    }
    for offset in [10, 30, 45] { continuous(s, offset); }
}

/// Every two seconds one round from a publisher whose clock runs ahead, and a graduation after each.
fn continuous(s: &mut Suite, offset: i64) {
    let accepted = offset <= 30;
    let proves = if accepted { "The FEED takes every round and the mint can graduate after any of them" } else {
        "The FEED refuses every round; the mint can graduate until the last accepted round is 60 s old or at the slot limit" };
    let mut world = World::ready();
    let first = world.now();
    s.sequence(&format!("continuous publication {offset} s ahead"), proves, |steps| {
        for i in 1..=40u64 {
            world.pass(2);
            let mut round = world.round(site_a().mint, 0, 5_000_000 + 1_000 * i);
            round.time += offset;
            if accepted {
                world.deliver(&round);
                let time = u64_at(&world.data(ref_key(site_a().mint)), 64) as i64;
                steps.check(time == round.time, &format!("round {i} is the current one"));
            } else {
                for venue in [1, 2] {
                    let ix = ix_observe(&world, &round, venue);
                    let out = send(&mut world, &[], &ix);
                    steps.check(out.matches(&Expect::Code("Feed", 1010)), &format!("round {i}, venue {venue}: refused by the FEED {}", out.error));
                    steps.transactions += 1;
                }
            }
            let (slot, now) = world.now();
            let expect = if accepted || (now - first.1 <= 60 && slot - first.0 <= EVIDENCE_AGE_SLOTS) { Expect::Ok } else { Expect::Code("Curve", 1126) };
            let out = send(&mut world.clone(), &[], &world.graduation().ixs());
            steps.check(out.matches(&expect), &format!("graduation after round {i}: {expect:?} {}", out.error));
            steps.transactions += 1;
        }
    });
}
