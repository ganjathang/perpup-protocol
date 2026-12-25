// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the released Register records about this line's market: its recommendation and its end, each
// behind the Verifier's assertion.

fn ix_recommend_pool(world: &World, p: &Pool) -> Instruction {
    let s = &p.site;
    Instruction { program_id: register(), data: vec![11], accounts: vec![rs(operator().pubkey()), r(config_key()), w(slot_key(s.mint)), r(s.record().0), r(verifier()), r(world.head()),
        r(p.market), r(p.portfolio), r(p.matcher), r(p.adapter), r(p.price()), r(p.reference()), r(p.key)] }
}

#[test]
fn the_register_records_a_recommendation_and_a_resolution() {
    let (mut world, p) = World::graduated();
    let release = world.head();
    let recommend = ix_recommend_pool(&world, &p);
    let resolved = ix_mark_resolved(&p.site, release, p.market, p.key);
    world.refused("an open market is not resolved", resolved.clone(), &[], "Verifier", 1364);
    let out = world.ok("RecommendMarket", recommend.clone(), &[&operator()]);
    assert_eq!(out.calls, ["Verifier"]);

    let mut later = world.clone();
    later.pass(3_600);
    later.refused("a market nobody updates", ix_recommend_pool(&later, &p), &[&operator()], "Verifier", 1395);

    world.wind_down(&p);
    world.refused("winding down", recommend, &[&operator()], "Verifier", 1343);
    world.refused("winding down is no end", resolved.clone(), &[], "Verifier", 1364);
    world.resolve(&p, &[]);
    world.ok("MarkResolved", resolved, &[]);
}
