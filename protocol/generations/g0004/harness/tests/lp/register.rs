// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the Register records about this line's market: its end, behind the Verifier's assertion.

#[test]
fn the_register_records_a_resolution() {
    let (mut world, p) = World::graduated();
    let release = world.head();
    let resolved = ix_mark_resolved(&p.site, release, p.market, p.key);
    world.refused("an open market is not resolved", resolved.clone(), &[], "Verifier", 1364);
    world.wind_down(&p);
    world.refused("winding down is no end", resolved.clone(), &[], "Verifier", 1364);
    world.resolve(&p, &[]);
    world.ok("MarkResolved", resolved, &[]);
}
