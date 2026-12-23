// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Compute and size with the programs that exist: the real Curve, Register and Token program, test
// programs in the place of Wrapper and Verifier. The figure for a real graduation needs those two,
// FEED, Core, Adapter and Matcher.

fn measurement_cases(s: &mut Suite) {
    s.group = "CRV-COMPUTE";
    let site = site_a();
    let mut world = World::full();
    let g = world.graduation();
    let row = s.graduates(&mut world, "compute of the graduation without a market", "Platform part of a graduation: receivers, handover, deposit, finalisation and commit; no market is created and nothing about it is verified", &g);
    row.measured = true;
    row.check(row.out.cu <= 1_400_000, "within the compute limit");
    let mut world = World::full();
    let g = world.graduation_with(14, (0..255).map(|i| i as u8).collect(), wrapper()).prepared(&mut world);
    let row = s.graduates(&mut world, "compute with the largest release tail", "Cost of 16 tail accounts and 255 tail bytes in the platform part", &g);
    row.measured = true;
    let mut world = World::with_head();
    let step = step_open(&mut world);
    s.step(&mut world, "compute of Open", "Four creations and the reservation", &step).measured = true;
    let step = step_buy(&mut world, &site, "alice", 1_000_000);
    s.step(&mut world, "compute of BuyV1", "Purchase", &step).measured = true;
    let held = world.tokens(shares_of("alice", site.shares(0)));
    let step = step_sell(&mut world, &site, "alice", held / 2, false);
    s.step(&mut world, "compute of SellV1", "Sale", &step).measured = true;
    let step = step_sell(&mut world, &site, "alice", held - held / 2, false);
    s.step(&mut world, "compute of SellV1, last shares", "Sale that also restores the opening state", &step).measured = true;
    let step = step_sweep(&mut world, &site);
    s.step(&mut world, "compute of SweepV1", "Sweep", &step).measured = true;
    let mut world = ownerless();
    let step = step_recovery(&mut world, &site);
    s.step(&mut world, "compute of RecoveryResetV1", "Transfer of the reserve and restart", &step).measured = true;
}
