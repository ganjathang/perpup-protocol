// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// SweepV1 (section 7.7).

fn sweep_cases(s: &mut Suite) {
    s.group = "CRV-SWEEP";
    let site = site_a();
    let base = World::funded();
    let ix = ix_sweep(&site);
    let at = |position: usize, k: Address| edited(&ix, |_, a| a[position].pubkey = k);
    for (position, name) in [(3, "quote mint"), (5, "token program")] {
        s.code(&base, &format!("sweep: another {name}"), at(position, named("another account")), &[], 1152, &format!("account {position} is not the {name}"));
    }
    let mut world = base.clone();
    world.patch(site.key, |a| a.data[crv::PHASE] = HANDOVER);
    s.code(&world, "sweep: during a handover", ix.clone(), &[], 1162, "a handover is under way");
    treasury_cases(s, &base, &ix);
    for (position, name) in [(1, "reserve escrow"), (2, "fee escrow")] {
        s.code(&base, &format!("sweep: another {name}"), at(position, quote_of("alice")), &[], 1168, &format!("account {position} is not the curve's {name}"));
    }
    s.code(&base, "sweep: another rent destination", at(6, wallet("stranger").pubkey()), &[], 1163, "account 6 is not the curve's payer");
    for (name, k, held) in [("reserve escrow", site.escrow(), base.curve(&site).u(crv::RESERVE)), ("fee escrow", site.fee_escrow(), base.curve(&site).u(crv::FEE_HELD))] {
        let mut world = base.clone();
        world.patch_u64(k, 64, held - 1);
        s.code(&world, &format!("sweep: {name} short by one atom"), ix.clone(), &[], 1189, "the escrow holds less than its ledger");
    }
    // The reserve escrow has something to pay, but nothing may move while the fee escrow is wrong.
    let mut world = base.clone();
    world.run(|w| step_donation(w, "carol", site.escrow(), 100));
    world.patch_u64(site.fee_escrow(), 64, base.curve(&site).u(crv::FEE_HELD) - 1);
    s.code(&world, "sweep: donation in one escrow, the other short", ix.clone(), &[], 1189, "the fee escrow holds less than its ledger").before_any_call();
    let mut world = base.clone();
    world.patch(site.fee_escrow(), |a| *a = Account { lamports: 0, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 });
    world.patch_u64(site.escrow(), 64, 0);
    s.code(&world, "sweep: one escrow short, the other closed", ix.clone(), &[], 1168, "only a graduated curve may have a closed escrow").before_any_call();

    let mut world = base.clone();
    let step = step_sweep(&mut world, &site);
    s.step(&mut world, "sweep: fees below the buffer contribution", "Fees that a graduation will need stay in the escrow", &step)
        .check(world.curve(&site).u(crv::PAID_FEES) == 0, "no fee was paid out");
    // The worked example of section 7.7: 100 atoms unsolicited, 80 atoms of fees, a buffer of 80.
    let mut world = World::open_with(1_000_000, 80);
    world.run(|w| step_buy(w, &site, "alice", 2_000_000));
    let held = world.curve(&site).u(crv::FEE_HELD);
    world.run(|w| step_donation(w, "carol", site.escrow(), 100));
    let step = step_sweep(&mut world, &site);
    let c = s.step(&mut world, "sweep: donation while the fees equal the buffer", "A donation is swept as a donation and never counted as a fee", &step);
    c.check(held == 8_000, "the fees are exactly the buffer contribution");
    c.check(world.curve(&site).u(crv::PAID_DONATIONS) == 100 && world.curve(&site).u(crv::PAID_FEES) == 0 && world.curve(&site).u(crv::FEE_HELD) == held, "100 atoms of donations, no fees, the buffer is untouched");

    // All four sources at once, in every open phase.
    let mut mixed = ownerless();
    mixed.run(|w| step_recovery(w, &site));
    mixed.run(|w| step_buy(w, &site, "alice", 2 * TARGET));
    for (k, amount) in [(site.escrow(), 41), (site.fee_escrow(), 43)] {
        mixed.run(|w| step_donation(w, "carol", k, amount));
    }
    let mut world = mixed.clone();
    let step = step_sweep(&mut world, &site);
    let row = s.step(&mut world, "sweep: all four sources, frozen curve", "Donations of both escrows, ownerless reserve and fees above the buffer are paid and counted apart", &step);
    let c = world.curve(&site);
    row.check(c.u(crv::PAID_DONATIONS) == 84 && c.u(crv::PAID_OWNERLESS) > 0 && c.u(crv::PAID_FEES) > 0 && c.u(crv::FEE_HELD) == c.buffer_due(), "every counter moved, and the buffer contribution stays");
    let mut full = mixed.clone();
    for at in [crv::PAID_FEES, crv::PAID_OWNERLESS, crv::PAID_DONATIONS] { full.patch_u64(site.key, at, u64::MAX); }
    let step = step_sweep(&mut full, &site);
    let row = s.step(&mut full, "sweep: every paid counter at its limit", "Lifetime counters wrap and never refuse; the treasury gets the same amounts", &step);
    row.check(full.tokens(treasury()) == world.tokens(treasury()), "the treasury holds what it holds without the wrap");
    let step = step_sweep(&mut world, &site);
    s.step(&mut world, "sweep: replay on a frozen curve", "A repeated sweep pays nothing", &step).check(world.tokens(treasury()) == u64_at(&step.wrote.last().unwrap().1, 64), "the treasury is unchanged");
    let g = world.graduation();
    s.graduates(&mut world, "sweep: graduation afterwards", "A sweep before the graduation takes nothing the graduation needs", &g);

    s.group = "CRV-GRADUATED";
    let mut world = mixed;
    let g = world.graduation();
    s.graduates(&mut world, "graduation: with donations and ownerless money", "Donations and ownerless reserve stay behind and do not enter the market", &g);
    let rent = world.lamports(site.escrow()) + world.lamports(site.fee_escrow());
    let before = world.lamports(opener().pubkey());
    let step = step_sweep(&mut world, &site);
    s.step(&mut world, "sweep: after the graduation", "Everything left is paid, and both escrows close", &step)
        .check(!world.exists(site.escrow()) && !world.exists(site.fee_escrow()), "both escrows are gone")
        .check(world.lamports(opener().pubkey()) - before == rent, "the creation payer got the rent of both");
    let c = world.curve(&site);
    s.sequence("graduated ledger is settled", "After the last sweep nothing is held and every category is paid", |t| {
        t.check(c.u(crv::FEE_HELD) == 0 && c.u(crv::OWNERLESS_HELD) == 0 && c.u(crv::RESERVE) == 0, "nothing is held");
        t.check(c.violations(0, 0).is_empty(), "the ledger rules hold with closed escrows");
    });
    let step = step_sweep(&mut world, &site);
    s.step(&mut world, "sweep: both escrows closed", "A repeated call succeeds and transfers nothing", &step);
    // One closed, one open: a donation arrives at the still open escrow before the sweep.
    let mut world = World::graduated();
    world.run(|w| step_donation(w, "carol", site.escrow(), 9));
    let step = step_sweep(&mut world, &site);
    s.step(&mut world, "sweep: donation after the graduation", "A late donation is paid out before the escrow closes", &step);
    let mut world = World::funded();
    world.patch(site.escrow(), |a| *a = Account { lamports: 0, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 });
    s.code(&world, "sweep: closed escrow of an open curve", ix, &[], 1168, "only a graduated curve may have a closed escrow");
}

/// The treasury account at position 4 (1164).
fn treasury_cases(s: &mut Suite, base: &World, ix: &Instruction) {
    let mut world = base.clone();
    let owner = key(ids::TREASURY_OWNER);
    let frozen = { let mut d = token_bytes(quote(), owner, 0); d[108] = 2; d };
    for (what, data) in [("of another owner", token_bytes(quote(), wallet("carol").pubkey(), 0)), ("of another mint", token_bytes(named("mint B"), owner, 0)), ("that is frozen", frozen)] {
        let k = named(&format!("sweep: treasury account {what}"));
        world.seed(k, data);
        s.code(&world, &format!("sweep: treasury account {what}"), edited(ix, |_, a| a[4].pubkey = k), &[], 1164, &format!("the destination is an account {what}"));
    }
    let copy = world.copy_of(treasury());
    s.code(&world, "sweep: copied treasury account", edited(ix, |_, a| a[4].pubkey = copy), &[], 1164, "the destination is a third party's copy");
}
