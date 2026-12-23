// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// ReserveCurve and CommitGraduation around a funding curve that is bound to a release older than
// the head (sections 6.1, 13 and 22.26). The curve account is written by the test.

fn curve_bound_to(version: u64) -> Vec<u8> {
    let mut d = vec![0; 576];
    put(&mut d, 0, b"PUCURVE7");
    put(&mut d, 496, &version.to_le_bytes());
    d
}

fn overtaken_cases(s: &mut Suite) {
    s.group = "REG-OVERTAKEN";
    let (first, second) = (market_a(0), market_a(1));
    let (slot, curve) = (slot_key(first.mint), first.curve().0);
    let with = |world: &World, data: Vec<u8>, owner: Address| {
        let mut world = world.clone();
        let lamports = world.rent(data.len());
        world.sim.set_account(curve, Account { lamports, data, owner, executable: false, rent_epoch: 0 });
        world
    };
    let naming = |world: &World, m: &Market, k: Address| {
        let mut inner = reserve_inner(world, m);
        inner.accounts[5].pubkey = k;
        as_curve(m, inner)
    };
    let mut held = World::reserved();
    held.release();
    let good = with(&held, curve_bound_to(1), curve_program());
    for (name, world, condition) in [
        ("bound to the head", with(&held, curve_bound_to(2), curve_program()), "the curve already funds a market of the head"),
        ("bound to a later version", with(&held, curve_bound_to(3), curve_program()), "the version is not below the head's"),
        ("bound to no release", with(&held, curve_bound_to(0), curve_program()), "an empty curve binds itself to the head"),
        ("of another program", with(&held, curve_bound_to(1), third_party()), "the account is not the Curve's"),
        ("of another size", with(&held, [curve_bound_to(1), vec![0]].concat(), curve_program()), "the account is no curve record"),
        ("with another magic", with(&held, [&[0][..], &curve_bound_to(1)[1..]].concat(), curve_program()), "the account is no curve record"),
    ] {
        s.code(&world, &format!("overtake a funding curve {name}"), naming(&world, &second, curve), &[], 1217, condition);
    }
    let before = with(&World::reserved(), curve_bound_to(1), curve_program());
    s.code(&before, "overtake before a newer activation", naming(&before, &second, curve), &[], 1217, "the bound release is the head");
    let mut world = good.clone();
    let copy = world.copy_of(curve);
    for (name, k) in [("a copy of it", copy), ("the system program", SYSTEM), ("the slot's next record", second.record())] {
        s.code(&world, &format!("overtake a funding curve naming {name}"), naming(&world, &second, k), &[], 1217, "account 5 is not the curve that holds the slot");
    }
    s.code(&good, "overtake with a skipped epoch", naming(&good, &market_a(2), curve), &[], 1216, "the epoch is not lastEpoch + 1");
    let mut full = good.clone();
    full.patch(slot, |a| put(&mut a.data, 10, &65_535u16.to_le_bytes()));
    s.code(&full, "overtake after the last epoch", naming(&full, &second, curve), &[], 1226, "the epoch cannot increase");

    let mut world = good.clone();
    let expected = MintSlotV1 { funding_curve: second.curve().0, last_epoch: 1, instance_bump: market_key(second.mint, 1).1, ..world.slot(first.mint) };
    s.accepted(&mut world, "overtake a funding curve of an older release", "The slot goes to the next epoch; nothing else in it changes", naming(&good, &second, curve), &[])
        .wrote(&world, &[(slot, expected.bytes(), "slot")], &[]);

    // The older curve commits its market into its own release.
    let old_release = |world: &World| {
        let mut inner = commit_inner(world, &first);
        inner.accounts[3].pubkey = release_key(1);
        put(&mut inner.data, 36, &1u64.to_le_bytes());
        as_curve(&first, inner)
    };
    let counted = MintSlotV1 { committed: 1, ..world.slot(first.mint) };
    let record = MarketInstanceV1 { release: release_key(1), release_seq: 1, ..world.expected_market(&first) };
    let mut both = world.clone();
    let ix = old_release(&both);
    s.accepted(&mut both, "commit of an overtaken curve", "Its market record is created; of the slot only the counter changes", ix.clone(), &[])
        .wrote(&both, &[(first.record(), record.bytes(), "market record"), (slot, counted.bytes(), "slot")], &[keeper().pubkey()]);
    s.code(&both, "commit of an overtaken curve twice", ix, &[], 1222, "the market record of its epoch exists");
    let after = MintSlotV1 { funding_curve: ZERO, last_instance: second.record(), last_release_seq: 2, committed: 2, ..both.slot(first.mint) };
    let ix = ix_commit(&both, &second);
    s.accepted(&mut both, "commit of the newer curve after it", "The newer epoch frees the slot as usual", ix, &[]).check(both.data(slot) == after.bytes(), "the slot names the market of epoch 1");
    let mut newer = world.clone();
    newer.commit(&second);
    let ix = old_release(&newer);
    let kept = MintSlotV1 { committed: 2, ..newer.slot(first.mint) };
    s.accepted(&mut newer, "commit of an overtaken curve after the newer one", "The last market and its release stay those of the newer epoch", ix, &[]).check(newer.data(slot) == kept.bytes(), "only the counter changed");
}
