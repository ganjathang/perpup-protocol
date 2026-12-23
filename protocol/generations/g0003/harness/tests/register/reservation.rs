// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode 8, section 6.1.

fn reservation_cases(s: &mut Suite) {
    s.group = "REG-SLOT";
    first_reservation_cases(s);
    curve_signer_cases(s, "reserve", &World::with_head(), ix_reserve, reserve_inner);
    further_reservation_cases(s);
    slot_record_cases(s);
}

fn first_reservation_cases(s: &mut Suite) {
    let base = World::with_head();
    let m = market_a(0);
    let slot = slot_key(m.mint);
    let mut world = base.clone();
    let ix = ix_reserve(&world, &m);
    let expected = MintSlotV1 {
        bump: pda(register(), &[b"mnts", m.mint.as_ref()]).1, instance_bump: market_key(m.mint, 0).1, last_epoch: 0, committed: 0, mint: m.mint,
        funding_curve: m.curve().0, last_instance: ZERO, recommended: ZERO, last_release_seq: 0,
    };
    s.accepted(&mut world, "first reservation of a mint", "The slot is created for epoch 0 and names the curve and the bump of its future market record", ix, &[])
        .wrote(&world, &[(slot, expected.bytes(), "slot")], &[keeper().pubkey()])
        .check(world.lamports(slot) == world.rent(160), "the slot holds exactly the funding");
    s.code(&world, "second curve of epoch 0", ix_reserve(&world, &m), &[], 1217, "a curve holds the slot");
    s.code(&world, "curve of epoch 1 while epoch 0 is funding", ix_reserve(&world, &market_a(1)), &[], 1217, "a curve holds the slot");
    let ix = ix_reserve(&world, &market_b(0));
    s.accepted(&mut world, "reservation of another mint", "Slots of different mints are independent", ix, &[])
        .check(world.slot(m.mint).funding_curve == m.curve().0, "the first mint's slot is unchanged");

    s.code(&World::initialized(0), "reserve before the first activation", ix_reserve(&World::initialized(0), &m), &[], 1202, "no head exists");
    s.code(&base, "first reservation with epoch 1", ix_reserve(&base, &market_a(1)), &[], 1216, "a new slot starts with epoch 0");
    let edit = |change: fn(&mut Instruction)| {
        let mut inner = reserve_inner(&base, &m);
        change(&mut inner);
        as_curve(&m, inner)
    };
    s.code(&base, "reserve with a wrong system program", edit(|ix| ix.accounts[4].pubkey = TOKEN), &[], 1200, "account 4 is not the system program");
    s.code(&base, "reserve a new slot at another address", edit(|ix| ix.accounts[3].pubkey = slot_key(named("mint B"))), &[], 1252, "the absent slot is not at the address of the mint");
    s.code(&base, "reserve a new slot with a market record", edit(|ix| ix.accounts[5].pubkey = named("nothing here")), &[], 1270, "a new slot has no last market record");
    s.code(&base, "reserve a new slot naming the head release", edit(|ix| ix.accounts[5].pubkey = release_key(1)), &[], 1270, "a new slot has no last market record");
}

/// The signer checks that ReserveCurve and CommitGraduation share.
fn curve_signer_cases(s: &mut Suite, name: &str, base: &World, outer: fn(&World, &Market) -> Instruction, inner: fn(&World, &Market) -> Instruction) {
    let m = market_a(0);
    let mut direct = inner(base, &m);
    direct.accounts[0].is_signer = false;
    s.code(base, &format!("{name} without the curve signature"), direct.clone(), &[], 1214, "the curve address did not sign");
    direct.accounts[0] = rs(stranger().pubkey());
    s.code(base, &format!("{name} signed by a wallet"), direct, &[&stranger()], 1214, "the signer is not a curve address");
    // The proxy signs for the curve of mint A, epoch 0; the forwarded data starts at byte 39.
    for (what, at) in [("mint", 39 + 1), ("epoch", 39 + 33), ("bump", 39 + 35)] {
        let mut ix = outer(base, &m);
        ix.data[at] ^= 1;
        s.code(base, &format!("{name} for another {what} than the signing curve"), ix, &[], 1214, &format!("the {what} in the data does not give the signer's address"));
    }
    let (derived, bump) = pda(operator_proxy(), &[b"curv", m.mint.as_ref(), &0u16.to_le_bytes()]);
    let mut ix = inner(base, &m);
    ix.accounts[0] = rs(derived);
    ix.data[35] = bump;
    s.code(base, &format!("{name} signed by another program"), forwarded(operator_proxy(), b"curv", m.mint, 0, bump, ix), &[], 1214, "the address has the right seeds under another program");
}

fn further_reservation_cases(s: &mut Suite) {
    let (first, second) = (market_a(0), market_a(1));
    let slot = slot_key(first.mint);
    let live = World::graduated();
    s.code(&live, "relaunch while the last market operates", ix_reserve(&live, &second), &[], 1218, "the last market is neither resolved nor superseded");

    let mut resolved = live.clone();
    resolved.recommend(&first);
    let mut recommended_other = resolved.clone();
    resolved.resolve(&first);
    let expected = |w: &World| MintSlotV1 { funding_curve: second.curve().0, last_epoch: 1, instance_bump: market_key(second.mint, 1).1, ..w.slot(first.mint) };
    let mut world = resolved.clone();
    let (ix, bytes) = (ix_reserve(&world, &second), expected(&world).bytes());
    s.accepted(&mut world, "relaunch after resolution", "A resolved market frees the mint for the next epoch under the same release; the payer funds nothing", ix, &[])
        .wrote(&world, &[(slot, bytes, "slot")], &[]);

    for (name, epoch) in [("the same epoch", 0), ("a skipped epoch", 2), ("a distant epoch", 65_535)] {
        s.code(&resolved, &format!("relaunch with {name}"), ix_reserve(&resolved, &market_a(epoch)), &[], 1216, "the epoch is not lastEpoch + 1");
    }

    // The recommendation of the old market survives a succession.
    recommended_other.release();
    let mut world = recommended_other;
    let (ix, bytes) = (ix_reserve(&world, &second), expected(&world).bytes());
    s.accepted(&mut world, "succession after a new head", "A newer head frees the mint although the last market is not resolved; last market, its release, counter and recommendation stay", ix, &[])
        .wrote(&world, &[(slot, bytes, "slot")], &[])
        .check(world.slot(first.mint).recommended == first.record(), "the recommendation of the previous market stays");

    let mut pending = live.clone();
    pending.propose(&Bundle::r1());
    s.code(&pending, "relaunch while a release is only proposed", ix_reserve(&pending, &second), &[], 1218, "a pending release does not supersede the last market");

    let mut other = resolved.clone();
    other.reserve(&market_b(0));
    other.commit(&market_b(0));
    let copy = other.copy_of(first.record());
    for (name, account) in [("another mint's record", market_b(0).record()), ("the system program", SYSTEM), ("a copy of the record", copy), ("the absent next record", second.record())] {
        let mut inner = reserve_inner(&other, &second);
        inner.accounts[5].pubkey = account;
        s.code(&other, &format!("relaunch naming {name}"), as_curve(&second, inner), &[], 1270, "account 5 is not the last market record");
    }
    type Change = fn(&mut Account);
    let changes: [(&str, Change); 3] = [("owner", |a| a.owner = third_party()), ("magic", |a| a.data[7] ^= 1), ("size", |a| { a.data.push(0); a.lamports *= 2; })];
    for (field, change) in changes {
        let mut world = resolved.clone();
        world.patch(first.record(), change);
        s.code(&world, &format!("relaunch over a last record with a wrong {field}"), ix_reserve(&world, &second), &[], 1270, &format!("the {field} of the last market record is wrong"));
    }

    let mut world = resolved.clone();
    world.patch(slot, |a| put(&mut a.data, 10, &65_535u16.to_le_bytes()));
    for epoch in [0, 65_535] {
        s.code(&world, &format!("reserve epoch {epoch} after the last epoch"), ix_reserve(&world, &market_a(epoch)), &[], 1226, "the epoch cannot increase");
    }
    let mut world = resolved;
    world.patch(slot, |a| put(&mut a.data, 10, &65_534u16.to_le_bytes()));
    let ix = ix_reserve(&world, &market_a(65_535));
    s.accepted(&mut world, "reserve the last epoch", "Epoch 65,535 can be used once", ix, &[])
        .check(world.slot(first.mint).last_epoch == 65_535, "the slot holds epoch 65,535");
}

/// Every instruction that reads an existing slot, with a valid state, and the position of the slot
/// in the Register's account list.
fn slot_readers() -> Vec<(World, Instruction, Vec<Keypair>, usize)> {
    let op = operator().pubkey();
    let m = market_a(0);
    let reserved = World::reserved();
    let mut graduated = World::graduated();
    let bound = graduated.release_of(&m);
    graduated.expect_operating(&m, bound, 0);
    graduated.expect_resolved(&m, bound, 0);
    let mut resolved = graduated.clone();
    resolved.resolve(&m);
    vec![
        (resolved.clone(), ix_reserve(&resolved, &market_a(1)), vec![], 3),
        (reserved.clone(), ix_commit(&reserved, &m), vec![], 4),
        (graduated.clone(), ix_mark_resolved(&m, bound), vec![], 0),
        (graduated.clone(), ix_recommend(op, &m, bound), vec![operator()], 2),
        (graduated, ix_clear(op, m.mint), vec![operator()], 2),
    ]
}

fn slot_record_cases(s: &mut Suite) {
    let slot = slot_key(market_a(0).mint);
    for (world, ix, signers, position) in slot_readers() {
        let name = instruction_name(&ix);
        let signers: Vec<&Keypair> = signers.iter().collect();
        let with = |k: Address| {
            let mut ix = ix.clone();
            ix.accounts[position].pubkey = k;
            ix
        };
        s.accepted(&mut world.clone(), &format!("control with an existing slot: {name}"), "The state and the instruction of the following refusals are valid", ix.clone(), &signers);
        let mut copied = world.clone();
        let copy = copied.copy_of(slot);
        s.code(&copied, &format!("{name}: slot of another program"), with(copy), &signers, 1252, "a copy of the slot is not owned by the Register");
        s.code(&world, &format!("{name}: absent slot of another mint"), with(slot_key(named("mint C"))), &signers, 1252, "the slot does not exist and is not the one of the mint");
        let mut moved = world.clone();
        moved.register_account(copy, world.data(slot));
        s.code(&moved, &format!("{name}: slot at another address"), with(copy), &signers, 1252, "a Register account with the content of the slot is not at its canonical address");
        type Change = fn(&mut Account);
        let changes: [(&str, Change); 4] = [("size", |a| a.data.push(0)), ("magic", |a| a.data[7] ^= 1), ("bump", |a| a.data[8] ^= 1), ("mint", |a| a.data[16] ^= 1)];
        for (field, change) in changes {
            let mut world = world.clone();
            world.patch(slot, |a| { change(a); a.lamports *= 2; });
            s.code(&world, &format!("{name}: slot with a wrong {field}"), ix.clone(), &signers, 1252, &format!("the {field} of the slot is wrong"));
        }
    }
    // Two valid slots, the wrong one passed.
    let mut world = World::reserved();
    world.reserve(&market_b(0));
    let mut inner = commit_inner(&world, &market_a(0));
    inner.accounts[4].pubkey = slot_key(market_b(0).mint);
    s.code(&world, "commit with the slot of another mint", as_curve(&market_a(0), inner), &[], 1252, "a valid slot does not belong to the mint in the data");
}
