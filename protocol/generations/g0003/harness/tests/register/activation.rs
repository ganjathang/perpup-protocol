// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcodes 6 and 7, and the structure check of release records in every instruction that reads one.

fn activation_cases(s: &mut Suite) {
    s.group = "REG-NOTICE";
    let op = operator().pubkey();
    let mut base = World::with_notice_head();
    let head = base.config().head;
    let pending = base.propose(&Bundle::r1());
    let eligible = base.now().1 + NOTICE as i64;

    let mut world = base.clone();
    world.clock(BASE_SLOT + 50, eligible - 1);
    s.code(&world, "activate one second before the notice ends", ix_activate(op, pending), &[&operator()], 1257, "now < eligibleAt");
    world.clock(BASE_SLOT + 50, eligible);
    let mut activated = world.data(pending);
    activated[25] = 2;
    put(&mut activated, 536, &(BASE_SLOT + 50).to_le_bytes());
    let config = ConfigV1 { head: pending, head_version: 2, pending_release: ZERO, ..world.config() };
    let old = world.data(head);
    s.accepted(&mut world, "activate when the notice ends", "The release becomes the head with its sequence as head version; the former head keeps status 2", ix_activate(op, pending), &[&operator()])
        .wrote(&world, &[(config_key(), config.bytes(), "config"), (pending, activated, "release")], &[])
        .check(world.data(head) == old && old[25] == 2, "the former head is unchanged with status 2");
    s.code(&world, "activate a release twice", ix_activate(op, pending), &[&operator()], 1256, "no release is pending");
    s.code(&world, "cancel the head", ix_cancel_release(op, pending), &[&operator()], 1256, "an activated release is not pending");

    let mut cancelled = base.data(pending);
    cancelled[25] = 3;
    let mut world = base.clone();
    let config = ConfigV1 { pending_release: ZERO, ..base.config() };
    s.accepted(&mut world, "cancel a pending release", "Status 3 and a cleared proposal; head and next sequence stay", ix_cancel_release(op, pending), &[&operator()])
        .wrote(&world, &[(config_key(), config.bytes(), "config"), (pending, cancelled, "release")], &[]);
    s.code(&world, "activate a cancelled release", ix_activate(op, pending), &[&operator()], 1256, "a cancelled release is not pending");
    let next = world.propose(&Bundle::r1());
    s.code(&world, "activate a cancelled release while another is pending", ix_activate(op, pending), &[&operator()], 1256, "the key differs from pendingRelease");
    s.code(&world, "cancel a cancelled release while another is pending", ix_cancel_release(op, pending), &[&operator()], 1256, "the key differs from pendingRelease");
    s.accepted(&mut world, "cancel the newer release", "Only the pending release can be cancelled", ix_cancel_release(op, next), &[&operator()]);

    type Build = fn(Address, Address) -> Instruction;
    let operations: [(&str, Build); 2] = [("activate", ix_activate), ("cancel", ix_cancel_release)];
    for (name, ix) in operations {
        s.code(&base, &format!("{name} a release by another key"), ix(stranger().pubkey(), pending), &[&stranger()], 1201, "the signer is not the operator");
        let mut unsigned = ix(op, pending);
        unsigned.accounts[0].is_signer = false;
        s.refused(&base, &format!("{name} a release without a signature"), unsigned, &[], UNSIGNED, "the operator did not sign");
        for status in [2, 3] {
            let mut world = base.clone();
            world.clock(BASE_SLOT + 50, eligible);
            world.patch(pending, |a| a.data[25] = status);
            s.code(&world, &format!("{name} the pending release with status {status}"), ix(op, pending), &[&operator()], 1256, "the key is the pending one, the status is not 1");
        }
    }
    let mut world = base.clone();
    world.clock(BASE_SLOT + 50, eligible);
    world.patch(config_key(), |a| put(&mut a.data, 88, named("another head").as_ref()));
    s.code(&world, "activate over another head", ix_activate(op, pending), &[&operator()], 1203, "the predecessor is no longer the head");

    let mut world = World::initialized(0);
    let bundle = Bundle::r1();
    world.expect_release(&bundle, 0);
    let first = release_key(1);
    let ixs = [ix_propose(&world, &bundle), ix_activate(op, first)];
    s.case(&mut world, "propose and activate in one transaction", "With zero notice the first proposal and its activation fit one transaction", &ixs, &[&operator()], Expect::Ok, "")
        .check(world.config().head == first && world.config().head_version == 1, "release 1 is the head");

    release_structure_cases(s);
}

/// Every instruction that reads an existing release record, with a valid state, and the position of
/// the record in the account list.
fn release_readers() -> Vec<(World, Instruction, Vec<Keypair>, usize)> {
    let op = operator().pubkey();
    let next = wallet("next operator");
    let mut pending = World::initialized(0);
    let release = pending.propose(&Bundle::r1());
    let mut accepting = pending.clone();
    accepting.must(ix_propose_operator(op, next.pubkey(), BASE_TIME + 100), &[&operator()]);
    let reserved = World::reserved();
    let mut graduated = World::graduated();
    let market = market_a(0);
    let bound = graduated.release_of(&market);
    graduated.expect_resolved(&market, bound, 0);
    graduated.expect_operating(&market, bound, 0);
    vec![
        (pending.clone(), ix_activate(op, release), vec![operator()], 2),
        (pending, ix_cancel_release(op, release), vec![operator()], 2),
        (accepting, ix_accept_operator(next.pubkey(), release), vec![next], 2),
        (reserved.clone(), ix_commit(&reserved, &market), vec![], 3),
        (graduated.clone(), ix_mark_resolved(&market, bound), vec![], 3),
        (graduated, ix_recommend(op, &market, bound), vec![operator()], 5),
    ]
}

fn release_structure_cases(s: &mut Suite) {
    s.group = "REG-RELEASE";
    for (world, ix, signers, position) in release_readers() {
        let name = instruction_name(&ix);
        let signers: Vec<&Keypair> = signers.iter().collect();
        let record = ix.accounts[position].pubkey;
        let with = |k: Address| {
            let mut ix = ix.clone();
            ix.accounts[position].pubkey = k;
            ix
        };
        s.accepted(&mut world.clone(), &format!("control with a release record: {name}"), "The state and the instruction of the following refusals are valid", ix.clone(), &signers);
        let mut copied = world.clone();
        let copy = copied.copy_of(record);
        s.code(&copied, &format!("{name}: release of another program"), with(copy), &signers, 1276, "a copy of the record is not owned by the Register");
        s.code(&world, &format!("{name}: no release"), with(named("nothing here")), &signers, 1276, "the account does not exist");
        let mut moved = world.clone();
        moved.register_account(copy, world.data(record));
        s.code(&moved, &format!("{name}: release at another address"), with(copy), &signers, 1276, "a Register account with the content of the record is not at the address of its sequence");
        type Change = fn(&mut Account);
        let changes: [(&str, Change); 4] = [("size", |a| a.data.push(0)), ("magic", |a| a.data[7] ^= 1), ("sequence", |a| a.data[15] ^= 1), ("bump", |a| a.data[24] ^= 1)];
        for (field, change) in changes {
            let mut world = world.clone();
            world.patch(record, |a| { change(a); a.lamports *= 2; });
            s.code(&world, &format!("{name}: release with a wrong {field}"), ix.clone(), &signers, 1276, &format!("the {field} of the record is wrong"));
        }
    }
}

impl World {
    /// Release 1 is the head of a platform with notice.
    fn with_notice_head() -> Self {
        let mut world = Self::initialized(NOTICE);
        let first = world.propose(&Bundle::r1());
        world.clock(BASE_SLOT + 1, BASE_TIME + NOTICE as i64);
        world.activate(first);
        world
    }
}
