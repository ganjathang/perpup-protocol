// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode 9, section 6.

fn graduation_cases(s: &mut Suite) {
    s.group = "REG-INSTANCE";
    let base = World::reserved();
    let m = market_a(0);
    let slot = slot_key(m.mint);
    let after = |w: &World, m: &Market| MintSlotV1 {
        funding_curve: ZERO, last_instance: m.record(), last_release_seq: w.config().head_version, committed: w.slot(m.mint).committed + 1, ..w.slot(m.mint)
    };

    let mut world = base.clone();
    world.clock(BASE_SLOT + 9, BASE_TIME + 90);
    let (ix, record, freed) = (ix_commit(&world, &m), world.expected_market(&m), after(&world, &m));
    s.accepted(&mut world, "commit a graduation", "The market record holds every key and the unit from the data, and the reservation is consumed", ix, &[])
        .wrote(&world, &[(m.record(), record.bytes(), "market record"), (slot, freed.bytes(), "slot")], &[keeper().pubkey()])
        .check(world.lamports(m.record()) == world.rent(320), "the record holds exactly the funding");
    s.code(&world, "commit a graduation twice", ix_commit(&world, &m), &[], 1219, "the reservation was consumed");

    curve_signer_cases(s, "commit", &base, ix_commit, commit_inner);
    let mut none = World::initialized(0);
    none.propose(&Bundle::r1());
    let mut inner = commit_inner(&none, &m);
    inner.accounts[3].pubkey = release_key(1);
    s.code(&none, "commit before the first activation", as_curve(&m, inner), &[], 1202, "no head exists");

    s.code(&base, "commit by a curve of another epoch", ix_commit(&base, &market_a(1)), &[], 1219, "the slot names the curve of epoch 0");
    let mut world = base.clone();
    world.patch(slot, |a| a.data[10] = 1);
    s.code(&world, "commit with another reserved epoch", ix_commit(&world, &m), &[], 1271, "the slot names this curve but another epoch");

    let edit = |world: &World, change: &dyn Fn(&mut Instruction)| {
        let mut inner = commit_inner(world, &m);
        change(&mut inner);
        as_curve(&m, inner)
    };
    s.code(&base, "commit with a wrong system program", edit(&base, &|ix| ix.accounts[6].pubkey = TOKEN), &[], 1200, "account 6 is not the system program");
    for version in [0u64, 2, u64::MAX] {
        s.code(&base, &format!("commit for version {version}"), edit(&base, &|ix| put(&mut ix.data, 36, &version.to_le_bytes())), &[], 1220, "the supplied version is not the release's sequence");
    }

    notice_cases(s);
    rollback_cases(s);
    s.group = "REG-INSTANCE";
    let mut world = base.clone();
    let pending = world.propose(&Bundle::r1());
    s.code(&world, "commit to a pending release", edit(&world, &|ix| ix.accounts[3].pubkey = pending), &[], 1220, "the release was proposed but never activated");
    let (earlier, mut record) = (ix_commit(&world, &m), world.expected_market(&m));
    world.activate(pending);
    s.code(&world, "commit to a former head with the head's version", edit(&world, &|ix| ix.accounts[3].pubkey = release_key(1)), &[], 1220, "the supplied version is not the release's sequence");
    let mut other = world.clone();
    let ix = ix_commit(&other, &m);
    s.accepted(&mut other, "commit to the head", "The curve signs for the release it is bound to; here that is release 2", ix, &[])
        .check(key_at(&other.data(m.record()), 48) == pending, "the record names release 2");
    record.committed_slot = world.now().0;
    s.accepted(&mut world, "commit to a former head", "An activated release stays a valid destination after a newer activation", earlier, &[])
        .check(world.data(m.record()) == record.bytes() && record.release == release_key(1) && world.slot(m.mint).last_release_seq == 1, "record and slot name release 1");

    for status in [1, 3] {
        let mut world = base.clone();
        world.patch(release_key(1), |a| a.data[25] = status);
        s.code(&world, &format!("commit to a release with status {status}"), ix_commit(&world, &m), &[], 1220, "the release's status is not 2");
    }

    s.code(&base, "commit to the record of another epoch", edit(&base, &|ix| ix.accounts[5].pubkey = market_key(m.mint, 1).0), &[], 1221, "the record is not at the reserved address");
    let mut world = base.clone();
    world.patch(slot, |a| a.data[9] ^= 1);
    s.code(&world, "commit with another reserved bump", ix_commit(&world, &m), &[], 1221, "the address does not follow from the reserved bump");
    let mut world = base.clone();
    // Not zeroed: only the Register can create this address, so the state must count as constructed.
    world.register_account(m.record(), vec![1; 320]);
    s.code(&world, "commit over an existing record", ix_commit(&world, &m), &[], 1222, "the market record exists");
    let mut world = base.clone();
    world.patch(slot, |a| put(&mut a.data, 12, &u32::MAX.to_le_bytes()));
    s.code(&world, "commit with a full counter", ix_commit(&world, &m), &[], 1250, "the number of markets cannot increase");
    world.patch(slot, |a| put(&mut a.data, 12, &(u32::MAX - 1).to_le_bytes()));
    let ix = ix_commit(&world, &m);
    s.accepted(&mut world, "commit the last countable market", "The counter may reach its largest value", ix, &[])
        .check(world.slot(m.mint).committed == u32::MAX, "the counter holds the largest u32");

    // A second market: the first record never changes.
    let mut world = World::graduated();
    world.resolve(&m);
    let first = world.data(m.record());
    let second = market_a(1);
    world.reserve(&second);
    let (ix, record, freed) = (ix_commit(&world, &second), world.expected_market(&second), after(&world, &second));
    s.accepted(&mut world, "commit the relaunched market", "Each graduation creates its own record; the record of the first market is unchanged", ix, &[])
        .wrote(&world, &[(second.record(), record.bytes(), "market record"), (slot, freed.bytes(), "slot")], &[keeper().pubkey()])
        .check(world.data(m.record()) == first, "the first record is unchanged")
        .check(world.slot(m.mint).committed == 2, "two markets are counted");
}

/// A graduation while a release waits out a positive notice, up to the second of its activation.
fn notice_cases(s: &mut Suite) {
    let m = market_a(0);
    let mut base = World::with_notice_head();
    base.reserve(&m);
    let pending = base.propose(&Bundle::successor());
    let eligible = base.now().1 + NOTICE as i64;
    for (name, time) in [("at the start of a notice", base.now().1), ("one second before a notice ends", eligible - 1), ("when a notice ends, before the activation", eligible)] {
        let mut world = base.clone();
        world.clock(BASE_SLOT + 50, time);
        let (ix, record) = (ix_commit(&world, &m), world.expected_market(&m));
        s.accepted(&mut world, &format!("commit {name}"), "A pending release changes nothing for a graduation", ix, &[])
            .check(world.data(m.record()) == record.bytes() && record.release == release_key(1), "the record names release 1");
    }
    let (activate, before) = (ix_activate(operator().pubkey(), pending), ix_commit(&base, &m));
    let mut early = base.clone();
    early.clock(BASE_SLOT + 50, eligible - 1);
    s.case(&mut early, "activate one second early, then commit", "A failed activation leaves no graduation behind", &[activate.clone(), before.clone()], &[&operator()],
        Expect::Code("Register", 1257), "now < eligibleAt");
    base.clock(BASE_SLOT + 50, eligible);
    let mut after = base.clone();
    after.activate(pending);
    let after = ix_commit(&after, &m);
    let mut world = base.clone();
    s.case(&mut world, "activate and commit in one transaction", "A release is a valid destination from its activation on, within the same second", &[activate.clone(), after], &[&operator()], Expect::Ok, "")
        .check(key_at(&world.data(m.record()), 48) == pending, "the record names release 2");
    let mut world = base.clone();
    s.case(&mut world, "commit and activate in one transaction", "A graduation before the activation keeps the former head", &[before.clone(), activate.clone()], &[&operator()], Expect::Ok, "")
        .check(key_at(&world.data(m.record()), 48) == release_key(1) && world.config().head == pending, "the record names release 1 and release 2 is the head");
    s.case(&mut base, "activate, then commit to the former head", "An activation one instruction earlier does not stop a graduation into the bound release", &[activate, before], &[&operator()], Expect::Ok, "")
        .check(key_at(&base.data(m.record()), 48) == release_key(1) && base.config().head == pending, "the record names release 1 and release 2 is the head");
}

/// A refused instruction after a successful one in the same transaction leaves nothing behind.
fn rollback_cases(s: &mut Suite) {
    s.group = "REG-ROLLBACK";
    let op = operator().pubkey();
    let init = ix_initialize(op, TARGET, FEE_BPS, NOTICE, World::programs().rent(256));
    let mut world = World::programs();
    s.case(&mut world, "initialize, then initialize again", "The config of the first instruction is taken back", &[init.clone(), init], &[&bootstrap()], code(1233), "the first instruction created the config")
        .check(world.data(config_key()).is_empty(), "no config exists");
    let mut world = World::initialized(NOTICE);
    let params = ix_set_params(op, 1, 2_000_000, 80);
    s.case(&mut world, "set params, then set them with the same version", "The settings of the first instruction are taken back", &[params.clone(), params], &[&operator()], code(1227), "the first instruction raised the version")
        .check(world.config().params_version == 1, "the version is still 1");
    let mut world = ready_to_propose();
    let ixs = [ix_propose(&world, &Bundle::r1()), ix_activate(op, release_key(1))];
    s.case(&mut world, "propose, then activate before the notice ends", "The release record and its funding are taken back", &ixs, &[&operator()], code(1257), "the notice has just begun")
        .check(world.data(release_key(1)).is_empty() && world.config().next_sequence == 1, "no release exists and sequence 1 is unused");
    let mut world = World::with_head();
    let m = market_a(0);
    let mut reserved = world.clone();
    reserved.reserve(&m);
    let mut stale = commit_inner(&reserved, &m);
    put(&mut stale.data, 36, &2u64.to_le_bytes());
    let ixs = [ix_reserve(&world, &m), as_curve(&m, stale)];
    s.case(&mut world, "reserve, then commit for another version", "The slot and its funding are taken back", &ixs, &[], code(1220), "the supplied version is not the release's sequence")
        .check(world.data(slot_key(m.mint)).is_empty() && world.data(m.record()).is_empty(), "neither a slot nor a record exists");
    let mut world = two_markets();
    let resolve = ix_mark_resolved(&m, release_key(1));
    s.case(&mut world, "mark resolved, then recommend", "The resolution is taken back", &[resolve, ix_recommend(op, &m, release_key(1))], &[&operator()], code(1253), "the first instruction resolved the market")
        .check(world.data(m.record())[9] == 0, "the market is not resolved");
}
