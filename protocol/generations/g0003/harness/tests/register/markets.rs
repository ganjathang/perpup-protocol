// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcodes 10 to 12, section 6.2.

fn market_cases(s: &mut Suite) {
    s.group = "REG-RESOLVE";
    resolution_cases(s);
    s.group = "REG-RECOMMEND";
    recommendation_cases(s);
}

/// Mint A with an operating market; mint B with an operating market of the same release. The test
/// Verifier accepts both assertions for mint A.
fn two_markets() -> World {
    let mut world = World::graduated();
    let (a, b) = (market_a(0), market_b(0));
    world.reserve(&b);
    world.commit(&b);
    let release = world.release_of(&a);
    world.expect_resolved(&a, release, 0);
    world.expect_operating(&a, release, 0);
    world
}

/// The refusals that both instructions share: market record, release and Verifier.
/// `at` holds the positions of record, verifier and release.
fn market_binding_cases(s: &mut Suite, name: &str, base: &World, ix: &Instruction, signers: &[&Keypair], at: [usize; 3]) {
    let [record_at, verifier_at, release_at] = at;
    let m = market_a(0);
    let with = |position: usize, k: Address| {
        let mut ix = ix.clone();
        ix.accounts[position].pubkey = k;
        ix
    };
    let mut copied = base.clone();
    let copy = copied.copy_of(m.record());
    s.code(&copied, &format!("{name}: record of another program"), with(record_at, copy), signers, 1260, "a copy of the record is not owned by the Register");
    s.code(base, &format!("{name}: record of another mint"), with(record_at, market_b(0).record()), signers, 1260, "the record belongs to another mint than the slot");
    s.code(base, &format!("{name}: no record"), with(record_at, market_a(1).record()), signers, 1260, "the record does not exist");
    type Change = fn(&mut Account);
    let changes: [(&str, Change); 2] = [("magic", |a| a.data[7] ^= 1), ("size", |a| { a.data.push(0); a.lamports *= 2; })];
    for (field, change) in changes {
        let mut world = base.clone();
        world.patch(m.record(), change);
        s.code(&world, &format!("{name}: record with a wrong {field}"), ix.clone(), signers, 1260, &format!("the {field} of the record is wrong"));
    }

    let mut newer = base.clone();
    let head = newer.release_of_bundle(&Bundle::successor());
    s.code(&newer, &format!("{name}: a release in place of the record"), with(record_at, head), signers, 1260, "the account is a Register account, but a release");
    s.code(&newer, &format!("{name}: the Verifier of the new head"), with(verifier_at, key(ids::SUCCESSOR_VERIFIER)), signers, 1247, "the market's release names another Verifier than the head");
    s.code(&newer, &format!("{name}: the new head instead of the market's release"), with(release_at, head), signers, 1247, "the release is valid with status 2 but the record names another");
    s.accepted(&mut newer, &format!("{name}: market of a former head"), "A market keeps its own release and Verifier after a succession", ix.clone(), signers);
    for status in [1, 3] {
        let mut world = base.clone();
        world.patch(release_key(1), |a| a.data[25] = status);
        s.code(&world, &format!("{name}: release with status {status}"), ix.clone(), signers, 1247, "the record names this release, whose status is not 2");
    }
    s.code(base, &format!("{name}: another verifier"), with(verifier_at, named("second verifier")), signers, 1247, "the program is not the Verifier of the market's release");
}

fn resolution_cases(s: &mut Suite) {
    let mut base = two_markets();
    let m = market_a(0);
    let slot = slot_key(m.mint);
    let release = base.release_of(&m);
    let ix = ix_mark_resolved(&m, release);
    base.clock(BASE_SLOT + 20, BASE_TIME + 200);
    let mut record = base.expected_market(&m);
    (record.committed_slot, record.resolved_slot) = (BASE_SLOT, Some(BASE_SLOT + 20));

    let mut world = base.clone();
    let before = world.slot(m.mint);
    s.accepted(&mut world, "mark a market resolved", "Anyone marks the market once the Verifier accepts; only the flag and the slot of the resolution change", ix.clone(), &[])
        .wrote(&world, &[(m.record(), record.bytes(), "market record"), (slot, before.bytes(), "slot")], &[]);
    s.code(&world, "mark a market resolved twice", ix.clone(), &[], 1261, "the market is resolved");
    let mut world = base.clone();
    world.recommend(&m);
    s.accepted(&mut world, "mark the recommended market resolved", "The recommendation of the resolved market is cleared", ix.clone(), &[])
        .wrote(&world, &[(m.record(), record.bytes(), "market record"), (slot, before.bytes(), "slot")], &[]);

    // An older market: the recommendation of the newer one stays.
    let mut world = base.clone();
    let second = market_a(1);
    world.release();
    world.reserve(&second);
    world.commit(&second);
    world.recommend(&second);
    let before = world.slot(m.mint);
    s.accepted(&mut world, "mark an older market resolved", "Any market of the mint can be marked; slot and recommendation of the newer market stay", ix.clone(), &[])
        .wrote(&world, &[(m.record(), record.bytes(), "market record"), (slot, before.bytes(), "slot")], &[])
        .check(before.recommended == second.record(), "the newer market is still recommended");

    for (name, position) in [("market", 4), ("pool", 5)] {
        let mut wrong = ix.clone();
        wrong.accounts[position].pubkey = if position == 4 { market_b(0).market } else { market_b(0).pool };
        s.code(&base, &format!("mark resolved: {name} of another market"), wrong, &[], 1272, &format!("the {name} is not the one of the record"));
    }
    market_binding_cases(s, "mark resolved", &base, &ix, &[], [1, 2, 3]);
    // The relaunch belongs to the successor, whose Verifier is another program.
    let mut world = base.clone();
    let head = world.release_of_bundle(&Bundle::successor());
    world.reserve(&second);
    world.commit(&second);
    world.expect_resolved(&second, head, 0);
    let mut resolve = ix_mark_resolved(&second, head);
    s.code(&world, "mark resolved: the Verifier of the former head", resolve.clone(), &[], 1247, "the market's release is the successor");
    resolve.accounts[2].pubkey = key(ids::SUCCESSOR_VERIFIER);
    s.accepted(&mut world, "mark resolved: market of a release with its own Verifier", "Each market is judged by the Verifier of its own release", resolve, &[]);
    let mut world = base;
    world.expect_resolved(&m, release, 1364);
    s.refused(&world, "mark resolved: refused by the Verifier", ix, &[], Expect::Code("Verifier", 1364), "the Verifier's error arrives unchanged");
}

fn recommendation_cases(s: &mut Suite) {
    let base = two_markets();
    let m = market_a(0);
    let slot = slot_key(m.mint);
    let op = operator().pubkey();
    let release = base.release_of(&m);
    let ix = ix_recommend(op, &m, release);
    let recommended = MintSlotV1 { recommended: m.record(), ..base.slot(m.mint) };

    let mut world = base.clone();
    s.accepted(&mut world, "recommend a market", "The slot names the record after the Verifier accepted the eight accounts in their order", ix.clone(), &[&operator()])
        .wrote(&world, &[(slot, recommended.bytes(), "slot")], &[]);
    s.accepted(&mut world, "recommend a market again", "A repeated recommendation changes nothing", ix.clone(), &[&operator()])
        .wrote(&world, &[(slot, recommended.bytes(), "slot")], &[]);
    s.accepted(&mut world, "clear a recommendation", "The operator clears the recommendation", ix_clear(op, m.mint), &[&operator()])
        .wrote(&world, &[(slot, base.slot(m.mint).bytes(), "slot")], &[]);
    s.accepted(&mut world, "clear when nothing is recommended", "Clearing succeeds without a recommendation", ix_clear(op, m.mint), &[&operator()])
        .wrote(&world, &[(slot, base.slot(m.mint).bytes(), "slot")], &[]);

    s.code(&base, "recommend by another key", ix_recommend(stranger().pubkey(), &m, release), &[&stranger()], 1201, "the signer is not the operator");
    s.code(&base, "clear by another key", ix_clear(stranger().pubkey(), m.mint), &[&stranger()], 1201, "the signer is not the operator");
    for (name, build) in [("recommend", ix.clone()), ("clear", ix_clear(op, m.mint))] {
        let mut unsigned = build;
        unsigned.accounts[0].is_signer = false;
        s.refused(&base, &format!("{name} without a signature"), unsigned, &[], UNSIGNED, "the operator did not sign");
    }
    let mut world = base.clone();
    world.resolve(&m);
    s.code(&world, "recommend a resolved market", ix.clone(), &[&operator()], 1253, "the market is resolved");

    let other = market_b(0);
    for (name, position, k) in [("market", 6, other.market), ("aux", 7, other.aux), ("evidence", 10, other.evidence), ("pool", 12, other.pool)] {
        let mut wrong = ix.clone();
        wrong.accounts[position].pubkey = k;
        s.code(&base, &format!("recommend: {name} of another market"), wrong, &[&operator()], 1272, &format!("the {name} is not the one of the record"));
    }
    for (name, position, k) in [("matcher context", 8, other.context), ("adapter state", 9, other.adapter), ("mint reference", 11, other.reference)] {
        let mut wrong = ix.clone();
        wrong.accounts[position].pubkey = k;
        s.refused(&base, &format!("recommend: {name} of another market"), wrong, &[&operator()], Expect::Code("Verifier", 1328), "the Register passes release-specific accounts on; the Verifier decides about them");
    }
    market_binding_cases(s, "recommend", &base, &ix, &[&operator()], [3, 4, 5]);
    let mut world = base;
    world.expect_operating(&m, release, 1343);
    s.refused(&world, "recommend: refused by the Verifier", ix, &[&operator()], Expect::Code("Verifier", 1343), "the Verifier's error arrives unchanged");
}
