// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcodes 0 to 4 and the config check of every instruction that reads the config.

fn governance_cases(s: &mut Suite) {
    s.group = "REG-PARAMS";
    initialize_cases(s);
    set_params_cases(s);
    config_cases(s);
    s.group = "REG-OPERATOR";
    operator_proposal_cases(s);
    operator_acceptance_cases(s);
    derived_operator_cases(s);
}

fn initialize_cases(s: &mut Suite) {
    let base = World::programs();
    let op = operator().pubkey();
    let fund = base.rent(256);
    let init = |target, fee, notice| ix_initialize(op, target, fee, notice, fund);

    let mut world = base.clone();
    let expected = ConfigV1 {
        bump: pda(register(), &[b"rcfg"]).1, operator: op, proposal: None, head: ZERO, head_version: 0, next_sequence: 1, pending_release: ZERO,
        params_version: 1, curve_target: TARGET, curve_fee_bps: FEE_BPS, notice: NOTICE,
    };
    s.accepted(&mut world, "initialize", "The bootstrap key creates the config with the operator and the three settings; every other field starts as specified",
        init(TARGET, FEE_BPS, NOTICE), &[&bootstrap()])
        .wrote(&world, &[(config_key(), expected.bytes(), "config")], &[bootstrap().pubkey()]);
    s.code(&world, "initialize twice", init(TARGET, FEE_BPS, NOTICE), &[&bootstrap()], 1233, "the config exists");

    for (name, target, fee, notice) in [("lowest", 1_000_000, 80, 0), ("highest", 1_000_000_000_000, 110, 2_592_000)] {
        let mut world = base.clone();
        s.accepted(&mut world, &format!("initialize with the {name} settings"), "The bounds of target, fee and notice are inclusive", init(target, fee, notice), &[&bootstrap()])
            .check({ let c = world.config(); (c.curve_target, c.curve_fee_bps, c.notice) == (target, fee, notice) }, "the config holds the three settings");
    }
    for (name, target, fee, notice, code, why) in [
        ("target below the minimum", 999_999, FEE_BPS, NOTICE, 1264, "the target is below 1,000,000"),
        ("target above the maximum", 1_000_000_000_001, FEE_BPS, NOTICE, 1264, "the target is above 1,000,000,000,000"),
        ("fee below the minimum", TARGET, 79, NOTICE, 1223, "the fee is below 80"),
        ("fee above the maximum", TARGET, 111, NOTICE, 1223, "the fee is above 110"),
        ("notice above the maximum", TARGET, FEE_BPS, 2_592_001, 1263, "the notice is above 2,592,000 seconds"),
    ] {
        s.code(&base, &format!("initialize: {name}"), init(target, fee, notice), &[&bootstrap()], code, why);
    }
    let mut ix = init(TARGET, FEE_BPS, NOTICE);
    ix.accounts[0] = ws(stranger().pubkey());
    s.code(&base, "initialize by another key", ix, &[&stranger()], 1232, "the signer is not the bootstrap key");
    let mut ix = init(TARGET, FEE_BPS, NOTICE);
    ix.accounts[0].is_signer = false;
    s.refused(&base, "initialize without the bootstrap signature", ix, &[], UNSIGNED, "the bootstrap key did not sign");
    s.code(&base, "initialize with a zero operator", ix_initialize(ZERO, TARGET, FEE_BPS, NOTICE, fund), &[&bootstrap()], 1251, "the operator key is zero");
    let mut ix = init(TARGET, FEE_BPS, NOTICE);
    ix.accounts[1] = w(release_key(1));
    s.code(&base, "initialize at another address", ix, &[&bootstrap()], 1202, "account 1 is not the canonical config address");
    let mut ix = init(TARGET, FEE_BPS, NOTICE);
    ix.accounts[2] = r(TOKEN);
    s.code(&base, "initialize with a wrong system program", ix, &[&bootstrap()], 1200, "account 2 is not the system program");
}

fn set_params_cases(s: &mut Suite) {
    let base = World::initialized(NOTICE);
    let op = operator().pubkey();
    let mut world = base.clone();
    let expected = ConfigV1 { params_version: 2, curve_target: 1_000_000_000_000, curve_fee_bps: 80, ..base.config() };
    s.accepted(&mut world, "set params", "The operator changes target and fee, and the parameter version increases by one", ix_set_params(op, 1, 1_000_000_000_000, 80), &[&operator()])
        .wrote(&world, &[(config_key(), expected.bytes(), "config")], &[]);
    s.code(&world, "set params with a stale version", ix_set_params(op, 1, TARGET, FEE_BPS), &[&operator()], 1227, "the expected version is the previous one");
    s.code(&base, "set params with a future version", ix_set_params(op, 2, TARGET, FEE_BPS), &[&operator()], 1227, "the expected version was not reached yet");
    s.code(&base, "set params by another key", ix_set_params(stranger().pubkey(), 1, TARGET, FEE_BPS), &[&stranger()], 1201, "the signer is not the operator");
    let mut ix = ix_set_params(op, 1, TARGET, FEE_BPS);
    ix.accounts[0].is_signer = false;
    s.refused(&base, "set params without the operator signature", ix, &[], UNSIGNED, "the operator did not sign");
    for (name, target, fee) in [("lowest target", 1_000_000, FEE_BPS), ("highest target", 1_000_000_000_000, FEE_BPS), ("lowest fee", TARGET, 80), ("highest fee", TARGET, 110)] {
        let mut world = base.clone();
        let expected = ConfigV1 { params_version: 2, curve_target: target, curve_fee_bps: fee, ..base.config() };
        s.accepted(&mut world, &format!("set params: {name}"), "The bounds of both settings are inclusive", ix_set_params(op, 1, target, fee), &[&operator()])
            .wrote(&world, &[(config_key(), expected.bytes(), "config")], &[]);
    }
    for (name, target, fee, code) in [("target below the minimum", 999_999, FEE_BPS, 1264), ("target above the maximum", 1_000_000_000_001, FEE_BPS, 1264),
                                      ("fee below the minimum", TARGET, 79, 1223), ("fee above the maximum", TARGET, 111, 1223)] {
        s.code(&base, &format!("set params: {name}"), ix_set_params(op, 1, target, fee), &[&operator()], code, name);
    }
    let mut world = base.clone();
    world.patch(config_key(), |a| put(&mut a.data, 168, &u64::MAX.to_le_bytes()));
    s.code(&world, "set params at the last version", ix_set_params(op, u64::MAX, TARGET, FEE_BPS), &[&operator()], 1274, "the parameter version cannot increase");
}

/// Every instruction except `Initialize` that reads the config, with a state in which it succeeds,
/// and the position of the config in the Register's own account list.
fn config_readers() -> Vec<(World, Instruction, Vec<Keypair>, usize)> {
    let op = operator().pubkey();
    let next = wallet("next operator");
    let ready = World::initialized(0);
    let mut proposed_operator = ready.clone();
    proposed_operator.must(ix_propose_operator(op, next.pubkey(), BASE_TIME + 100), &[&operator()]);
    let mut proposal = ready.clone();
    proposal.expect_release(&Bundle::r1(), 0);
    let mut pending = ready.clone();
    let release = pending.propose(&Bundle::r1());
    let head = World::with_head();
    let reserved = World::reserved();
    let mut graduated = World::graduated();
    let market = market_a(0);
    let bound = graduated.release_of(&market);
    graduated.expect_operating(&market, bound, 0);
    vec![
        (ready.clone(), ix_set_params(op, 1, TARGET, FEE_BPS), vec![operator()], 1),
        (ready.clone(), ix_propose_operator(op, next.pubkey(), BASE_TIME + 100), vec![operator()], 1),
        (proposed_operator, ix_accept_operator(next.pubkey(), SYSTEM), vec![next], 1),
        (ready, ix_cancel_operator(op), vec![operator()], 1),
        (proposal.clone(), ix_propose(&proposal, &Bundle::r1()), vec![operator()], 2),
        (pending.clone(), ix_activate(op, release), vec![operator()], 1),
        (pending, ix_cancel_release(op, release), vec![operator()], 1),
        (head.clone(), ix_reserve(&head, &market), vec![], 2),
        (reserved.clone(), ix_commit(&reserved, &market), vec![], 2),
        (graduated.clone(), ix_recommend(op, &market, bound), vec![operator()], 1),
        (graduated, ix_clear(op, market.mint), vec![operator()], 1),
    ]
}

fn config_cases(s: &mut Suite) {
    for (world, ix, signers, position) in config_readers() {
        let name = instruction_name(&ix);
        let signers: Vec<&Keypair> = signers.iter().collect();
        let mut control = world.clone();
        s.accepted(&mut control, &format!("control: {name}"), "The state and the instruction of the following refusals are valid", ix.clone(), &signers);

        let mut copied = world.clone();
        let copy = copied.copy_of(config_key());
        let mut wrong = ix.clone();
        wrong.accounts[position].pubkey = copy;
        s.code(&copied, &format!("{name}: config of another program"), wrong, &signers, 1202, "a copy of the config is not owned by the Register");
        let mut release = ix.clone();
        release.accounts[position].pubkey = release_key(9);
        s.code(&world, &format!("{name}: no config"), release, &signers, 1202, "account does not exist");

        let mut moved = world.clone();
        moved.register_account(copy, world.data(config_key()));
        let mut wrong = ix.clone();
        wrong.accounts[position].pubkey = copy;
        s.code(&moved, &format!("{name}: config at another address"), wrong, &signers, 1202, "a Register account with the content of the config is not at the canonical address");
        type Change = fn(&mut Account);
        let changes: [(&str, Change); 3] = [("size", |a| a.data.push(0)), ("magic", |a| a.data[7] ^= 1), ("bump", |a| a.data[8] ^= 1)];
        for (field, change) in changes {
            let mut world = world.clone();
            world.patch(config_key(), |a| { change(a); a.lamports *= 2; });
            s.code(&world, &format!("{name}: config with a wrong {field}"), ix.clone(), &signers, 1202, &format!("the {field} of the config is wrong"));
        }
    }
}

fn operator_proposal_cases(s: &mut Suite) {
    let base = World::initialized(NOTICE);
    let (op, next) = (operator().pubkey(), wallet("next operator").pubkey());
    let mut world = base.clone();
    let expected = ConfigV1 { proposal: Some((next, BASE_TIME + WEEK)), ..base.config() };
    s.accepted(&mut world, "propose operator with the longest expiry", "The proposal is stored; the operator stays", ix_propose_operator(op, next, BASE_TIME + WEEK), &[&operator()])
        .wrote(&world, &[(config_key(), expected.bytes(), "config")], &[]);
    let expected = ConfigV1 { proposal: Some((stranger().pubkey(), BASE_TIME + 1)), ..base.config() };
    s.accepted(&mut world, "propose operator again with the shortest expiry", "A new proposal replaces the earlier one completely", ix_propose_operator(op, stranger().pubkey(), BASE_TIME + 1), &[&operator()])
        .wrote(&world, &[(config_key(), expected.bytes(), "config")], &[]);
    s.accepted(&mut world, "cancel operator proposal", "Flag, key and expiry of the proposal are cleared", ix_cancel_operator(op), &[&operator()])
        .wrote(&world, &[(config_key(), base.config().bytes(), "config")], &[]);
    s.accepted(&mut world, "cancel operator proposal when there is none", "Cancelling succeeds without a proposal and changes nothing", ix_cancel_operator(op), &[&operator()])
        .wrote(&world, &[(config_key(), base.config().bytes(), "config")], &[]);

    s.code(&base, "propose operator by another key", ix_propose_operator(stranger().pubkey(), next, BASE_TIME + 1), &[&stranger()], 1201, "the signer is not the operator");
    s.code(&base, "cancel operator proposal by another key", ix_cancel_operator(stranger().pubkey()), &[&stranger()], 1201, "the signer is not the operator");
    s.code(&base, "propose a zero operator", ix_propose_operator(op, ZERO, BASE_TIME + 1), &[&operator()], 1251, "the proposed key is zero");
    s.code(&base, "propose the current operator", ix_propose_operator(op, op, BASE_TIME + 1), &[&operator()], 1268, "the proposed key is the current operator");
    for (name, expiry) in [("at the current time", BASE_TIME), ("one second too late", BASE_TIME + WEEK + 1), ("before 1970", -1), ("at the end of time", i64::MAX)] {
        s.code(&base, &format!("propose operator with an expiry {name}"), ix_propose_operator(op, next, expiry), &[&operator()], 1265, "the expiry is outside now < expiry <= now + 604,800");
    }
    let mut world = base.clone();
    world.clock(BASE_SLOT + 1, i64::MAX - WEEK + 1);
    s.code(&world, "propose operator when the expiry bound overflows", ix_propose_operator(op, next, i64::MAX), &[&operator()], 1275, "now + 604,800 does not fit i64");
    world.clock(BASE_SLOT + 1, i64::MAX - WEEK);
    s.accepted(&mut world, "propose operator at the last time without overflow", "The bound now + 604,800 may equal the largest i64", ix_propose_operator(op, next, i64::MAX), &[&operator()]);
}

fn operator_acceptance_cases(s: &mut Suite) {
    let next = wallet("next operator");
    let expiry = BASE_TIME + 100;
    let mut base = World::initialized(NOTICE);
    s.code(&base, "accept operator without a proposal", ix_accept_operator(next.pubkey(), SYSTEM), &[&next], 1254, "no proposal is pending");
    base.must(ix_propose_operator(operator().pubkey(), next.pubkey(), expiry), &[&operator()]);

    let mut world = base.clone();
    world.clock(BASE_SLOT + 1, expiry - 1);
    let expected = ConfigV1 { operator: next.pubkey(), proposal: None, ..base.config() };
    s.accepted(&mut world, "accept operator one second before the expiry", "The proposed key becomes operator, the proposal is cleared and the head is unchanged", ix_accept_operator(next.pubkey(), SYSTEM), &[&next])
        .wrote(&world, &[(config_key(), expected.bytes(), "config")], &[]);
    s.code(&world, "previous operator after the replacement", ix_set_params(operator().pubkey(), 1, TARGET, FEE_BPS), &[&operator()], 1201, "the former operator has no rights left");
    s.accepted(&mut world, "new operator after the replacement", "The accepted key has the operator's rights", ix_set_params(next.pubkey(), 1, TARGET, FEE_BPS), &[&next]);
    let mut world = base.clone();
    world.clock(BASE_SLOT + 1, expiry);
    s.code(&world, "accept operator at the expiry", ix_accept_operator(next.pubkey(), SYSTEM), &[&next], 1254, "now < expiry no longer holds");
    s.code(&base, "accept operator by another key", ix_accept_operator(stranger().pubkey(), SYSTEM), &[&stranger()], 1255, "the signer is not the proposed operator");
    let mut ix = ix_accept_operator(next.pubkey(), SYSTEM);
    ix.accounts[0].is_signer = false;
    s.refused(&base, "accept operator without a signature", ix, &[], UNSIGNED, "the proposed operator did not sign");

    // With a release proposal pending; the head is release 1.
    let mut world = World::with_head();
    let head = world.config().head;
    let pending = world.propose(&Bundle::r1());
    world.must(ix_propose_operator(operator().pubkey(), next.pubkey(), expiry), &[&operator()]);
    s.code(&world, "accept operator without naming the pending release", ix_accept_operator(next.pubkey(), SYSTEM), &[&next], 1276, "the system program stands where the pending release belongs");
    s.code(&world, "accept operator with another release", ix_accept_operator(next.pubkey(), head), &[&next], 1256, "the release is valid but is not the pending one");
    let mut wrong = world.clone();
    wrong.patch(pending, |a| a.data[25] = 2);
    s.code(&wrong, "accept operator with a pending release of another status", ix_accept_operator(next.pubkey(), pending), &[&next], 1256, "the status of the pending release is not 1");
    let mut cancelled = world.data(pending);
    cancelled[25] = 3;
    let expected = ConfigV1 { operator: next.pubkey(), proposal: None, pending_release: ZERO, ..world.config() };
    s.accepted(&mut world, "accept operator with a pending release", "Acceptance cancels the pending release; head, head version and next sequence are unchanged", ix_accept_operator(next.pubkey(), pending), &[&next])
        .wrote(&world, &[(config_key(), expected.bytes(), "config"), (pending, cancelled, "release")], &[]);
    let mut world = World::with_head();
    world.must(ix_propose_operator(operator().pubkey(), next.pubkey(), expiry), &[&operator()]);
    s.code(&world, "accept operator with a release while none is pending", ix_accept_operator(next.pubkey(), head), &[&next], 1256, "without a pending release account 2 must be the system program");
}

/// The operator is a program-derived address that signs through a call (section 14.1).
fn derived_operator_cases(s: &mut Suite) {
    let (derived, _) = derived_operator();
    let mut world = World::initialized(0);
    world.must(ix_propose_operator(operator().pubkey(), derived, BASE_TIME + 100), &[&operator()]);
    s.accepted(&mut world, "derived operator accepts", "A program-derived address accepts the role through a call", as_derived_operator(ix_accept_operator(derived, SYSTEM)), &[])
        .check(world.config().operator == derived, "the derived address is the operator");
    s.accepted(&mut world, "derived operator sets params", "A derived operator changes settings through a call", as_derived_operator(ix_set_params(derived, 1, TARGET, FEE_BPS)), &[]);
    let bundle = Bundle::r1();
    world.expect_release(&bundle, 0);
    let mut ix = ix_propose(&world, &bundle);
    ix.accounts[0] = rs(derived);
    let release = release_key(1);
    let expected = world.expected_release(&bundle);
    s.accepted(&mut world, "derived operator proposes a release", "A derived operator proposes a release through a call while another account pays", as_derived_operator(ix), &[])
        .check(world.data(release) == expected.bytes(), "the release is byte for byte as specified");
    s.accepted(&mut world, "derived operator activates the release", "A derived operator activates a release through a call", as_derived_operator(ix_activate(derived, release)), &[])
        .check(world.config().head == release, "the release is the head");
    s.accepted(&mut world, "derived operator proposes a successor", "A derived operator hands the role on through a call", as_derived_operator(ix_propose_operator(derived, operator().pubkey(), BASE_TIME + 100)), &[]);
    s.accepted(&mut world, "derived operator cancels the proposal", "A derived operator cancels a proposal through a call", as_derived_operator(ix_cancel_operator(derived)), &[])
        .check(world.config().proposal.is_none(), "no proposal is left");
}
