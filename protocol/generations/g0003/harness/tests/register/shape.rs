// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode, data length, account count, aliases and writable privileges (sections 0 and 6).

/// Every instruction with a state in which it succeeds, in opcode order. The Register's own list of
/// ReserveCurve and CommitGraduation is sent through the proxy.
fn valid_instructions() -> Vec<(World, Instruction, Vec<Keypair>)> {
    let op = operator().pubkey();
    let programs = World::programs();
    let init = ix_initialize(op, TARGET, FEE_BPS, 0, programs.rent(256));
    let m = market_a(0);
    let graduated = two_markets();
    let release = graduated.release_of(&m);
    let mut all = vec![(programs, init, vec![bootstrap()])];
    all.extend(config_readers().into_iter().map(|(world, ix, signers, _)| (world, ix, signers)));
    // config_readers leaves out only Initialize and MarkResolved.
    all.insert(10, (graduated, ix_mark_resolved(&m, release), vec![]));
    for (op, (_, ix, _)) in all.iter().enumerate() {
        assert!(instruction_name(ix).ends_with(&format!("Register.{}", NAMES[op])), "opcode {op} is in place");
    }
    all
}

/// The Register's own instruction inside `ix`, changed and wrapped again if a proxy sends it.
fn edited(ix: &Instruction, change: impl FnOnce(&mut Vec<u8>, &mut Vec<AccountMeta>)) -> Instruction {
    let mut ix = ix.clone();
    if ix.program_id == register() {
        change(&mut ix.data, &mut ix.accounts);
        return ix;
    }
    let (target, mut inner) = (ix.accounts.pop().unwrap(), ix.data.split_off(39));
    change(&mut inner, &mut ix.accounts);
    ix.data.extend(inner);
    ix.accounts.push(target);
    ix
}
fn own_accounts(ix: &Instruction) -> usize { ix.accounts.len() - usize::from(ix.program_id != register()) }

/// Positions that section 0 allows to be equal.
fn permitted_alias(opcode: usize) -> Option<(usize, usize)> {
    match opcode { 5 => Some((0, 1)), 8 => Some((4, 5)), _ => None }
}
/// Positions that must be writable, from the account lists of section 6.
fn writable_positions(opcode: usize) -> &'static [usize] {
    match opcode {
        0 => &[0, 1], 1 | 2 | 4 => &[1], 3 => &[1], 5 => &[1, 2, 3], 6 | 7 => &[1, 2], 8 => &[1, 3], 9 => &[1, 4, 5], 10 => &[0, 1], 11 | 12 => &[2],
        _ => unreachable!(),
    }
}

fn shape_cases(s: &mut Suite) {
    s.group = "REG-OPCODES";
    let base = World::initialized(0);
    for (name, data) in [("opcode 13", vec![13]), ("opcode 255", vec![255; 40])] {
        let ix = register_ix(data, vec![rs(operator().pubkey()), w(config_key())]);
        s.refused(&base, &format!("unknown {name}"), ix, &[&operator()], Expect::Runtime(PROGRAM, "InvalidInstructionData"), "the opcode is unknown");
    }
    s.code(&base, "empty instruction data", register_ix(vec![], vec![rs(operator().pubkey()), w(config_key())]), &[&operator()], 1200, "there is no opcode");
    s.code(&base, "no accounts", register_ix(vec![4], vec![]), &[], 1200, "the account list is empty");

    for (opcode, (world, ix, signers)) in valid_instructions().into_iter().enumerate() {
        let signers: Vec<&Keypair> = signers.iter().collect();
        let name = NAMES[opcode];
        s.group = "REG-OPCODES";
        s.code(&world, &format!("{name}: one data byte more"), edited(&ix, |d, _| d.push(0)), &signers, 1200, "the data is one byte too long");
        if opcode == 0 || edited(&ix, |_, _| ()).data.len() > 1 && !matches!(opcode, 3 | 4 | 6 | 7 | 10 | 11 | 12) {
            s.code(&world, &format!("{name}: one data byte less"), edited(&ix, |d, _| { d.pop(); }), &signers, 1200, "the data is one byte too short");
        }
        s.code(&world, &format!("{name}: one account more"), edited(&ix, |_, a| a.push(r(named("one more account")))), &signers, 1200, "the list has one account too many");
        // Dropping the last account cannot drop a signer: signers stand first.
        s.code(&world, &format!("{name}: one account less"), edited(&ix, |_, a| { a.pop(); }), &signers, 1200, "the last account is missing");
        for position in writable_positions(opcode) {
            // The transaction's fee payer and a signing payer stay writable for the runtime, so the
            // case uses a payer that is neither.
            let readonly = edited(&ix, |_, a| {
                if a[*position].pubkey == keeper().pubkey() { a[*position].pubkey = stranger().pubkey(); }
                a[*position].is_writable = false;
            });
            let mut signers = signers.clone();
            let other = stranger();
            signers.push(&other);
            let signers: Vec<&Keypair> = signers.into_iter().filter(|k| readonly.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
            s.code(&world, &format!("{name}: account {position} is not writable"), readonly, &signers, 1200, &format!("account {position} must be writable"));
        }
        s.group = "ALIAS";
        alias_case(s, opcode, &world, &ix, &signers);
    }
    permitted_alias_cases(s);
}

/// Every pair of positions except the permitted one, sent one by one. The row shows the first pair.
fn alias_case(s: &mut Suite, opcode: usize, world: &World, ix: &Instruction, signers: &[&Keypair]) {
    let count = own_accounts(ix);
    let pairs: Vec<(usize, usize)> = (0..count).flat_map(|i| (i + 1..count).map(move |j| (i, j))).filter(|p| permitted_alias(opcode) != Some(*p)).collect();
    let aliased = |(i, j): (usize, usize)| edited(ix, |_, a| a[j] = a[i].clone());
    let mut others = world.clone();
    let mut accepted = vec![];
    for pair in &pairs[1..] {
        let ix = aliased(*pair);
        let signers: Vec<&Keypair> = signers.iter().copied().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
        let out = send(&mut others, &signers, &[ix]);
        if !out.matches(&Expect::Code("Register", 1200)) || !out.changed.is_empty() { accepted.push(format!("{pair:?} {}", out.error)); }
    }
    let row = s.code(world, &format!("{}: repeated accounts", NAMES[opcode]), aliased(pairs[0]), signers, 1200,
        &format!("any of {} pairs of positions names one account twice", pairs.len()));
    row.check(accepted.is_empty(), &format!("the other {} pairs are refused with 1200 {}", pairs.len() - 1, accepted.join(", ")).trim_end().to_string());
    row.metric("pairs", pairs.len() as u64);
}

fn permitted_alias_cases(s: &mut Suite) {
    let mut world = ready_to_propose();
    let mut ix = ix_propose(&world, &Bundle::r1());
    ix.accounts[0] = ws(operator().pubkey());
    ix.accounts[1] = ws(operator().pubkey());
    let expected = world.expected_release(&Bundle::r1());
    let before = world.lamports(operator().pubkey());
    let rent = world.rent(544);
    s.accepted(&mut world, "ProposeRelease: the operator pays", "Positions 0 and 1 may be the same account", ix, &[&operator()])
        .check(world.data(release_key(1)) == expected.bytes(), "the release is byte for byte as specified")
        .check(before - world.lamports(operator().pubkey()) == rent, "the operator paid the funding");
    let mut world = World::with_head();
    let ix = ix_reserve(&world, &market_a(0));
    let same = { let a = &ix.accounts; a[4].pubkey == SYSTEM && a[5].pubkey == SYSTEM };
    s.accepted(&mut world, "ReserveCurve: no last market", "Positions 4 and 5 are both the system program for a new slot", ix, &[]).check(same, "both positions hold the system program");
}
