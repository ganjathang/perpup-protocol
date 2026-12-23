// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode, data length, account count, aliases and writable privileges (sections 0 and 7).

struct Valid {
    name: &'static str, world: World, ix: Instruction, signer: Option<Keypair>, writable: &'static [usize],
    /// Positions that may name one account twice (section 0).
    alias: Option<(usize, usize)>,
}

/// Every instruction in a state in which it succeeds. HandoverV1 needs the pool's signature and
/// FinalizeHandoverV1 a handover, so sent alone these two fail later than every check of this file.
fn valid_instructions() -> Vec<Valid> {
    let site = site_a();
    let user = Some(wallet("alice"));
    let (head, mut funded) = (World::with_head(), World::funded());
    let shares = funded.tokens(shares_of("alice", site.shares(0)));
    funded.share_account("alice", site.shares(0));
    let mut full = World::full();
    let g = full.graduation();
    full.wait(600);
    let burned = ownerless();
    let mut handover = g.wrapper.clone();
    handover.program_id = curve_program();
    handover.accounts.truncate(15);
    handover.data = [&[30u8][..], &1u64.to_le_bytes(), &[g.wrapper.data[9]]].concat();
    let row = |name, world: &World, ix: Instruction, signer: Option<Keypair>, writable| Valid { name, world: world.clone(), ix, signer, writable, alias: None };
    let mut all = vec![
        row("Open", &head, ix_open(&head, &site), Some(opener()), &[0usize, 1, 2, 3, 4, 9][..]),
        row("BuyV1", &funded, ix_buy(&funded, &site, "alice", 1_000_000), user, &[1, 2, 3, 5, 6, 7]),
        row("SellV1", &funded, ix_sell(&funded, &site, "alice", shares, false), Some(wallet("alice")), &[1, 2, 3, 5, 6, 7]),
        row("Reopen", &full, ix_reopen(&site), None, &[0]),
        row("SweepV1", &funded, ix_sweep(&site), None, &[0, 1, 2, 4, 6]),
        row("RecoveryResetV1", &burned, ix_recovery(&burned, &site), None, &[0, 2, 3]),
        row("HandoverV1", &full, handover, None, &[0, 4, 5, 6, 7, 8]),
        row("FinalizeHandoverV1", &full, g.finalize, Some(opener()), &[0, 11, 12, 13]),
    ];
    all[0].alias = Some((7, 12));
    all
}

/// Signers among `keys` that `ix` still names as signers.
fn needed<'a>(ix: &Instruction, keys: &'a [Keypair]) -> Vec<&'a Keypair> {
    keys.iter().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect()
}

/// Accounts of the Curve program with genuine content at an address that is not theirs, and stored
/// values that no sequence of instructions reaches.
fn record_cases(s: &mut Suite) {
    s.group = "CRV-RECORDS";
    let site = site_a();
    for mut v in valid_instructions() {
        let Some(position) = v.ix.accounts.iter().position(|a| a.pubkey == site.key).filter(|_| v.name != "Open") else { continue };
        let copy = named("copy of the curve");
        let content = v.world.sim.get_account(&site.key).unwrap();
        v.world.sim.set_account(copy, content);
        let ix = edited(&v.ix, |_, a| a[position].pubkey = copy);
        s.code(&v.world, &format!("{}: copy of the curve", v.name), ix, &v.signer.iter().collect::<Vec<_>>(), 1191, "the curve is not at its canonical address");
    }
    let mut world = World::funded();
    let quote = world.curve(&site).u(crv::VQ);
    world.patch_u64(site.key, crv::VQ, quote * 10);
    s.code(&world, "sell: price path that would pay more than the reserve", ix_sell(&world, &site, "alice", world.tokens(shares_of("alice", site.shares(0))) - 1, false),
        &[&wallet("alice")], 1189, "the formula gives more than the reserve");
    let mut world = World::full();
    let g = world.graduation();
    world.patch(site.key, |a| {
        a.data[crv::PHASE] = HANDOVER;
        put(&mut a.data, crv::RELEASE, release_key(2).as_ref());
    });
    s.code(&world, "finalisation: the head instead of the bound release", g.finalize, &[&opener()], 1142, "the curve is bound to another release than the head");
}

fn shape_cases(s: &mut Suite) {
    s.group = "CRV-OPCODES";
    let base = World::open();
    let accounts = vec![w(site_a().key)];
    // Opcodes that this program must not know, and neighbours.
    for opcode in [2u8, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 29, 32, 255] {
        s.refused(&base, &format!("unknown opcode {opcode}"), curve_ix(vec![opcode], accounts.clone()), &[], Expect::Runtime("Curve", "InvalidInstructionData"), "the opcode is unknown");
    }
    s.code(&base, "empty instruction data", curve_ix(vec![], accounts), &[], 1152, "there is no opcode");
    s.code(&base, "no accounts", curve_ix(vec![5], vec![]), &[], 1152, "the account list is empty");
    let full = valid_instructions().pop().unwrap();
    s.code(&full.world, "FinalizeHandoverV1: data without a tail length", edited(&full.ix, |d, _| d.truncate(17)), &[&opener()], 1152, "the data ends before the tail length");
    for v in valid_instructions() {
        let name = v.name;
        let keys: Vec<Keypair> = v.signer.iter().map(Keypair::insecure_clone).collect();
        s.group = "CRV-OPCODES";
        let mut refuse = |what: &str, ix: Instruction, condition: &str| {
            let signers = needed(&ix, &keys);
            s.code(&v.world, &format!("{name}: {what}"), ix, &signers, 1152, condition);
        };
        refuse("one data byte more", edited(&v.ix, |d, _| d.push(0)), "the data is one byte too long");
        if v.ix.data.len() > 1 {
            refuse("one data byte less", edited(&v.ix, |d, _| { d.pop(); }), "the data is one byte too short");
        }
        if name != "FinalizeHandoverV1" {
            refuse("one account more", edited(&v.ix, |_, a| a.push(r(named("one more account")))), "the list has one account too many");
        }
        if v.ix.accounts.len() > 1 {
            let keep = if name == "FinalizeHandoverV1" { 16 } else { v.ix.accounts.len() - 1 };
            refuse("one account less", edited(&v.ix, |_, a| a.truncate(keep)), "the last account is missing");
        }
        for position in v.writable {
            refuse(&format!("account {position} is not writable"), edited(&v.ix, |_, a| a[*position].is_writable = false), &format!("account {position} must be writable"));
        }
        s.group = "CRV-ALIAS";
        if v.ix.accounts.len() > 1 { alias_case(s, &v, &keys); }
    }
}

/// Every pair of positions except the permitted one, sent one by one. The row shows the first pair.
fn alias_case(s: &mut Suite, v: &Valid, keys: &[Keypair]) {
    // The tail of a finalisation may repeat accounts.
    let count = v.ix.accounts.len().min(17);
    let pairs: Vec<(usize, usize)> = (0..count).flat_map(|i| (i + 1..count).map(move |j| (i, j))).filter(|p| v.alias != Some(*p)).collect();
    let aliased = |(i, j): (usize, usize)| edited(&v.ix, |_, a| a[j] = a[i].clone());
    let mut others = v.world.clone();
    let mut wrong = vec![];
    for pair in &pairs[1..] {
        let ix = aliased(*pair);
        let out = send(&mut others, &needed(&ix, keys), std::slice::from_ref(&ix));
        if !out.matches(&Expect::Code("Curve", 1152)) || !out.changed.is_empty() { wrong.push(format!("{pair:?} {}", out.error)); }
    }
    let first = aliased(pairs[0]);
    let row = s.code(&v.world, &format!("{}: repeated accounts", v.name), first.clone(), &needed(&first, keys), 1152,
        &format!("any of {} pairs of positions names one account twice", pairs.len()));
    row.check(wrong.is_empty(), format!("the other {} pairs are refused with 1152 {}", pairs.len() - 1, wrong.join(", ")).trim_end());
    row.metric("pairs", pairs.len() as u64);
}
