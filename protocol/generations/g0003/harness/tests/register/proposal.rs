// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode 5, section 14.2.

/// Positions of the program accounts in a proposal with three components.
const PROGRAM_POSITIONS: [(usize, &str); 6] = [(5, "wrapper"), (7, "verifier"), (9, "feed"), (15, "first component"), (17, "second component"), (19, "third component")];

fn proposal_cases(s: &mut Suite) {
    s.group = "REG-BUNDLE";
    accepted_proposals(s);
    proposal_order_cases(s);
    proposal_program_cases(s);
    proposal_collateral_cases(s);
    proposal_call_cases(s);
    proposal_record_cases(s);
    s.group = "REG-MANIFEST";
    manifest_vector_case(s);
}

fn accepted_proposals(s: &mut Suite) {
    for count in [0, 1, 2, 3, 4] {
        let mut world = World::initialized(NOTICE);
        let bundle = Bundle::with_components(count);
        world.expect_release(&bundle, 0);
        let release = release_key(1);
        let expected = world.expected_release(&bundle).bytes();
        let config = ConfigV1 { next_sequence: 2, pending_release: release, ..world.config() };
        let ix = ix_propose(&world, &bundle);
        s.accepted(&mut world, &format!("propose a release with {count} components"), "The record holds the bundle, the zero predecessor of a first release, the manifest and the notice; Verifier and Wrapper received exactly the specified calls",
            ix, &[&operator()])
            .wrote(&world, &[(release, expected, "release"), (config_key(), config.bytes(), "config")], &[keeper().pubkey()])
            .check(world.lamports(release) == world.rent(544), "the release holds exactly the funding");
    }
    let mut world = ready_to_propose();
    let bundle = Bundle::generic_layout();
    world.expect_release(&bundle, 0);
    let (ix, expected) = (ix_propose(&world, &bundle), world.expected_release(&bundle));
    let config = ConfigV1 { next_sequence: 2, pending_release: release_key(1), ..world.config() };
    s.accepted(&mut world, "propose a release with another evidence layout", "Offsets and minimum size other than those of FEED v3 are stored and hashed as stated", ix, &[&operator()])
        .wrote(&world, &[(release_key(1), expected.bytes(), "release"), (config_key(), config.bytes(), "config")], &[keeper().pubkey()]);
    let mut world = World::with_head();
    world.clock(BASE_SLOT + 7, BASE_TIME + 70);
    let bundle = Bundle { schema: 0, min_size: u32::MAX, time_offset: u16::MAX, slot_offset: 0, qualification: [0; 32], ..Bundle::r1() };
    world.expect_release(&bundle, 0);
    let expected = world.expected_release(&bundle);
    let head = world.config().head;
    let ix = ix_propose(&world, &bundle);
    s.accepted(&mut world, "propose a second release", "The predecessor is the head at proposal; schema and qualification are stored without interpretation", ix, &[&operator()])
        .wrote(&world, &[(release_key(2), expected.bytes(), "release"), (config_key(), ConfigV1 { next_sequence: 3, pending_release: release_key(2), ..World::with_head().config() }.bytes(), "config")], &[keeper().pubkey()])
        .check(expected.predecessor == head && head == release_key(1), "the predecessor is release 1");
}

fn ready_to_propose() -> World {
    let mut world = World::initialized(NOTICE);
    world.expect_release(&Bundle::r1(), 0);
    world
}

fn proposal_order_cases(s: &mut Suite) {
    let base = ready_to_propose();
    let ok = ix_propose(&base, &Bundle::r1());
    let mut ix = ok.clone();
    ix.accounts[0] = rs(stranger().pubkey());
    s.code(&base, "propose release by another key", ix, &[&stranger()], 1201, "the signer is not the operator");
    let mut ix = ok.clone();
    ix.accounts[0].is_signer = false;
    s.refused(&base, "propose release without the operator signature", ix, &[], UNSIGNED, "the operator did not sign");
    let mut ix = ok.clone();
    ix.accounts[1] = w(stranger().pubkey());
    s.refused(&base, "propose release without the payer signature", ix, &[&operator()], UNSIGNED, "the payer did not sign");
    let mut ix = ok.clone();
    ix.accounts[4] = r(TOKEN);
    s.code(&base, "propose release with a wrong system program", ix, &[&operator()], 1200, "account 4 is not the system program");
    let mut ix = ok.clone();
    put(&mut ix.data, 1, &1u64.to_le_bytes());
    s.code(&base, "propose release for another head", ix, &[&operator()], 1203, "the expected head version is not the current one");
    let mut world = base.clone();
    world.propose(&Bundle::r1());
    s.code(&world, "propose release while one is pending", ix_propose(&world, &Bundle::r1()), &[&operator()], 1258, "a release proposal is pending");
    for version in [0, 2, 257] {
        s.code(&base, &format!("propose release with handover interface {version}"), ix_propose(&base, &Bundle { handover: version, ..Bundle::r1() }), &[&operator()], 1210, "only handover interface 1 is supported");
        s.code(&base, &format!("propose release with verifier interface {version}"), ix_propose(&base, &Bundle { verifier_iface: version, ..Bundle::r1() }), &[&operator()], 1211, "only verifier interface 1 is supported");
    }
    for (name, bundle) in [("time", Bundle { time_offset: 297, ..Bundle::r1() }), ("slot", Bundle { slot_offset: 297, ..Bundle::r1() }),
                           ("largest", Bundle { time_offset: u16::MAX, min_size: 65_542, ..Bundle::r1() }), ("zero size", Bundle { time_offset: 0, slot_offset: 0, min_size: 0, ..Bundle::r1() })] {
        s.code(&base, &format!("propose release with evidence offsets outside the size: {name}"), ix_propose(&base, &bundle), &[&operator()], 1269, "an evidence offset plus 8 exceeds the minimum size");
    }
    let mut world = base.clone();
    s.accepted(&mut world, "propose release with evidence offsets at the end", "An offset plus 8 may equal the minimum size", ix_propose(&base, &Bundle { time_offset: 296, slot_offset: 296, ..Bundle::r1() }), &[&operator()]);
    let mut five = ok.clone();
    five.data[21] = 5;
    for k in [key(ids::COMPONENTS[3]), named("another program")] {
        five.accounts.extend([r(k), r(programdata(k))]);
    }
    s.code(&base, "propose release with five components", five, &[&operator()], 1266, "componentCount is above four");
    let mut ix = ok.clone();
    ix.data[21] = 4;
    s.code(&base, "propose release with a component missing", ix, &[&operator()], 1200, "the account count is not 15 + 2 x componentCount");
    let mut ix = ok;
    ix.data[21] = 2;
    s.code(&base, "propose release with a component too many", ix, &[&operator()], 1200, "the account count is not 15 + 2 x componentCount");
}

fn proposal_program_cases(s: &mut Suite) {
    let base = ready_to_propose();
    let ok = ix_propose(&base, &Bundle::r1());
    let mut fake = base.clone();
    // Executable and owned by the loader, but it names the ProgramData of another program.
    let imposter = named("program with foreign ProgramData");
    let foreign = programdata(named("another program"));
    let template = base.sim.get_account(&named("another program")).unwrap();
    fake.sim.set_account(imposter, template);
    let v2 = named("program of loader v2");
    for (position, name) in PROGRAM_POSITIONS {
        let with = |program: Address, data: Address| {
            let mut ix = ok.clone();
            ix.accounts[position].pubkey = program;
            ix.accounts[position + 1].pubkey = data;
            ix
        };
        let program = ok.accounts[position].pubkey;
        s.code(&base, &format!("{name} is not executable"), with(foreign, programdata(foreign)), &[&operator()], 1206, "the account belongs to loader-v3 but is not executable");
        s.code(&base, &format!("{name} has another loader"), with(v2, programdata(v2)), &[&operator()], 1206, "the program is not owned by loader-v3");
        s.code(&base, &format!("{name} with another ProgramData"), with(program, foreign), &[&operator()], 1207, "the ProgramData is not the one of the program");
        s.code(&base, &format!("{name} without ProgramData"), with(program, named("nothing here")), &[&operator()], 1207, "the ProgramData account does not exist");
        s.code(&fake, &format!("{name} names a foreign ProgramData"), with(imposter, foreign), &[&operator()], 1207, "the named ProgramData is not derived from the program id");
        let mut world = base.clone();
        world.patch(programdata(program), |a| a.data[12] = 1);
        s.code(&world, &format!("{name} is upgradeable"), ok.clone(), &[&operator()], 1208, "the ProgramData has an upgrade authority");
        let mut world = base.clone();
        world.patch(programdata(program), |a| a.data.truncate(45));
        s.code(&world, &format!("{name} has no executable bytes"), ok.clone(), &[&operator()], 1249, "the executable range is empty");
        type Damage = fn(&mut Account);
        // A program account with another tag cannot be tested: the simulator refuses to load it.
        let damaged: [(Address, &str, Damage); 4] = [
            (program, "a program account of 37 bytes", |a| a.data.push(0)),
            (programdata(program), "a ProgramData of another owner", |a| a.owner = third_party()),
            (programdata(program), "a ProgramData shorter than its header", |a| a.data.truncate(44)),
            (programdata(program), "a ProgramData with another tag", |a| a.data[0] = 2),
        ];
        for (at, what, damage) in damaged {
            let mut world = base.clone();
            world.patch(at, damage);
            s.code(&world, &format!("{name} has {what}"), ok.clone(), &[&operator()], 1207, &format!("the bundle names {what}"));
        }
    }
    for (name, program) in [("Register", register()), ("Curve", curve_program())] {
        let bundle = Bundle { wrapper: program, ..Bundle::r1() };
        s.code(&base, &format!("wrapper is the {name}"), ix_propose(&base, &bundle), &[&operator()], 1209, &format!("the wrapper is the {name}"));
    }
}

fn proposal_collateral_cases(s: &mut Suite) {
    let mut base = ready_to_propose();
    let ok = ix_propose(&base, &Bundle::r1());
    let other_mint = named("another mint");
    let mint = base.data(key(ids::QUOTE_MINT));
    base.token_program_account(other_mint, mint);
    let mut ix = ok.clone();
    ix.accounts[11].pubkey = other_mint;
    s.code(&base, "another quote mint", ix, &[&operator()], 1213, "the mint is not the compiled quote mint");
    let mut ix = ok;
    ix.accounts[12].pubkey = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
    s.code(&base, "Token-2022 as token program", ix, &[&operator()], 1229, "the token program is not the classic one");
    base.token_account(named("vault of another mint"), other_mint, 1);
    base.token_account(named("uninitialised vault"), key(ids::QUOTE_MINT), 0);
    base.token_account(named("frozen vault"), key(ids::QUOTE_MINT), 2);
    let copy = base.copy_of(key(ids::VAULT));
    for (name, vault) in [("of another mint", named("vault of another mint")), ("not initialised", named("uninitialised vault")), ("frozen", named("frozen vault")),
                          ("of another program", copy), ("that is a mint", other_mint), ("that does not exist", named("nothing here"))] {
        s.code(&base, &format!("vault {name}"), ix_propose(&base, &Bundle { vault, ..Bundle::r1() }), &[&operator()], 1230, "the vault is not a usable quote token account");
    }
}

fn proposal_call_cases(s: &mut Suite) {
    let mut base = ready_to_propose();
    let bundle = Bundle::r1();
    base.expect_release(&bundle, 1339);
    s.refused(&base, "verifier refuses the bundle", ix_propose(&base, &bundle), &[&operator()], Expect::Code("Verifier", 1339), "the Verifier's error arrives unchanged");
    base.token_account(named("second vault"), key(ids::QUOTE_MINT), 1);
    let swapped = Bundle { components: vec![bundle.components[1], bundle.components[0], bundle.components[2]], ..bundle.clone() };
    let mut second_state = base.clone();
    second_state.third_party(named("second preState"), vec![0; 104]);
    for (name, world, bundle) in [
        ("policy", &base, Bundle { policy: [7; 32], ..bundle.clone() }),
        ("component order", &base, swapped),
        ("component key", &base, Bundle { components: bundle.components[..2].iter().copied().chain([named("another program")]).collect(), ..bundle.clone() }),
        ("verifier", &base, Bundle { verifier: named("second verifier"), ..bundle.clone() }),
        ("feed program", &base, Bundle { feed: named("another program"), ..bundle.clone() }),
        ("vault", &base, Bundle { vault: named("second vault"), ..bundle.clone() }),
        ("preState", &second_state, Bundle { pre_state: named("second preState"), ..bundle.clone() }),
    ] {
        let mut world = world.clone();
        world.expect_release(&bundle, 0);
        s.refused(&world, &format!("wrapper compiled for another {name}"), ix_propose(&world, &bundle), &[&operator()], Expect::Code("Wrapper", 1400), "the commitment is not the one compiled into the Wrapper");
    }
}

fn proposal_record_cases(s: &mut Suite) {
    let base = ready_to_propose();
    let ok = ix_propose(&base, &Bundle::r1());
    let mut ix = ok.clone();
    ix.accounts[3].pubkey = release_key(2);
    s.code(&base, "release account of another sequence", ix, &[&operator()], 1205, "the release is not at the address of nextSequence");
    let mut world = base.clone();
    // Not zeroed: only the Register can create this address, so the state must count as constructed.
    world.register_account(release_key(1), vec![1; 544]);
    s.code(&world, "release account exists", ok.clone(), &[&operator()], 1205, "the release account exists");
    let mut world = base.clone();
    world.patch(config_key(), |a| put(&mut a.data, 128, &u64::MAX.to_le_bytes()));
    s.code(&world, "last release sequence", ix_propose(&world, &Bundle::r1()), &[&operator()], 1204, "nextSequence cannot increase");
    let mut world = base.clone();
    world.clock(BASE_SLOT + 1, i64::MAX - NOTICE as i64 + 1);
    s.code(&world, "notice ends after the end of time", ok.clone(), &[&operator()], 1275, "now + noticeSeconds does not fit i64");
    world.clock(BASE_SLOT + 1, i64::MAX - NOTICE as i64);
    let expected = world.expected_release(&Bundle::r1());
    s.accepted(&mut world, "notice ends at the end of time", "eligibleAt may equal the largest i64", ok, &[&operator()])
        .check(world.data(release_key(1)) == expected.bytes() && expected.eligible_at == i64::MAX, "the release is byte for byte as specified");

    let mut world = base;
    let first = world.propose(&Bundle::r1());
    world.must(ix_cancel_release(operator().pubkey(), first), &[&operator()]);
    let expected = world.expected_release(&Bundle::r1());
    let ix = ix_propose(&world, &Bundle::r1());
    s.accepted(&mut world, "propose after a cancellation", "The sequence of a cancelled release is not used again", ix, &[&operator()])
        .check(world.data(release_key(2)) == expected.bytes() && expected.sequence == 2, "the new release has sequence 2")
        .check(world.data(first)[25] == 3, "the cancelled record stays");
}

/// The fixed vector of section 5.1: ProgramData accounts with trailing padding, their digests and
/// the manifest. Its expected values come from a separate script (sources/register/testing).
fn manifest_vector_case(s: &mut Suite) {
    let vector: serde_json::Value = serde_json::from_str(include_str!(concat!(env!("HARNESS_FIXTURES"), "/manifest_vector.json"))).expect("vector");
    let hex = |v: &serde_json::Value| -> Vec<u8> {
        let t = v.as_str().expect("hex text");
        (0..t.len()).step_by(2).map(|i| u8::from_str_radix(&t[i..i + 2], 16).unwrap()).collect()
    };
    let mut world = World::initialized(NOTICE);
    let mut bundle = Bundle::r1();
    bundle.schema = vector["schemaId"].as_str().unwrap().parse().unwrap();
    bundle.qualification = hex(&vector["qualification"]).try_into().unwrap();
    let programs = vector["programs"].as_array().unwrap();
    assert_eq!(programs.len(), bundle.programs().len());
    for (entry, program) in programs.iter().zip(bundle.programs()) {
        assert_eq!(hex(&entry["program"]), program.to_bytes(), "the vector names the test programs");
        let content = hex(&entry["programData"]);
        world.patch(programdata(program), |a| { a.lamports = a.lamports.max(10_000_000); a.data = content; });
    }
    world.expect_release(&bundle, 0);
    let expected = world.expected_release(&bundle);
    let ix = ix_propose(&world, &bundle);
    s.accepted(&mut world, "manifest vector", "The Register, the harness and a separate script compute the same manifest from ProgramData accounts with trailing padding", ix, &[&operator()])
        .check(expected.digests.iter().zip(programs).all(|(d, e)| d[..] == hex(&e["executableDigest"])), "the executable digests equal the vector")
        .check(expected.manifest_input() == hex(&vector["manifestInput"]), "the manifest input equals the vector")
        .check(world.data(release_key(1))[448..480] == hex(&vector["manifest"]), "the stored manifest equals the vector");
}
