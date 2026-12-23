// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

/// The programs of a release, in the order of a proposal: Wrapper, Verifier, FEED, then the components.
const RELEASE_ROLES: [&str; 6] = ["wrapper", "verifier", "feed", "core", "adapter", "matcher"];

/// Their sizes in bytes, read from the binaries of the candidate that the graduation suite runs
/// (candidates/graduation.json). Refuses a binary that differs from the recorded one, so that the
/// measured bundle is the selected candidate.
fn release_program_bytes() -> [usize; 6] {
    let folder = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("candidates");
    let json = |name: &str| -> serde_json::Value { serde_json::from_slice(&std::fs::read(folder.join(name)).expect(name)).expect(name) };
    let (candidate, recorded) = (json("graduation.json"), json("graduation.sha256.json"));
    RELEASE_ROLES.map(|role| {
        let path = folder.join(candidate["programs"][role].as_str().expect(role));
        let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let hash: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(recorded["sha256"][role].as_str(), Some(hash.as_str()), "{role} is the candidate's binary");
        bytes.len()
    })
}

/// A world whose next proposal names programs of these sizes: ProgramData filled up with non-zero
/// padding, which the digest covers.
fn ready_with_sizes(sizes: &[usize]) -> (World, Bundle) {
    let mut world = World::initialized(NOTICE);
    let bundle = Bundle::with_components(sizes.len() - 3);
    for (program, size) in bundle.programs().into_iter().zip(sizes) {
        let rent = world.rent(45 + size);
        world.patch(programdata(program), |a| { a.data.resize(45 + size, 0xa5); a.lamports = rent; });
    }
    world.expect_release(&bundle, 0);
    (world, bundle)
}

/// Used by tools/validator_compute.py: writes the accounts of the measured proposal, then signs it
/// for the blockhash of the validator that loaded them.
#[test]
#[ignore = "needs a local validator, see tools/validator_compute.py"]
fn proposal_for_a_validator() {
    let out = std::path::PathBuf::from(std::env::var("VALIDATOR_FIXTURE").expect("VALIDATOR_FIXTURE"));
    let (world, bundle) = ready_with_sizes(&release_program_bytes());
    let mut ixs = [compute_limit(1_400_000), ix_propose(&world, &bundle)];
    if let Ok(blockhash) = std::env::var("VALIDATOR_BLOCKHASH") {
        let fund: u64 = std::env::var("VALIDATOR_FUND").expect("VALIDATOR_FUND").parse().expect("lamports");
        put(&mut ixs[1].data, 94, &fund.to_le_bytes());
        let message = v0::Message::try_compile(&keeper().pubkey(), &ixs, &[], blockhash.parse().expect("blockhash")).expect("compile");
        let tx = VersionedTransaction::try_new(VersionedMessage::V0(message), &[&keeper(), &operator()]).expect("sign");
        return std::fs::write(out.join("transaction.bin"), wincode::serialize(&tx).expect("serialize")).expect("write");
    }
    let mut keys: Vec<Address> = ixs.iter().flat_map(|ix| ix.accounts.iter().map(|m| m.pubkey).chain([ix.program_id])).collect();
    keys.extend([keeper().pubkey(), programdata(register()), programdata(key(ids::VERIFIER))]);
    keys.sort();
    keys.dedup();
    let accounts: Vec<serde_json::Value> = keys.iter().filter_map(|k| world.sim.get_account(k).map(|a| (k, a))).map(|(k, a)| serde_json::json!({
        "pubkey": k.to_string(), "lamports": a.lamports, "data": a.data, "owner": a.owner.to_string(), "executable": a.executable,
    })).collect();
    let fixture = serde_json::json!({ "accounts": accounts, "release": release_key(1).to_string(), "expected": world.expected_release(&bundle).bytes() });
    std::fs::write(out.join("fixture.json"), fixture.to_string()).expect("write");
}

/// Bump candidates the loader and the Register try for a proposal: one search per program and one for the release.
fn searched(bundle: &Bundle, release: Address) -> u64 {
    let tried = |bump: u8| 256 - u64::from(bump);
    let release_bump = (0..=u64::from(u8::MAX)).find_map(|n| {
        let (k, bump) = pda(register(), &[b"rels", &n.to_le_bytes()]);
        (k == release).then_some(bump)
    });
    bundle.programs().iter().map(|k| tried(pda(LOADER_V3, &[k.as_ref()]).1)).sum::<u64>() + tried(release_bump.expect("a low sequence"))
}

/// Prints how the units of a proposal depend on the component count, the program sizes and the
/// address searches. The Verifier and the Wrapper are the small test programs. Run with --ignored.
#[test]
#[ignore = "prints a table for the operator tool"]
fn proposal_range() {
    println!("RANGE components,sequence,hashedBytes,tried,units,base,packetBytes");
    let release_bytes = release_program_bytes();
    for components in 0..=4 {
        let count = 3 + components;
        for scale in [0, 1, 2] {
            let sizes: Vec<usize> = (0..count).map(|i| release_bytes.get(i).copied().unwrap_or(release_bytes[5])).map(|n| if scale == 0 { 24_000 } else { scale * n }).collect();
            let (mut world, bundle) = ready_with_sizes(&sizes);
            for sequence in 1..=12 {
                let release = release_key(sequence);
                let ixs = [compute_limit(1_400_000), ix_propose(&world, &bundle)];
                let out = send(&mut world, &[&operator()], &ixs);
                assert!(out.accepted, "{}", out.error);
                let (hashed, tried) = (sizes.iter().sum::<usize>() as u64, searched(&bundle, release));
                println!("RANGE {components},{sequence},{hashed},{tried},{},{},{}", out.cu, out.cu as i64 - (1_500 * tried + hashed / 2) as i64, out.bytes);
                world.must(ix_cancel_release(operator().pubkey(), release), &[&operator()]);
            }
        }
    }
}

fn measurement_cases(s: &mut Suite) {
    s.group = "REG-COMPUTE";
    let mut measure = |name: &str, sizes: &[usize], proves: &str| {
        let (mut world, bundle) = ready_with_sizes(sizes);
        let expected = world.expected_release(&bundle);
        let ixs = [compute_limit(1_400_000), ix_propose(&world, &bundle)];
        let row = s.case(&mut world, name, proves, &ixs, &[&operator()], Expect::Ok, "");
        row.measured = true;
        row.check(world.data(release_key(1)) == expected.bytes(), "the release is byte for byte as specified");
        row.metric("hashedBytes", sizes.iter().sum::<usize>() as u64);
        let (cu, bytes) = (row.out.cu, row.out.bytes);
        row.check(cu <= 1_400_000, "the transaction stays within the compute limit").check(bytes <= 1_232, "the transaction fits one packet");
    };
    measure("compute of ProposeRelease with the six release programs", &release_program_bytes(), "Hashing the six programs of the first release fits the compute limit");
    measure("compute of ProposeRelease with programs of twice the size", &release_program_bytes().map(|n| 2 * n), "The compute grows with the hashed bytes; this gives the slope");
    let world = World::graduated();
    let m = market_a(0);
    let mut target = world.clone();
    let ix = ix_clear(operator().pubkey(), m.mint);
    let row = s.accepted(&mut target, "account sizes and rent", "Sizes and rent-exempt minimum of the four account types", ix, &[&operator()]);
    row.measured = true;
    for (name, k, size) in [("config", config_key(), 256), ("release", release_key(1), 544), ("mintSlot", slot_key(m.mint), 160), ("marketInstance", m.record(), 320)] {
        row.check(world.data(k).len() == size, &format!("{name} has {size} bytes")).metric(&format!("{name}Lamports"), world.lamports(k));
    }
}
