// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The order of checks (sections 6, 6.1 and 14.2). Each ladder lists one fault per check in the
// order of the specification. A case carries one fault and all later ones, so the error it returns
// must be that of the earliest. Neighbouring checks with the same error cannot be told apart.

struct Attempt { world: World, ix: Instruction, market: Market }
type Fault = (&'static str, Expect, fn(&mut Attempt));

const fn code(code: u32) -> Expect { Expect::Code("Register", code) }

fn ladder(s: &mut Suite, name: &str, mut at: Attempt, through_curve: bool, faults: &[Fault]) {
    for (i, (fault, expect, apply)) in faults.iter().enumerate().rev() {
        apply(&mut at);
        let ix = if through_curve { as_curve(&at.market, at.ix.clone()) } else { at.ix.clone() };
        let keys = [bootstrap(), operator(), stranger(), keeper()];
        let signers: Vec<&Keypair> = keys.iter().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
        let later = faults.len() - 1 - i;
        s.refused(&at.world, &format!("order of {name}, check {}: {fault}", i + 1), ix, &signers, expect.clone(), &format!("{fault}; {later} later checks would fail too"));
    }
}

fn order_cases(s: &mut Suite) {
    s.group = "REG-ORDER";
    initialize_order(s);
    proposal_order(s);
    reservation_order(s);
    commit_order(s);
}

fn initialize_order(s: &mut Suite) {
    let world = World::programs();
    let ix = ix_initialize(operator().pubkey(), TARGET, FEE_BPS, NOTICE, 0);
    ladder(s, "Initialize", Attempt { world, ix, market: market_a(0) }, false, &[
        ("data length", code(1200), |t| t.ix.data.push(0)),
        ("bootstrap signature", UNSIGNED, |t| t.ix.accounts[0].is_signer = false),
        ("config writable", code(1200), |t| t.ix.accounts[1].is_writable = false),
        ("bootstrap key", code(1232), |t| t.ix.accounts[0].pubkey = stranger().pubkey()),
        ("operator not zero", code(1251), |t| t.ix.data[1..33].fill(0)),
        ("target range", code(1264), |t| put(&mut t.ix.data, 33, &0u64.to_le_bytes())),
        ("fee range", code(1223), |t| put(&mut t.ix.data, 41, &0u64.to_le_bytes())),
        ("notice range", code(1263), |t| put(&mut t.ix.data, 49, &u64::MAX.to_le_bytes())),
        ("config address", code(1202), |t| t.ix.accounts[1].pubkey = release_key(1)),
        ("config absent", code(1233), |t| t.world = World::initialized(NOTICE)),
        ("funding", code(1277), |_| ()),
    ]);
}

fn proposal_order(s: &mut Suite) {
    let mut world = ready_to_propose();
    // The last sequence is part of the ladder; the release address follows from it.
    world.patch(config_key(), |a| put(&mut a.data, 128, &u64::MAX.to_le_bytes()));
    let mut ix = ix_propose(&world, &Bundle::r1());
    put(&mut ix.data, 94, &0u64.to_le_bytes());
    fn data_of(t: &mut Attempt, position: usize, change: impl FnOnce(&mut Account)) {
        let program = t.ix.accounts[position].pubkey;
        t.world.patch(programdata(program), change);
    }
    ladder(s, "ProposeRelease", Attempt { world, ix, market: market_a(0) }, false, &[
        ("account count", code(1200), |t| { t.ix.accounts.pop(); }),
        ("component count", code(1266), |t| {
            t.ix.data[21] = 5;
            for i in 0..4 { t.ix.accounts.push(r(named(&format!("further account {i}")))); }
        }),
        ("alias", code(1200), |t| t.ix.accounts[20].pubkey = t.ix.accounts[18].pubkey),
        ("payer signature", UNSIGNED, |t| t.ix.accounts[1] = w(stranger().pubkey())),
        ("system program", code(1200), |t| t.ix.accounts[4].pubkey = named("no system program")),
        ("operator signature", UNSIGNED, |t| t.ix.accounts[0].is_signer = false),
        ("config", code(1202), |t| t.world.patch(config_key(), |a| a.data[7] ^= 1)),
        ("operator key", code(1201), |t| t.ix.accounts[0].pubkey = stranger().pubkey()),
        ("head version", code(1203), |t| put(&mut t.ix.data, 1, &9u64.to_le_bytes())),
        ("pending release", code(1258), |t| t.world.patch(config_key(), |a| a.data[136] = 1)),
        ("handover interface", code(1210), |t| t.ix.data[9] = 2),
        ("verifier interface", code(1211), |t| t.ix.data[11] = 2),
        ("wrapper is not the platform", code(1209), |t| t.ix.accounts[5].pubkey = register()),
        ("wrapper is a program", code(1206), |t| t.ix.accounts[5].pubkey = named("no program")),
        ("wrapper ProgramData", code(1207), |t| t.ix.accounts[6].pubkey = named("no ProgramData")),
        ("wrapper without upgrade authority", code(1208), |t| data_of(t, 5, |a| a.data[12] = 1)),
        ("wrapper with executable bytes", code(1249), |t| data_of(t, 5, |a| a.data.truncate(45))),
        ("verifier is a program", code(1206), |t| t.ix.accounts[7].pubkey = named("no verifier")),
        ("feed ProgramData", code(1207), |t| t.ix.accounts[10].pubkey = named("no feed ProgramData")),
        ("first component without upgrade authority", code(1208), |t| data_of(t, 15, |a| a.data[12] = 1)),
        ("second component with executable bytes", code(1249), |t| data_of(t, 17, |a| a.data.truncate(45))),
        ("third component is a program", code(1206), |t| t.ix.accounts[19].pubkey = named("no component")),
        ("evidence offsets", code(1269), |t| put(&mut t.ix.data, 15, &u16::MAX.to_le_bytes())),
        ("quote mint", code(1213), |t| t.ix.accounts[11].pubkey = named("no quote mint")),
        ("token program", code(1229), |t| t.ix.accounts[12].pubkey = named("no token program")),
        ("vault", code(1230), |t| t.ix.accounts[13].pubkey = named("no vault")),
        ("end of the notice", code(1275), |t| t.world.clock(BASE_SLOT + 1, i64::MAX)),
        ("Verifier", Expect::Code("Verifier", 1339), |t| t.world.expect_release(&Bundle::r1(), 1339)),
        ("Wrapper identity", Expect::Code("Wrapper", 1400), |t| t.ix.data[30] ^= 1),
        ("release address", code(1205), |t| t.ix.accounts[3].pubkey = release_key(2)),
        ("last sequence", code(1204), |_| ()),
    ]);
}

fn reservation_order(s: &mut Suite) {
    /// The checks before the slot is read.
    const FIRST: [Fault; 6] = [
        ("account count", code(1200), |t| { t.ix.accounts.pop(); }),
        ("config", code(1202), |t| t.world.patch(config_key(), |a| a.data[7] ^= 1)),
        ("curve signer", code(1214), |t| t.ix.data[35] ^= 1),
        ("system program", code(1200), |t| t.ix.accounts[4].pubkey = named("no system program")),
        ("payer signature", UNSIGNED, |t| t.ix.accounts[1] = w(stranger().pubkey())),
        ("slot writable", code(1200), |t| t.ix.accounts[3].is_writable = false),
    ];
    /// The same instruction for another epoch, signed by the curve of that epoch.
    fn epoch(t: &mut Attempt, epoch: u16) {
        t.market = market_a(epoch);
        let (curve, bump) = t.market.curve();
        t.ix.accounts[0].pubkey = curve;
        put(&mut t.ix.data, 33, &epoch.to_le_bytes());
        t.ix.data[35] = bump;
    }
    let world = World::with_head();
    let mut ix = reserve_inner(&world, &market_a(0));
    put(&mut ix.data, 36, &0u64.to_le_bytes());
    let new_slot: [Fault; 4] = [
        ("slot address", code(1252), |t| t.ix.accounts[3].pubkey = slot_key(named("mint B"))),
        ("epoch", code(1216), |t| epoch(t, 1)),
        ("last market record", code(1270), |t| t.ix.accounts[5].pubkey = named("nothing here")),
        ("funding", code(1277), |_| ()),
    ];
    ladder(s, "ReserveCurve, new slot", Attempt { world, ix, market: market_a(0) }, true, &[&FIRST[..], &new_slot].concat());

    fn slot(t: &mut Attempt, change: impl FnOnce(&mut Account)) { t.world.patch(slot_key(named("mint A")), change); }
    let world = World::graduated();
    let ix = reserve_inner(&world, &market_a(1));
    let existing: [Fault; 6] = [
        ("slot", code(1252), |t| slot(t, |a| a.data[7] ^= 1)),
        ("slot is free", code(1217), |t| slot(t, |a| a.data[48] = 1)),
        ("last epoch", code(1226), |t| slot(t, |a| a.data[10..12].fill(0xff))),
        ("epoch", code(1216), |t| epoch(t, 2)),
        ("last market record", code(1270), |t| t.ix.accounts[5].pubkey = named("nothing here")),
        ("last market ended", code(1218), |_| ()),
    ];
    ladder(s, "ReserveCurve, existing slot", Attempt { world, ix, market: market_a(1) }, true, &[&FIRST[..], &existing].concat());
}

fn commit_order(s: &mut Suite) {
    fn slot(t: &mut Attempt, change: impl FnOnce(&mut Account)) { t.world.patch(slot_key(named("mint A")), change); }
    let world = World::reserved();
    let mut ix = commit_inner(&world, &market_a(0));
    put(&mut ix.data, 212, &0u64.to_le_bytes());
    ladder(s, "CommitGraduation", Attempt { world, ix, market: market_a(0) }, true, &[
        ("account count", code(1200), |t| { t.ix.accounts.pop(); }),
        ("config", code(1202), |t| t.world.patch(config_key(), |a| a.data[7] ^= 1)),
        ("curve signer", code(1214), |t| t.ix.data[35] ^= 1),
        ("payer signature", UNSIGNED, |t| t.ix.accounts[1] = w(stranger().pubkey())),
        ("system program", code(1200), |t| t.ix.accounts[6].pubkey = named("no system program")),
        ("slot", code(1252), |t| slot(t, |a| a.data[7] ^= 1)),
        ("reservation of the curve", code(1219), |t| slot(t, |a| { a.data[48] ^= 1; a.data[10] = 0; })),
        ("reserved epoch", code(1271), |t| slot(t, |a| a.data[10] ^= 1)),
        ("release record", code(1276), |t| t.world.patch(release_key(1), |a| a.data[7] ^= 1)),
        ("activated release", code(1220), |t| put(&mut t.ix.data, 36, &9u64.to_le_bytes())),
        ("market counter", code(1250), |t| slot(t, |a| a.data[12..16].fill(0xff))),
        ("record address", code(1221), |t| t.ix.accounts[5].pubkey = market_key(named("mint A"), 1).0),
        ("record absent", code(1222), |t| t.world.register_account(market_a(0).record(), vec![1; 320])),
        ("funding", code(1277), |_| ()),
    ]);
}
