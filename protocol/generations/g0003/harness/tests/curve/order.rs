// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The order of checks. Each ladder lists one fault per check in the order of the program. A case
// carries one fault and all later ones, so the error it returns must be that of the earliest.
// Neighbouring checks with the same error cannot be told apart.

struct Attempt { world: World, ix: Instruction }
type Fault = (&'static str, Expect, fn(&mut Attempt));

const fn code(code: u32) -> Expect { Expect::Code("Curve", code) }

fn ladder(s: &mut Suite, name: &str, mut at: Attempt, faults: &[Fault]) {
    let keys = [opener(), wallet("alice")];
    for (i, (fault, expect, apply)) in faults.iter().enumerate().rev() {
        apply(&mut at);
        let later = faults.len() - 1 - i;
        s.refused(&at.world, &format!("order of {name}, check {}: {fault}", i + 1), at.ix.clone(), &needed(&at.ix, &keys), expect.clone(), &format!("{fault}; {later} later checks would fail too"));
    }
}

fn unsign(t: &mut Attempt) { t.ix.accounts[0].is_signer = false; }
fn one_account_more(t: &mut Attempt) { t.ix.accounts.push(r(named("one more account"))); }
fn curve_field(t: &mut Attempt, change: impl FnOnce(&mut Vec<u8>)) { t.world.patch(site_a().key, |a| change(&mut a.data)); }
fn spoil_curve(t: &mut Attempt) { curve_field(t, |d| d[0] ^= 1); }
fn freeze_curve(t: &mut Attempt) { curve_field(t, |d| d[crv::PHASE] = FROZEN); }
fn short_escrow(t: &mut Attempt) {
    let reserve = t.world.curve(&site_a()).u(crv::RESERVE);
    t.world.patch_u64(site_a().escrow(), 64, reserve - 1);
}

fn order_cases(s: &mut Suite) {
    s.group = "CRV-ORDER";
    let site = site_a();
    let world = World::with_head();
    let ix = edited(&ix_open(&world, &site), |d, _| d[35..51].fill(0));
    ladder(s, "Open", Attempt { world, ix }, &[
        ("account count", code(1152), one_account_more),
        ("payer signature", UNSIGNED, unsign),
        ("mint in the data", code(1152), |t| t.ix.data[1] ^= 1),
        ("source quote mint", code(1194), |t| {
            t.ix.accounts[11].pubkey = key(ids::SOURCE_QUOTE_MINT);
            put(&mut t.ix.data, 1, &ids::SOURCE_QUOTE_MINT);
        }),
        ("config", code(1100), |t| t.world.patch(config_key(), |a| a.data[0] ^= 1)),
        ("target and fee range", code(1165), |t| t.world.patch_u64(config_key(), 184, 0)),
        ("curve address", code(1191), |t| t.ix.accounts[1].pubkey = named("no curve")),
        ("share mint address", code(1191), |t| t.ix.accounts[2].pubkey = named("no share mint")),
        ("reserve escrow address", code(1191), |t| t.ix.accounts[3].pubkey = named("no escrow")),
        ("fee escrow address", code(1191), |t| t.ix.accounts[4].pubkey = named("no fee escrow")),
        ("funding", code(1197), |_| ()),
    ]);
    let world = World::funded();
    let ix = ix_buy(&world, &site, "alice", 1_000_000);
    ladder(s, "BuyV1", Attempt { world, ix }, &[
        ("account count", code(1152), one_account_more),
        ("buyer signature", UNSIGNED, unsign),
        ("quote mint", code(1152), |t| t.ix.accounts[4].pubkey = named("no quote mint")),
        ("curve", code(1191), spoil_curve),
        ("phase", code(1172), freeze_curve),
        ("epoch", code(1160), |t| t.ix.data[17] ^= 1),
        ("reset nonce", code(1161), |t| t.ix.data[19] ^= 1),
        ("terms version", code(1158), |t| t.ix.data[21] ^= 1),
        ("config", code(1167), |t| t.world.patch(config_key(), |a| a.data[0] ^= 1)),
        ("fee escrow of the curve", code(1168), |t| t.ix.accounts[7].pubkey = quote_of("bob")),
        ("release version", code(1157), |t| t.ix.data[29] ^= 2),
        ("shares without a reserve's holders", code(1171), |t| t.world.patch_u64(site_a().shares(0), 36, 0)),
        ("share account", code(1175), |t| t.ix.accounts[3].pubkey = quote_of("carol")),
        ("net amount", code(1173), |t| put(&mut t.ix.data, 1, &0u64.to_le_bytes())),
        ("minimum shares", code(1174), |t| put(&mut t.ix.data, 9, &u64::MAX.to_le_bytes())),
        ("reserve backing", code(1189), short_escrow),
    ]);
    let world = World::funded();
    let ix = ix_sell(&world, &site, "alice", 1_000_000_000, false);
    ladder(s, "SellV1", Attempt { world, ix }, &[
        ("account count", code(1152), one_account_more),
        ("seller signature", UNSIGNED, unsign),
        ("flags", code(1152), |t| t.ix.data[17] = 2),
        ("curve", code(1191), spoil_curve),
        ("phase", code(1176), freeze_curve),
        ("fee escrow of the curve", code(1168), |t| t.ix.accounts[7].pubkey = quote_of("bob")),
        ("shares", code(1177), |t| put(&mut t.ix.data, 1, &0u64.to_le_bytes())),
        ("quote account", code(1175), |t| t.ix.accounts[6].pubkey = shares_of("bob", site_a().shares(0))),
        ("zero output", code(1179), |t| put(&mut t.ix.data, 1, &1u64.to_le_bytes())),
        ("minimum output", code(1178), |t| put(&mut t.ix.data, 9, &u64::MAX.to_le_bytes())),
        ("reserve backing", code(1189), short_escrow),
    ]);
    ladder(s, "Reopen", Attempt { world: World::full(), ix: ix_reopen(&site) }, &[
        ("account count", code(1152), one_account_more),
        ("curve", code(1191), spoil_curve),
        ("phase", code(1180), |t| curve_field(t, |d| d[crv::PHASE] = OPEN)),
        ("delay", code(1181), |_| ()),
    ]);
    let world = World::funded();
    ladder(s, "SweepV1", Attempt { world, ix: ix_sweep(&site) }, &[
        ("account count", code(1152), one_account_more),
        ("curve", code(1191), spoil_curve),
        ("phase", code(1162), |t| curve_field(t, |d| d[crv::PHASE] = HANDOVER)),
        ("treasury", code(1164), |t| t.ix.accounts[4].pubkey = quote_of("carol")),
        ("escrow of the curve", code(1168), |t| t.ix.accounts[1].pubkey = quote_of("bob")),
        ("rent destination", code(1163), |t| t.ix.accounts[6].pubkey = wallet("stranger").pubkey()),
        ("reserve backing", code(1189), short_escrow),
    ]);
    let world = ownerless();
    ladder(s, "RecoveryResetV1", Attempt { world: world.clone(), ix: ix_recovery(&world, &site) }, &[
        ("account count", code(1152), one_account_more),
        ("curve", code(1191), spoil_curve),
        ("phase", code(1182), freeze_curve),
        ("escrow of the curve", code(1168), |t| t.ix.accounts[2].pubkey = quote_of("bob")),
        ("no holders", code(1193), |t| t.world.patch_u64(site_a().shares(0), 36, 1)),
        ("reserve backing", code(1189), short_escrow),
    ]);
    handover_order(s);
    finalize_order(s);
}

struct Attempted { world: World, g: Graduation, tail: Option<Vec<Instruction>> }
type GraduationFault = (&'static str, Expect, fn(&mut Attempted));

fn graduation_ladder(s: &mut Suite, name: &str, mut at: Attempted, faults: &[GraduationFault]) {
    let keys = [opener()];
    for (i, (fault, expect, apply)) in faults.iter().enumerate().rev() {
        apply(&mut at);
        let later = faults.len() - 1 - i;
        let mut ixs = vec![compute_limit(1_400_000), at.g.wrapper_ix()];
        ixs.extend(at.tail.clone().unwrap_or_else(|| vec![at.g.finalize.clone()]));
        s.case(&mut at.world.clone(), &format!("order of {name}, check {}: {fault}", i + 1), &format!("A graduation is refused: {fault}"), &ixs, &[&keys[0]], expect.clone(),
            &format!("{fault}; {later} later checks would fail too"));
    }
}
fn head_release(t: &mut Attempted, at: usize, value: u8) { t.world.patch(release_key(1), |a| a.data[at] = value); }

fn handover_order(s: &mut Suite) {
    let (world, g) = prepared();
    graduation_ladder(s, "HandoverV1", Attempted { world, g, tail: None }, &[
        ("quote mint", code(1152), |t| t.g.wrapper.accounts[9].pubkey = named("no quote mint")),
        ("curve", code(1191), |t| t.world.patch(site_a().key, |a| a.data[0] ^= 1)),
        ("fee escrow of the curve", code(1168), |t| t.g.wrapper.accounts[5].pubkey = quote_of("bob")),
        ("phase", code(1118), |t| t.world.patch(site_a().key, |a| a.data[crv::PHASE] = GRADUATED)),
        ("config", code(1100), |t| t.world.patch(config_key(), |a| a.data[0] ^= 1)),
        ("release", code(1101), |t| head_release(t, 0, 0)),
        ("bound release", code(1102), |t| t.world.patch(site_a().key, |a| a.data[crv::RELEASE] ^= 1)),
        ("bound version", code(1103), |t| t.g.wrapper.data[1] = 9),
        ("release sequence", code(1104), |t| head_release(t, rel::SEQUENCE, 7)),
        ("handover interface", code(1105), |t| head_release(t, rel::HANDOVER_IFACE, 2)),
        ("verifier interface", code(1106), |t| head_release(t, rel::VERIFIER_IFACE, 2)),
        ("release quote mint", code(1108), |t| head_release(t, rel::QUOTE_MINT, 9)),
        ("pool address", code(1109), |t| t.g = t.g.clone().other_pool_bump()),
        ("pool signature", code(1110), |t| t.g = t.g.clone().flags(fault::UNSIGNED_POOL)),
        ("reserve receiver", code(1111), |t| { let k = t.g.reserve_receiver; t.world.patch_u64(k, 64, 1); }),
        ("buffer receiver", code(1112), |t| { let k = t.g.buffer_receiver; t.world.patch_u64(k, 64, 1); }),
        ("instructions sysvar", code(1116), |t| t.g.wrapper.accounts[11].pubkey = named("no sysvar")),
        ("next instruction", code(1113), |t| t.tail = Some(vec![unrelated(), t.g.finalize.clone(), unrelated()])),
        ("last instruction", code(1115), |t| t.tail = Some(vec![t.g.finalize.clone(), unrelated()])),
        ("vault", code(1120), |t| t.g.wrapper.accounts[12].pubkey = named("no vault")),
        ("preState", code(1119), |t| t.g.wrapper.accounts[14].pubkey = named("no preState")),
        ("evidence", code(1121), |t| { let k = t.g.evidence; t.world.patch(k, |a| a.owner = third_party()); }),
        ("evidence time", code(1126), |t| { let k = t.g.evidence; t.world.patch_u64(k, TIME_OFFSET, 0); }),
        ("evidence slot", code(1128), |t| { let k = t.g.evidence; t.world.patch_u64(k, SLOT_OFFSET, 0); }),
        ("reserve backing", code(1136), |t| t.world.patch_u64(site_a().escrow(), 64, 1)),
        ("held fees", code(1137), |t| t.world.patch_u64(site_a().key, crv::FEE_HELD, 1)),
    ]);
}

fn finalize_order(s: &mut Suite) {
    let mut world = World::full();
    let g = world.graduation().prepared(&mut world);
    let shares = world.share_account("bob", site_a().shares(0));
    let mut g = g.extras(vec![w(shares)]);
    put(&mut g.finalize.data, 1, &0u64.to_le_bytes());
    fn wrapper_fault(t: &mut Attempted, flag: u16) { t.g = t.g.clone().flags(flag); }
    graduation_ladder(s, "FinalizeHandoverV1", Attempted { world, g, tail: None }, &[
        ("mint slot writable", code(1152), |t| t.g.finalize.accounts[11].is_writable = false),
        ("payer signature", UNSIGNED, |t| t.g.finalize.accounts[13] = w(wallet("stranger").pubkey())),
        ("system program", code(1152), |t| t.g.finalize.accounts[14].pubkey = named("no system program")),
        ("instructions sysvar", code(1116), |t| t.g.finalize.accounts[8].pubkey = named("no sysvar")),
        ("bound release", code(1142), |t| t.g.finalize.accounts[2].pubkey = named("no release")),
        ("config", code(1100), |t| t.g.finalize.accounts[1].pubkey = named("no config")),
        ("pool", code(1151), |t| t.g.finalize.accounts[15].pubkey = named("no pool")),
        ("reserve receiver", code(1166), |t| t.g.finalize.accounts[7].pubkey = named("no receiver")),
        ("vault", code(1120), |t| t.g.finalize.accounts[6].pubkey = named("no vault")),
        ("preState", code(1119), |t| t.g.finalize.accounts[16].pubkey = named("no preState")),
        ("share mint", code(1168), |t| t.g.finalize.accounts[4].pubkey = named("no share mint")),
        ("evidence", code(1154), |t| t.g.finalize.accounts[3].pubkey = named("no evidence")),
        ("share supply", code(1144), |t| wrapper_fault(t, fault::MINT_SHARE)),
        ("share authority", code(1145), |t| wrapper_fault(t, fault::MOVE_AUTHORITY)),
        ("freeze authority", code(1146), |t| t.world.patch(site_a().shares(0), |a| a.data[46] = 1)),
        ("reserve escrow", code(1147), |t| wrapper_fault(t, fault::DONATE_ESCROW)),
        ("vault growth", code(1148), |t| wrapper_fault(t, fault::SHORT_DEPOSIT)),
        ("receiver closed", code(1149), |t| wrapper_fault(t, fault::KEEP_RECEIVER)),
        ("Verifier program", code(1143), |t| t.g.finalize.accounts[9].pubkey = named("no Verifier")),
        ("Register program", code(1150), |t| t.g.finalize.accounts[10].pubkey = named("no Register")),
        ("Verifier", Expect::Code("Verifier", 1377), |t| { let g = t.g.clone(); t.world.expect_graduation(&g, 1377); }),
        ("Register", Expect::Code("Register", UNFUNDED_BY_REGISTER), |_| ()),
    ]);
}
