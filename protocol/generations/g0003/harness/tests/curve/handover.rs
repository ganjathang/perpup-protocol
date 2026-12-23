// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// HandoverV1 and FinalizeHandoverV1 (sections 7.8 and 7.9) with the real Register. Wrapper and
// Verifier are test programs: the cases prove the Curve's own checks and the calls it makes, not
// that a market is correct.

/// The state every refusal of the handover starts from: a full curve whose receivers exist, so that
/// nothing runs before HandoverV1.
fn prepared() -> (World, Graduation) {
    let mut world = World::full();
    let g = world.graduation().prepared(&mut world);
    (world, g)
}

fn handover_cases(s: &mut Suite) {
    s.group = "CRV-GRADUATE";
    let site = site_a();
    let (base, g) = prepared();

    // Accounts, in the order of HandoverV1. The test Wrapper passes on what it receives.
    s.graduation_code(&base, "handover: another quote mint", &g.clone().wrapper_account(9, named("mint B")), 1152, "account 9 is not the quote mint");
    s.graduation_code(&base, "handover: another token program", &g.clone().wrapper_account(10, third_party()), 1152, "account 10 is not the classic Token program");
    for (position, name) in [(0, "curve"), (4, "reserve escrow"), (5, "fee escrow"), (6, "share mint"), (7, "reserve receiver"), (8, "buffer receiver")] {
        let mut g = g.clone();
        g.wrapper.accounts[position].is_writable = false;
        // Privileges of one transaction are merged, so the curve is read-only in both instructions.
        if position == 0 { g.finalize.accounts[0].is_writable = false; }
        s.graduation_code(&base, &format!("handover: {name} is not writable"), &g, 1152, &format!("the {name} must be writable"));
    }
    let mut world = base.clone();
    let copy = world.copy_of(site.key);
    s.graduation_code(&world, "handover: copied curve", &g.clone().wrapper_account(0, copy), 1191, "the curve is a third party's copy");
    world.run(|w| step_open_at(w, &site_b()));
    s.graduation_code(&world, "handover: curve of another mint", &g.clone().wrapper_account(0, site_b().key), 1168, "the tokens belong to another curve");
    for (position, name, k) in [(4, "reserve escrow", site_b().escrow()), (5, "fee escrow", site_b().fee_escrow()), (6, "share mint", site_b().shares(0))] {
        s.graduation_code(&world, &format!("handover: {name} of another curve"), &g.clone().wrapper_account(position, k), 1168, &format!("the {name} is not the one stored in the curve"));
    }
    // Phase and reserve.
    let mut open = World::funded();
    let early = open.graduation();
    s.graduation_code(&open, "handover: curve below its target", &early, 1118, "the reserve is below the target");
    let mut reopened = World::full();
    reopened.wait(600);
    reopened.run(|w| step_reopen(w, &site));
    let mut sold = reopened.clone();
    sold.run(|w| step_sell(w, &site, "alice", 1_000_000, false));
    let after_sale = sold.graduation();
    s.graduation_code(&sold, "handover: reopened curve after a sale", &after_sale, 1118, "the reserve fell below the target");
    let mut again = World::graduated();
    let second = again.graduation().flags(fault::SKIP_CREATION);
    s.graduation_code(&again, "handover: second graduation", &second, 1118, "the curve graduated");
    // Config and release.
    let mut world = base.clone();
    let (config, release) = (world.copy_of(config_key()), world.copy_of(release_key(1)));
    s.graduation_code(&world, "handover: copied config", &g.clone().wrapper_account(1, config), 1100, "the config is a third party's copy");
    s.graduation_code(&world, "handover: copied release", &g.clone().wrapper_account(2, release), 1101, "the release is a third party's copy");
    s.graduation_code(&world, "handover: config as release", &g.clone().wrapper_account(2, slot_key(site.mint)), 1101, "account 2 is a Register account of another type");
    let mut world = base.clone();
    let next = world.release(next_wrapper());
    let mut newer = g.clone().wrapper_account(2, next);
    put(&mut newer.wrapper.data, 1, &2u64.to_le_bytes());
    s.graduation_code(&world, "handover: a release activated after the purchases", &newer, 1102, "the curve is bound to the release its holders bought into");
    let mut version = g.clone();
    put(&mut version.wrapper.data, 1, &2u64.to_le_bytes());
    s.graduation_code(&world, "handover: version of the head for the bound release", &version, 1103, "the transaction names the head's version, not the bound one");
    let mut unbound = base.clone();
    unbound.patch(site.key, |a| put(&mut a.data, crv::RELEASE, ZERO.as_ref()));
    s.graduation_code(&unbound, "handover: curve without a bound release", &g, 1102, "no release is stored in the curve");
    for (name, at, value, code) in [("sequence", rel::SEQUENCE, 7, 1104), ("handover interface", rel::HANDOVER_IFACE, 2, 1105), ("verifier interface", rel::VERIFIER_IFACE, 2, 1106), ("quote mint", rel::QUOTE_MINT, 9, 1108)] {
        let mut world = base.clone();
        world.patch(release_key(1), |a| a.data[at] = value);
        s.graduation_code(&world, &format!("handover: another {name} in the release"), &g, code, &format!("the release's {name} is not the expected one"));
    }
    // Pool.
    s.graduation_code(&base, "handover: wrong pool bump", &g.clone().other_pool_bump().flags(fault::UNSIGNED_POOL), 1109, "the bump gives another address");
    s.graduation_code(&base, "handover: pool did not sign", &g.clone().flags(fault::UNSIGNED_POOL), 1110, "the pool must sign");
    // Receivers.
    for (position, name, receiver, code) in [(7, "reserve receiver", g.reserve_receiver, 1111), (8, "buffer receiver", g.buffer_receiver, 1112)] {
        let mut world = base.clone();
        world.run(|w| step_donation(w, "carol", receiver, 1));
        s.graduation_code(&world, &format!("handover: {name} holds a token"), &g, code, &format!("the {name} is not empty"));
        let mut world = base.clone();
        for (what, change) in [("of another owner", 0), ("of another mint", 1), ("that is frozen", 2), ("with a delegate", 3), ("with a close authority", 4)] {
            let k = named(&format!("{name} {what}"));
            let mut d = token_bytes(if change == 1 { named("mint B") } else { quote() }, if change == 0 { wallet("carol").pubkey() } else { g.pool }, 0);
            match change { 2 => d[108] = 2, 3 => { d[72] = 1; put(&mut d, 76, named("delegate").as_ref()); } 4 => { d[129] = 1; put(&mut d, 133, named("closer").as_ref()); } _ => () }
            world.seed(k, d);
            s.graduation_code(&world, &format!("handover: {name} {what}"), &g.clone().wrapper_account(position, k), code, &format!("the {name} is an account {what}"));
        }
        let copy = world.copy_of(receiver);
        s.graduation_code(&world, &format!("handover: copied {name}"), &g.clone().wrapper_account(position, copy), code, &format!("the {name} is not a classic token account"));
    }
    transaction_shape_cases(s, &base, &g);
    evidence_cases(s, &base, &g);
    s.group = "CRV-GRADUATE";
    for (position, name, code) in [(12, "vault", 1120), (14, "preState", 1119)] {
        s.graduation_code(&base, &format!("handover: another {name}"), &g.clone().wrapper_account(position, quote_of("alice")), code, &format!("account {position} is not the release's {name}"));
    }
    let c = base.curve(&site);
    let mut world = base.clone();
    world.patch_u64(site.escrow(), 64, c.u(crv::RESERVE) - 1);
    s.graduation_code(&world, "handover: reserve escrow short by one atom", &g, 1136, "the escrow holds less than the reserve");
    let mut world = base.clone();
    world.patch_u64(site.key, crv::FEE_HELD, c.buffer_due() - 1);
    s.graduation_code(&world, "handover: fees one atom below the buffer", &g, 1137, "the held fees do not cover the buffer contribution");
    let mut world = base.clone();
    world.patch_u64(site.key, crv::FEE_HELD, c.buffer_due());
    world.patch_u64(site.key, crv::FEE_ACCRUED, c.buffer_due());
    s.graduates(&mut world, "handover: fees equal the buffer", "The held fees may be exactly the buffer contribution", &g).metric("bufferAtoms", c.buffer_due());

    let mut world = World::full();
    let fresh = world.graduation();
    s.graduates(&mut world, "graduation: frozen curve", "Reserve and buffer contribution reach the vault exactly, the pool gets the share authority, and the Register commits the market", &fresh)
        .check(world.tokens(key(ids::VAULT)) == 7_000_001 + TARGET + TARGET * 80 / 10_000, "the vault grew by reserve plus buffer contribution");
    let expected = (world.curve(&site).u(crv::PAID_FEES), world.supply(site.shares(0)));
    s.sequence("graduation: holders keep their shares", "The handover changes neither the supply nor any balance of a holder", |t| {
        let held: u64 = ["alice", "bob", "carol"].iter().map(|u| world.tokens(shares_of(u, site.shares(0)))).sum();
        t.check(held == expected.1, "the holders' balances add up to the supply");
        t.check(expected.0 == 0, "no fee was paid to anybody by the graduation");
    });
    let fresh = reopened.graduation();
    s.graduates(&mut reopened, "graduation: reopened curve that is full", "A reopened curve graduates as long as it is full", &fresh);
}

/// What HandoverV1 reads from the instructions sysvar (1113, 1115, 1116).
fn transaction_shape_cases(s: &mut Suite, base: &World, g: &Graduation) {
    s.group = "CRV-INTROSPECTION";
    let opener = opener();
    let signers = [&opener];
    let finalize = |change: &dyn Fn(&mut Instruction)| { let mut ix = g.finalize.clone(); change(&mut ix); ix };
    let mut world = base.clone();
    world.run(|w| step_open_at(w, &site_b()));
    let mut run = |name: &str, tail: Vec<Instruction>, code: u32, condition: &str| {
        let mut ixs = vec![compute_limit(1_400_000), g.wrapper.clone()];
        ixs.extend(tail);
        s.case(&mut world.clone(), name, &format!("A graduation is refused: {condition}"), &ixs, &signers, Expect::Code("Curve", code), condition);
    };
    run("introspection: nothing follows", vec![], 1113, "no instruction follows the Wrapper's");
    run("introspection: another program follows", vec![unrelated(), g.finalize.clone()], 1113, "the next instruction is not the Curve's");
    run("introspection: another Curve instruction follows", vec![ix_reopen(&g.site)], 1113, "the next instruction is not FinalizeHandoverV1");
    run("introspection: finalisation of another curve follows", vec![finalize(&|ix| ix.accounts[0].pubkey = site_b().key)], 1113, "the next instruction finalises another curve");
    run("introspection: the next instruction has no accounts", vec![finalize(&|ix| ix.accounts.clear())], 1113, "the next instruction names no curve");
    run("introspection: the next instruction has no data", vec![finalize(&|ix| ix.data.clear())], 1113, "the next instruction has no opcode");
    run("introspection: something follows the finalisation", vec![g.finalize.clone(), unrelated()], 1115, "FinalizeHandoverV1 is not the last instruction");
    s.graduation_code(base, "introspection: another sysvar account in the handover", &g.clone().wrapper_account(11, named("no sysvar")), 1116, "account 11 is not the instructions sysvar");
    s.graduation_code(base, "introspection: another sysvar account in the finalisation", &g.clone().finalize_account(8, named("no sysvar")), 1116, "account 8 is not the instructions sysvar");
    s.code(base, "introspection: finalisation alone", g.finalize.clone(), &signers, 1117, "no handover happened");
    let nested = g.clone().flags(fault::NESTED_FINALIZE).extras(vec![r(verifier()), r(register()), w(slot_key(g.site.mint)), w(g.site.record().0)]);
    s.graduation_code(base, "introspection: finalisation through a call", &nested, 1114, "FinalizeHandoverV1 runs inside another program");
    // Handover is refused in a transaction that could reach this, so the phase is written directly.
    let mut world = base.clone();
    world.patch(g.site.key, |a| a.data[crv::PHASE] = HANDOVER);
    s.case(&mut world, "introspection: finalisation is not last", "FinalizeHandoverV1 is refused by its own check as well", &[g.finalize.clone(), unrelated()], &signers,
        Expect::Code("Curve", 1115), "an instruction follows FinalizeHandoverV1");
}

/// Owner, size and age of the evidence, with the clock rule at and beyond every edge.
fn evidence_cases(s: &mut Suite, base: &World, g: &Graduation) {
    s.group = "CRV-EVIDENCE";
    let (slot, now) = base.now();
    let with = |k: Address| g.clone().wrapper_account(13, k).finalize_account(3, k);
    let mut world = base.clone();
    let copy = world.copy_of(g.evidence);
    s.graduation_code(&world, "evidence: third-party copy", &with(copy), 1121, "the evidence is not owned by the release's feed program");
    for (size, what) in [(EVIDENCE_SIZE - 1, "one byte short"), (EVIDENCE_SIZE, "exactly the minimum size"), (EVIDENCE_SIZE + 96, "longer than the minimum")] {
        let k = named(&format!("evidence of {size} bytes"));
        let mut world = base.clone();
        world.evidence(k, size, now, slot);
        let mut g = with(k);
        g.evidence = k;
        world.expect_graduation(&g, 0);
        if size < EVIDENCE_SIZE {
            s.graduation_code(&world, &format!("evidence: {what}"), &g, 1121, "the evidence is shorter than the release declares");
        } else {
            s.graduates(&mut world, &format!("evidence: {what}"), "The commitment covers the whole account", &g);
        }
    }
    // -30 <= now - t <= 60 and 0 <= slot - s <= the age limit.
    for (time, seen, code, what) in [
        (now + 30, slot, 0, "30 seconds ahead"), (now + 31, slot, 1126, "31 seconds ahead"), (now - 60, slot, 0, "60 seconds old"), (now - 61, slot, 1126, "61 seconds old"),
        (i64::MIN, slot, 1126, "smallest time"), (i64::MAX, slot, 1126, "largest time"), (0, slot, 1126, "time zero"), (-1, slot, 1126, "time before 1970"),
        (now, slot - EVIDENCE_AGE_SLOTS, 0, "at the slot limit"), (now, slot - EVIDENCE_AGE_SLOTS - 1, 1128, "one slot too old"), (now, slot + 1, 1128, "one slot ahead"), (now, 0, 1128, "slot zero"), (now, u64::MAX, 1128, "largest slot"),
        (now + 30, slot - EVIDENCE_AGE_SLOTS, 0, "youngest time with the oldest slot"), (now - 60, slot, 0, "oldest time with the youngest slot"),
    ] {
        let mut world = base.clone();
        world.must(&[ix_feed_write(g.evidence, TIME_OFFSET, time as u64), ix_feed_write(g.evidence, SLOT_OFFSET, seen)], &[]);
        if code == 0 {
            s.graduates(&mut world, &format!("evidence: {what}"), "An age inside the bounds is accepted", g);
        } else {
            s.graduation_code(&world, &format!("evidence: {what}"), g, code, "the age is outside the bounds");
        }
    }
    let mut touched = g.clone().flags(fault::TOUCH_EVIDENCE).extras(vec![r(feed())]);
    touched.wrapper.accounts[13].is_writable = true;
    s.graduation_code(base, "evidence: changed between handover and finalisation", &touched, 1154, "one byte of the evidence changed after the handover");
    let mut world = base.clone();
    let k = named("second evidence");
    world.evidence(k, EVIDENCE_SIZE, now, slot);
    s.graduation_code(&world, "evidence: another account at the finalisation", &g.clone().finalize_account(3, k), 1154, "the same content at another address is other evidence");
}

fn finalize_cases(s: &mut Suite) {
    s.group = "CRV-FINALIZE";
    let site = site_a();
    let (base, g) = prepared();
    let mut world = base.clone();
    let copy = world.copy_of(release_key(1));
    let config = world.copy_of(config_key());
    s.graduation_code(&world, "finalize: another release", &g.clone().finalize_account(2, copy), 1142, "account 2 is not the bound release");
    s.graduation_code(&world, "finalize: copied config", &g.clone().finalize_account(1, config), 1100, "the config is a third party's copy");
    let mut world = base.clone();
    let next = world.propose(next_wrapper());
    let mut changed = g.clone().flags(fault::ACTIVATE).extras(vec![rs(operator().pubkey()), w(next), r(register())]).signed_by(operator());
    changed.wrapper.accounts[1].is_writable = true;
    s.case(&mut world, "finalize: new head since the handover", "An activation between handover and finalisation does not touch a bound curve", &changed.ixs(), &[&operator(), &opener()], Expect::Ok, "")
        .check(world.head() == next && world.curve(&site).key(crv::RELEASE) == release_key(1) && world.curve(&site).phase() == GRADUATED, "the head is release 2 and the curve went to release 1");
    for (position, name, code) in [(15, "pool", 1151), (7, "reserve receiver", 1166), (6, "vault", 1120), (16, "preState", 1119), (4, "share mint", 1168), (5, "reserve escrow", 1168), (9, "Verifier", 1143), (10, "Register", 1150)] {
        s.graduation_code(&base, &format!("finalize: another {name}"), &g.clone().finalize_account(position, named("another account")), code, &format!("account {position} is not the {name} of this graduation"));
    }
    s.graduation_code(&base, "finalize: another system program", &g.clone().finalize_account(14, named("another account")), 1152, "account 14 is not the system program");
    let mut world = base.clone();
    let copy = world.copy_of(site.key);
    // HandoverV1 already demands this curve, so the finalisation runs alone here.
    s.code(&world, "finalize: copied curve", edited(&g.finalize, |_, a| a[0].pubkey = copy), &[&opener()], 1191, "the curve is a third party's copy");
    // Faults of the Wrapper after the handover.
    let mut world = base.clone();
    let extra = world.share_account("bob", site.shares(0));
    s.graduation_code(&world, "finalize: one more share", &g.clone().flags(fault::MINT_SHARE).extras(vec![w(extra)]), 1144, "the Wrapper minted a share after the handover");
    s.graduation_code(&base, "finalize: share authority given away", &g.clone().flags(fault::MOVE_AUTHORITY), 1145, "the pool is no longer the mint authority");
    s.graduation_code(&base, "finalize: tokens sent back to the escrow", &g.clone().flags(fault::DONATE_ESCROW), 1147, "the reserve escrow changed after the handover");
    s.graduation_code(&base, "finalize: deposit one atom short", &g.clone().flags(fault::SHORT_DEPOSIT), 1148, "the vault grew by one atom less");
    s.graduation_code(&base, "finalize: reserve receiver still exists", &g.clone().flags(fault::KEEP_RECEIVER), 1149, "the reserve receiver was not closed");
    let mut world = base.clone();
    world.patch(site.shares(0), |a| { a.data[46] = 1; put(&mut a.data, 50, wallet("carol").pubkey().as_ref()); });
    s.graduation_code(&world, "finalize: share mint with a freeze authority", &g, 1146, "somebody could freeze shares");
    let mut world = base.clone();
    world.run(|w| step_donation(w, "carol", key(ids::VAULT), 3));
    s.graduates(&mut world, "finalize: donation to the vault beforehand", "Only the growth since the handover counts", &g);

    // The release tail.
    s.group = "CRV-TAIL";
    for keep in [17, 18] {
        let mut short = g.clone();
        short.finalize.accounts.truncate(keep);
        s.graduation_code(&base, &format!("tail: {} accounts", keep - 17), &short, 1192, "the release tail has fewer than two accounts");
    }
    for more in 0..=14usize {
        let mut world = World::full();
        let g = world.graduation_with(more, (0..more as u8).collect(), wrapper());
        s.graduates(&mut world, &format!("tail: {} accounts", more + 2), "The Verifier gets every tail account in order, read-only and unsigned", &g);
    }
    // Release R1: nine tail accounts and the ten bumps after pool and reserve receiver (9.1), for the
    // second epoch of a mint.
    let mut world = World::graduated();
    let first = site_a();
    world.must(&[ix_mark_resolved(&first, world.head(), named("market"), first.pool_under(wrapper()).0)], &[]);
    let second = Site::new("mint A", 1);
    world.run(|w| step_open_at(w, &second));
    world.run(|w| step_buy(w, &second, "carol", 2 * TARGET));
    let r1 = world.graduation_of(second, 0x0123_4567_89ab_cdef, 7, vec![255, 254, 253, 252, 251, 250, 249, 248, 247, 246], wrapper());
    let row = s.graduates(&mut world, "tail: shape of release R1 in the second epoch", "Nine accounts, ten bumps, an eight-byte unit id and epoch 1 reach Verifier and Register complete and in order", &r1);
    row.check(r1.finalize.accounts.len() == 26 && r1.finalize.data.len() == 28, "26 accounts and 28 data bytes, as in section 10.1");
    let record = world.data(second.record().0);
    let word = world.data(second.key)[crv::EPOCH..crv::EPOCH + 2].to_vec();
    s.rows.last_mut().unwrap().check(record[10..12] == [1, 0] && word == [1, 0], "record and curve carry epoch 1");
    let mut wrong = World::full();
    let mut other = wrong.graduation_of(first, 0x0123_4567_89ab_cdef, 7, vec![255, 254, 253, 252, 251, 250, 249, 248, 247, 246], wrapper());
    other.finalize.data[16] ^= 1;
    s.graduation(&wrong, "tail: shape of release R1, highest byte of the unit id changed", &other, Expect::Code("Verifier", 1328), "the digest covers every byte of the unit id");
    let mut world = World::full();
    let many = world.graduation_with(15, vec![], wrapper());
    s.graduation_code(&world, "tail: 17 accounts", &many, 1152, "this Curve passes on at most 16 tail accounts");
    let mut world = World::full();
    let long = world.graduation_with(0, (0..255).map(|i| i as u8).collect(), wrapper()).prepared(&mut world);
    s.graduates(&mut world, "tail: 255 data bytes", "The largest tail data reaches the Verifier unchanged", &long);
    for (name, change) in [("more data than stated", 1i32), ("less data than stated", -1)] {
        let mut g = g.clone();
        if change > 0 { g.finalize.data.push(0); } else { g.finalize.data.pop(); }
        s.graduation_code(&base, &format!("tail: {name}"), &g, 1152, "the length of the tail differs from its length byte");
    }
    // Tail accounts may repeat accounts of the prefix and each other, with every privilege removed.
    let mut world = base.clone();
    let mut repeated = g.clone();
    let a = &mut repeated.finalize.accounts;
    a.extend([w(site.key), ws(opener().pubkey()), r(a[17].pubkey), r(verifier())]);
    world.expect_graduation(&repeated, 0);
    s.graduates(&mut world, "tail: repeated accounts", "Curve, payer and market may stand in the tail again; the Verifier sees them read-only and unsigned", &repeated);

    // What the called programs refuse arrives unchanged.
    s.group = "CRV-CALLS";
    let mut world = base.clone();
    world.expect_graduation(&g, 1377);
    s.graduation(&world, "calls: refusal of the Verifier", &g, Expect::Code("Verifier", 1377), "the Verifier refuses, and its error arrives unchanged");
    let mut other = g.clone();
    other.finalize.data[9] ^= 1;
    s.graduation(&base, "calls: another unit id", &other, Expect::Code("Verifier", 1328), "the test Verifier sees the unit id of the instruction");
    let mut swapped = g.clone();
    swapped.finalize.accounts.swap(17, 19);
    s.graduation(&base, "calls: tail accounts exchanged", &swapped, Expect::Code("Verifier", 1328), "the test Verifier sees the order of the tail accounts");
    s.graduation(&base, "calls: another mint slot", &g.clone().finalize_account(11, named("another account")), Expect::Code("Register", 1252), "the Register refuses a wrong mint slot");
    s.graduation(&base, "calls: another market record", &g.clone().finalize_account(12, named("another account")), Expect::Code("Register", 1221), "the Register refuses a wrong record address");
    let mut unsigned = g.clone();
    unsigned.finalize.accounts[13] = w(wallet("stranger").pubkey());
    s.graduation(&base, "finalize: payer did not sign", &unsigned, UNSIGNED, "the payer must sign");
    let mut readonly = g.clone().signed_by(wallet("stranger"));
    readonly.finalize.accounts[13] = rs(wallet("stranger").pubkey());
    s.graduation_code(&base, "finalize: payer is not writable", &readonly, 1152, "the payer must be writable");
    for (position, name) in [(11, "mint slot"), (12, "market record")] {
        let mut g = g.clone();
        g.finalize.accounts[position].is_writable = false;
        s.graduation_code(&base, &format!("finalize: {name} is not writable"), &g, 1152, &format!("the {name} must be writable"));
    }
    // A graduation that somebody signed before another one happened cannot run a second time.
    let mut world = base.clone();
    let opener = opener();
    world.must(&g.ixs(), &[&opener]);
    s.graduation_code(&world, "graduation: sent again", &g, 1118, "the curve graduated already");
}
