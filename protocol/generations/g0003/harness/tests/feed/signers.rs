// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Two of three publishers (sections 8.2 and 8.3): every round needs the same report of two of them.

/// Verification and observation of one message, signed by the publisher with this bit.
fn signed_by(bit: u8, world: &World, m: &[u8]) -> [Instruction; 2] {
    [ix_ed25519(&publisher_of(bit), m), ix_observe(threshold_feed(), record_named(bit, m), world.rent(192))]
}
fn record_named(bit: u8, m: &[u8]) -> Address {
    let mint = Address::new_from_array(m[80..112].try_into().unwrap());
    record_by(bit, threshold_feed(), mint, u16::from_le_bytes([m[176], m[177]]), m[112..144].try_into().unwrap()).0
}
fn report(r: &Round) -> [Vec<u8>; 2] { [0, 1].map(|i| r.message(threshold_feed(), i)) }
fn pair_of(bits: [u8; 4], reports: [&[Vec<u8>; 2]; 2], third: Address) -> Instruction {
    let record = |at: usize| readonly(record_named(bits[at], &reports[at / 2][at % 2]));
    let mint = Address::new_from_array(reports[0][0][80..112].try_into().unwrap());
    let accounts = vec![writable(ref_key(threshold_feed(), mint).0), record(0), record(1), readonly(third), readonly(SYSTEM), record(2), record(3)];
    Instruction { program_id: threshold_feed(), accounts, data: vec![1] }
}
/// Both reports of a round by two publishers.
fn ix_joint(r: &Round, a: u8, b: u8) -> Instruction {
    let m = report(r);
    pair_of([a, a, b, b], [&m, &m], if r.flags & 1 == 1 { ref_key(threshold_feed(), wsol()).0 } else { SYSTEM })
}

impl World {
    fn threshold() -> Self {
        let mut world = Self::new();
        for mint in [token(), wsol()] { world.init(threshold_feed(), mint); }
        world
    }
    #[track_caller]
    fn report(&mut self, bit: u8, messages: &[Vec<u8>; 2]) -> &mut Self {
        for m in messages {
            let ixs = signed_by(bit, self, m);
            self.must(&ixs);
        }
        self
    }
    #[track_caller]
    fn reported(mut self, r: &Round, bits: &[u8]) -> Self {
        for bit in bits { self.report(*bit, &report(r)); }
        self
    }
}

fn signer_cases(s: &mut Suite) {
    s.group = "FEED-SIGNERS";
    let base = World::threshold();
    let r = direct();
    signer_record_cases(s, &base, &r);
    let all = base.clone().reported(&r, &[1, 2, 4]);
    let stored = |r: &Round, now: i64| MintRefV1::holding(threshold_feed(), token(), Accepted::flat(r, slot_at(now)), Some(-1));
    for (a, b) in [(1, 2), (2, 1), (1, 4), (4, 1), (2, 4), (4, 2)] {
        s.stores(&mut all.clone(), &format!("signers: publishers {a} and {b}"), "Any two of the three publishers accept the round they both signed, in either order", ix_joint(&r, a, b), &stored(&r, NOW));
    }
    quorum_cases(s, &all, &r);
    report_cases(s, &base, &r);
    joint_time_cases(s, &base, &r);

    let mut done = all.clone();
    done.must(&[ix_joint(&r, 1, 2)]);
    done.at(NOW + 5);
    s.stores(&mut done, "signers: the same round by another pair", "The digest names the round and not its signers, so a repetition changes nothing", ix_joint(&r, 2, 4), &stored(&r, NOW));

    s.sequence("signers: one publisher alone cannot arm, confirm or move the price", "Every row of the table needs two publishers, the arming and the confirmation included", |t| {
        let mut world = all.clone();
        t.send(&mut world, "the first round", ix_joint(&r, 1, 2), 0);
        let jump = Round::flat(token(), -2, PRICE * 2, NOW + 60);
        world.at(NOW + 62).report(4, &report(&jump));
        let m = report(&jump);
        t.send(&mut world, "a jump signed by one key", pair_of([4; 4], [&m, &m], SYSTEM), 1001);
        t.stored(&world, "after one key", threshold_feed(), &stored(&r, NOW));
        world.report(2, &report(&jump));
        t.send(&mut world, "the jump signed by two keys", ix_joint(&jump, 2, 4), 0);
        let armed = stored(&r, NOW).armed(Arming::of(&jump, NOW + 62, r.obs_time));
        t.stored(&world, "armed", threshold_feed(), &armed);
        let later = Round::flat(token(), -2, PRICE * 2, NOW + 361);
        world.at(NOW + 363).report(4, &report(&later));
        let mixed = pair_of([4, 4, 2, 2], [&report(&later), &report(&jump)], SYSTEM);
        t.send(&mut world, "a confirmation with the old report of the second key", mixed, 1042);
        world.report(1, &report(&later));
        t.send(&mut world, "a replacement by two keys", ix_joint(&later, 1, 4), 0);
        t.stored(&world, "replaced", threshold_feed(), &stored(&r, NOW).armed(Arming::of(&later, NOW + 62, r.obs_time).posted(slot_at(NOW + 363))));
        let last = Round::flat(token(), -2, PRICE * 2, NOW + 364);
        world.at(NOW + 366).report(1, &report(&last)).report(2, &report(&last));
        t.send(&mut world, "the confirmation by two keys", ix_joint(&last, 1, 2), 0);
        t.check(world.reference(threshold_feed(), token())[13] == 0, "the confirmed jump is the reference");
    });

    s.sequence("signers: a lost or hostile publisher cannot stop the other two", "Every publisher writes its own records only", |t| {
        let mut world = all.clone();
        t.send(&mut world, "the first round", ix_joint(&r, 1, 2), 0);
        world.at(NOW + 10);
        let hostile = Round::flat(token(), -2, PRICE * 2, NOW + 9);
        world.report(4, &report(&hostile));
        let honest = Round::flat(token(), -2, PRICE, NOW + 9);
        world.report(1, &report(&honest)).report(2, &report(&honest));
        t.send(&mut world, "the round of the other two", ix_joint(&honest, 1, 2), 0);
        t.stored(&world, "afterwards", threshold_feed(), &stored(&honest, NOW + 10));
    });

    two_hop_joint_case(s, &base);
    let row = s.stores(&mut all.clone(), "signers: compute of a direct round by two publishers", "Two reports cost four records instead of two", ix_joint(&r, 1, 2), &stored(&r, NOW));
    row.measured = true;
    let cu = row.out.own_cu;
    row.check(cu <= DEFAULT_COMPUTE, "the instruction needs no raised compute limit");
}

fn signer_record_cases(s: &mut Suite, world: &World, r: &Round) {
    let m = &report(r)[0];
    for bit in [1u8, 2, 4] {
        let (record, mut world) = (record_named(bit, m), world.clone());
        let bump = record_by(bit, threshold_feed(), token(), 1, &[1; 32]).1;
        let ixs = signed_by(bit, &world, m);
        s.case(&mut world, &format!("signers: record of publisher {bit}"), "Each publisher has its own record per venue, mint and pool, and the record names the signer", &ixs, &[], Expect::Ok, "")
            .wrote(&world, &[(record, record_bytes_by(bit, m, bump), "record")], &[keeper().pubkey()]);
    }
    let [_, observe] = signed_by(1, world, m);
    s.unobserved(world, "signers: a key that is no publisher", &[ix_ed25519(&stranger(), m), observe.clone()], 1004, "the signature is valid, but of none of the three keys");
    s.unobserved(world, "signers: into the record of another publisher", &[ix_ed25519(&publisher_of(2), m), observe], 1024, "publisher 2 signed and the record belongs to publisher 1");
    let one = Round::flat(token(), -2, PRICE, NOW - 2).message(feed(), 0);
    let mut ready = World::ready();
    ready.at(NOW);
    s.unobserved(&ready, "signers: the second key in a build with one", &[ix_ed25519(&publisher_of(2), &one), ix_observe(feed(), record_by(2, feed(), token(), 1, &[1; 32]).0, ready.rent(192))], 1004, "a build for one publisher knows no second key");
}

fn quorum_cases(s: &mut Suite, all: &World, r: &Round) {
    let m = report(r);
    let mut short = ix_joint(r, 1, 2);
    short.accounts.truncate(5);
    s.refusal(all, "signers: one report only", short, 1001, "the records of a second publisher are missing");
    s.refusal(all, "signers: the same report twice", pair_of([1; 4], [&m, &m], SYSTEM), 1001, "one account stands in two positions");
    s.refusal(all, "signers: two signers inside the first report", pair_of([1, 2, 4, 4], [&m, &m], SYSTEM), 1041, "the first report mixes two publishers");
    s.refusal(all, "signers: two signers inside the second report", pair_of([1, 1, 2, 4], [&m, &m], SYSTEM), 1041, "the second report mixes two publishers");
    s.refusal(all, "signers: crossed reports", pair_of([1, 2, 2, 1], [&m, &m], SYSTEM), 1041, "both reports mix the same two publishers");
    // Another pool gives the same publisher other accounts.
    let other = report(&r.clone().other_pools());
    let mut twice = all.clone();
    twice.report(1, &other);
    s.refusal(&twice, "signers: two reports of one publisher", pair_of([1; 4], [&m, &other], SYSTEM), 1041, "both reports come from publisher 1");
    let mut swapped = ix_joint(r, 1, 2);
    swapped.accounts.swap(5, 6);
    s.refusal(all, "signers: second report in another order", swapped, 1042, "account 5 has to repeat account 1");
}

fn report_cases(s: &mut Suite, base: &World, r: &Round) {
    let mut differs = |name: &str, condition: &str, other: Round| {
        let mut world = base.clone().reported(r, &[1]);
        world.report(2, &report(&other));
        let ix = pair_of([1, 1, 2, 2], [&report(r), &report(&other)], SYSTEM);
        s.refusal(&world, &format!("signers: {name}"), ix, 1042, condition);
    };
    let changed = |change: &dyn Fn(&mut Round)| { let mut o = r.clone(); change(&mut o); o };
    differs("another price", "the prices differ by one atom", changed(&|o| o.legs[0].price += 1));
    differs("another price at the second venue", "the second venue's prices differ by one atom", changed(&|o| o.legs[1].price += 1));
    differs("another confidence", "the confidences differ by one atom", changed(&|o| o.legs[0].conf += 1));
    differs("another depth", "the depths differ by one atom", changed(&|o| o.legs[1].depth += 1));
    differs("another source slot", "the source slots differ by one", changed(&|o| o.obs_slot += 1));
    differs("another observation time", "the observation times differ by one second", changed(&|o| o.obs_time += 1));
    differs("other pools", "the second report names other pools", r.clone().other_pools());
    differs("another unit", "the units differ", changed(&|o| o.unit = -1));

    // Fields a message carries beside its digest: here only one of them differs.
    let mut beside = |name: &str, condition: &str, change: &dyn Fn(&mut Vec<u8>)| {
        let mut m = report(r);
        change(&mut m[0]);
        let mut world = base.clone().reported(r, &[1]);
        world.report(2, &m);
        s.refusal(&world, &format!("signers: {name}"), pair_of([1, 1, 2, 2], [&report(r), &m], SYSTEM), 1042, condition);
    };
    beside("another price under the same digest", "only the signed price differs", &|m| put64(m, 184, PRICE + 1));
    beside("another confidence under the same digest", "only the signed confidence differs", &|m| put64(m, 192, 1));
    beside("another depth under the same digest", "only the signed depth differs", &|m| put64(m, 200, 1));
    beside("another source slot under the same digest", "only the signed source slot differs", &|m| put64(m, 208, 1));
    beside("another time under the same digest", "only the signed time differs", &|m| put64(m, 216, NOW as u64 - 1));
    beside("other decimals under the same digest", "only the base decimals differ", &|m| m[180] = 8);
    beside("another unit under the same digest", "only the unit differs", &|m| m[182] = 0xff);
    beside("other flags under the same digest", "only the flags differ", &|m| m[183] = 1);
    beside("another peer pool under the same digest", "only the peer pool differs", &|m| put(m, 144, &[9; 32]));
    beside("another peer venue under the same digest", "only the peer venue differs", &|m| m[178] = 3);
    beside("another digest", "only the last byte of the digest differs", &|m| m[255] ^= 1);
}

fn joint_time_cases(s: &mut Suite, base: &World, r: &Round) {
    let slot = slot_at(NOW);
    let of = |slots: [u64; 2]| r.clone().with(|r| for i in 0..2 { r.legs[i].signed_slot = slots[i]; });
    let (young, old) = (of([slot, slot - 1]), of([slot - 9, slot - 30]));
    let mut world = base.clone().reported(&young, &[1]);
    world.report(2, &report(&old));
    let expected = MintRefV1::holding(threshold_feed(), token(), Accepted::flat(&old, slot), Some(-1));
    s.stores(&mut world, "signers: different signed slots", "Each publisher signs in its own slot; the oldest of the four counts for freshness", ix_joint(r, 1, 2), &expected);
    let mut stale = base.clone().reported(&of([slot; 2]), &[1]);
    stale.report(2, &report(&of([slot, slot - EVIDENCE_AGE_SLOTS])));
    s.stores(&mut stale.clone(), "signers: second report at the age limit", "The limit includes its end for every record", ix_joint(r, 1, 2),
        &MintRefV1::holding(threshold_feed(), token(), Accepted::flat(&of([slot, slot - EVIDENCE_AGE_SLOTS]), slot), Some(-1)));
    stale.clock(slot + 1, NOW);
    s.refusal(&stale, "signers: second report too old", ix_joint(r, 1, 2), 1010, "one record of the second publisher is one slot beyond the limit");
}

/// The dependent round is signed at the slot of the WSOL reference that two publishers accepted.
fn two_hop_joint_case(s: &mut Suite, base: &World) {
    let direct = wsol_round(-1, 15_012_345);
    let mut world = base.clone().reported(&direct, &[1, 2]);
    world.must(&[ix_joint(&direct, 1, 2)]);
    let r = vector_round();
    let mut world = world.reported(&r, &[2, 4]);
    let mut ix = ix_joint(&r, 2, 4);
    ix.accounts[1..3].reverse();
    ix.accounts[5..7].reverse();
    s.accepted(&mut world, "signers: a two-hop round by another pair", "The WSOL reference and the dependent round may have different signers", ix, &[]);
}
