// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode 1, steps 4 to 6 for two-hop rounds: the WSOL reference, the digest and the conversion.

const TWO_HOP_DIGEST: &str = "0a1d9802dccc6e06e3c4c647504cfefe81f8f77ec419999a";

/// The slot of the two-hop vector in section 8.8. The digest names it, so the vector keeps it.
const VECTOR_SLOT: u64 = 2_495;
/// The round of that vector, signed against r = 150,123,450 and dR = 150,120, at `slot`.
fn vector_round_at(slot: u64) -> Round {
    let leg = |venue: u16, price, conf, depth| Leg { venue, pool: [venue as u8; 32], price, conf, depth, signed_slot: slot };
    let legs = [leg(1, 200_000, 200, 5_000_000_000), leg(2, 200_400, 250, 3_000_000_000)];
    Round { mint: token(), unit: -4, flags: 1, obs_slot: slot, obs_time: 998, legs, wsol: (150_123_450, 150_120) }
}
/// The same round at the slot the clock of its time stands at, as the FEED can accept it.
fn vector_round() -> Round { vector_round_at(slot_at(998)) }
/// A round whose legs report the same numbers.
fn hop(price: u64, conf: u64, depth: u64, wsol: (u64, u64)) -> Round {
    vector_round().with(|r| { r.wsol = wsol; for l in &mut r.legs { (l.price, l.conf, l.depth) = (price, conf, depth); } })
}
/// The FEED holds this WSOL round, accepted at `NOW`; token X has an empty reference.
fn with_wsol(r: &Round) -> World {
    let mut world = World::ready();
    world.init(feed(), wsol());
    world.accept(feed(), r);
    world
}
fn wsol_round(unit: i8, price: u64) -> Round { Round::flat(wsol(), unit, price, NOW - 2) }
/// The next WSOL round, a second later and still within two source slots of the vector round.
fn wsol_next(unit: i8, price: u64) -> Round { Round::flat(wsol(), unit, price, NOW - 1).with(|r| r.obs_slot = slot_at(998) + 2) }
fn vector_world() -> World { with_wsol(&wsol_round(-1, 15_012_345)) }

fn two_hop_cases(s: &mut Suite) {
    conversion_cases(s);
    digest_cases(s);
    wsol_reference_cases(s);
}

fn conversion_cases(s: &mut Suite) {
    s.group = "FEED-TWOHOP";
    // The vector at its own slot: the WSOL reference is observed there too.
    let wsol_then = wsol_round(-1, 15_012_345).signed(VECTOR_SLOT).with(|r| r.obs_slot = VECTOR_SLOT);
    let mut world = World::new();
    world.clock(VECTOR_SLOT + 5, NOW);
    for mint in [token(), wsol()] { world.init(feed(), mint); }
    world.accept(feed(), &wsol_then);
    let r = vector_round_at(VECTOR_SLOT);
    let hex: String = r.digest().iter().map(|b| format!("{b:02x}")).collect();
    let expected = MintRefV1::holding(feed(), token(), Accepted::of(&r, (30_054_714, 97_678, [749_866_650_000, 449_919_990_000]), VECTOR_SLOT + 5), Some(-4));
    for swap in [false, true] {
        let mut world = world.clone();
        world.observe(feed(), &r);
        let mut ix = ix_aggregate(feed(), &r, None);
        if swap { ix.accounts.swap(1, 2); }
        let name = if swap { "two-hop vector with the records swapped" } else { "two-hop vector" };
        s.stores(&mut world, name, "Digest, converted prices, confidences and depths are those of the vector in section 8.8", ix, &expected).check(hex == TWO_HOP_DIGEST, "the digest is the literal of the specification");
    }
    let q = (150_123_450, 150_120);
    // name, WSOL reference (unit, price), normalised WSOL, signed (price, confidence, depth), stored (price, confidence, depth), selection
    for (name, reference, q, signed, stored, sel) in [
        ("the lowest converted price", (-1, 15_012_345), q, (67, 0, 1_000_000_000), (10_058, 11, 149_973_330_000), 0),
        ("the highest converted price", (-1, 15_012_345), q, (666_118, 0, 1_000_000_000), (99_999_932, 99_998, 149_973_330_000), -4),
        ("the largest converted depth", (-1, 15_012_345), q, (200_000, 200, 666_785_221_078_974), (30_024_690, 60_079, 99_999_999_999_999_923), -4),
        ("depth and confidence zero", (-1, 15_012_345), q, (200_000, 0, 0), (30_024_690, 30_024, 0), -4),
        ("a WSOL reference at unit 0", (0, 50_000_000), (50_000_000, 50_000), (1_000_000, 1_000, 1_000_000), (50_000_000, 100_050, 49_950_000), -4),
        ("a WSOL reference at unit -8 and the largest WSOL price", (-8, 10_000), (1_000_000_000_000, 1_000_000_000), (50, 2, 100), (50_000_000, 2_052_000, 99_900_000), -4),
        ("a low-precision input at 1 % per atom", (-1, 10_000_000), (100_000_000, 100_000), (100, 4, 1_000_000), (10_000, 411, 99_900_000), 0),
    ] {
        let mut world = with_wsol(&wsol_round(reference.0, reference.1));
        let r = hop(signed.0, signed.1, signed.2, q);
        world.observe(feed(), &r);
        let expected = MintRefV1::holding(feed(), token(), Accepted::of(&r, (stored.0, stored.1, [stored.2; 2]), slot_at(NOW)), Some(sel));
        s.stores(&mut world, &format!("two-hop: {name}"), "Price is floored, confidence rounded outward and depth floored, exactly as in feed_examples.py", ix_aggregate(feed(), &r, None), &expected);
    }
    for (name, reference, r, code, condition) in [
        ("converted price below the band", (-1, 15_012_345), hop(66, 0, 1_000, q), 1009, "66 input atoms convert to 9,908"),
        ("converted price at the end of the band", (-1, 15_012_345), hop(666_119, 0, 1_000, q), 1009, "666,119 input atoms convert to 100,000,082"),
        ("the largest signed price", (-1, 15_012_345), hop(u64::MAX, 0, 1_000, q), 1009, "the converted price does not fit 64 bits"),
        ("one converted price below the band", (-1, 15_012_345), hop(67, 0, 1_000, q).with(|r| r.legs[1].price = 66), 1009, "only the second venue is outside"),
        ("converted depth above the maximum", (-1, 15_012_345), hop(200_000, 200, 666_785_221_078_975, q), 1018, "the converted depth is 100,000,000,000,000,073"),
        ("the largest signed depth", (-8, 10_000), hop(50, 2, 100_000_000_000_000_000, (1_000_000_000_000, 1_000_000_000)), 1018, "the converted depth does not fit 64 bits"),
        ("converted prices more than 1 % apart", (-1, 15_012_345), hop(200_000, 0, 1_000, q).with(|r| r.legs[1].price = 202_001), 1013, "the venues disagree after the conversion"),
        ("confidence too wide through quantisation", (-1, 10_000_000), hop(100, 5, 1_000_000, (100_000_000, 100_000)), 1015, "the signed confidence of 5 % exceeds 5 % once the WSOL confidence is added"),
        ("order: depth before the converted confidence", (-1, 10_000_000), hop(100, 5, 1_001_001_001_001_002, (100_000_000, 100_000)), 1018, "the converted depth is too large and the converted confidence too wide"),
        ("order: agreement before the converted confidence", (-1, 10_000_000), hop(100, 5, 1_000_000, (100_000_000, 100_000)).with(|r| r.legs[1].price = 102), 1013, "the converted prices are 2 % apart and the converted confidence is too wide"),
        ("order: both prices before a depth", (-1, 15_012_345), hop(200_000, 0, 666_785_221_078_975, q).with(|r| r.legs[1].price = 66), 1009, "the first depth and the second price are out of range"),
    ] {
        let mut world = with_wsol(&wsol_round(reference.0, reference.1));
        world.observe(feed(), &r);
        s.refusal(&world, &format!("two-hop: {name}"), ix_aggregate(feed(), &r, None), code, condition);
    }
}

fn digest_cases(s: &mut Suite) {
    s.group = "FEED-DIGEST";
    let r = vector_round();
    let held = MintRefV1::holding(feed(), token(), Accepted::of(&r, (30_054_714, 97_678, [749_866_650_000, 449_919_990_000]), slot_at(NOW)), Some(-4));
    let ix = ix_aggregate(feed(), &r, None);
    for (name, reference) in [
        ("another WSOL price", wsol_round(-1, 15_012_346).with(|r| for l in &mut r.legs { l.conf = 15_012; })),
        ("another WSOL confidence", wsol_round(-1, 15_012_345).with(|r| for l in &mut r.legs { l.conf = 15_013; })),
        ("a WSOL reference in a coarser representation", wsol_round(-2, 1_501_234)),
    ] {
        let mut world = with_wsol(&reference);
        world.observe(feed(), &r);
        s.refusal(&world, &format!("two-hop: {name} than signed"), ix.clone(), 1039, "the normalised WSOL reference is not the one in the signed digest");
    }
    // The reference changes between signing and acceptance.
    let mut world = vector_world();
    world.observe(feed(), &r);
    let update = wsol_next(-1, 15_012_346);
    world.accept(feed(), &update);
    s.refusal(&world, "two-hop: the WSOL reference moved after signing", ix.clone(), 1039, "a WSOL round was accepted after the round had been signed");
    let q = (150_123_400, 150_100);
    let same = vector_round().with(|r| r.wsol = q);
    let mut world = with_wsol(&wsol_round(-1, 15_012_340).with(|r| for l in &mut r.legs { l.conf = 15_010; }));
    world.observe(feed(), &same);
    world.accept(feed(), &wsol_next(-2, 1_501_234));
    let row = s.accepted(&mut world, "two-hop: the WSOL reference moved to the same normalised values", "A newer WSOL reference in another unit with the same price and confidence at unit 0 leaves the digest valid", ix_aggregate(feed(), &same, None), &[]);
    row.check(u64_at(&world.reference(feed(), token()), 48) == 30_054_704, "the round price is 30,054,704");
    // The variant of section 8.8 with a price outside the band exists only as written state.
    let mut world = vector_world();
    world.observe(feed(), &r);
    world.patch(ref_key(feed(), wsol()).0, |a| { a.data[10] = 0; put64(&mut a.data, 48, 150_123_450); put64(&mut a.data, 56, 150_120); });
    s.stores(&mut world, "two-hop: the vector with a WSOL reference at unit 0", "The same normalised values at unit 0 reconstruct the same digest", ix, &held);
}

fn wsol_reference_cases(s: &mut Suite) {
    s.group = "FEED-WSOL";
    let r = vector_round();
    let world = {
        let mut w = vector_world();
        w.observe(feed(), &r);
        w
    };
    let ix = ix_aggregate(feed(), &r, None);
    let with = |k: Address| {
        let mut ix = ix.clone();
        ix.accounts[3].pubkey = k;
        ix
    };
    let mut two = world.clone();
    two.init(successor(), wsol());
    let other = named("token Y");
    two.init(feed(), other);
    two.accept(feed(), &Round::flat(other, -1, 15_012_345, NOW - 2));
    for (name, k, condition) in [
        ("the reference of another mint", ref_key(feed(), other).0, "account 3 is the reference of token Y with the same numbers"),
        ("the WSOL reference of another FEED", ref_key(successor(), wsol()).0, "account 3 belongs to another FEED program"),
        ("a wallet", stranger().pubkey(), "account 3 is a wallet"),
    ] {
        s.refusal(&two, &format!("two-hop with {name}"), with(k), 1023, condition);
    }
    let mut both = with(SYSTEM);
    both.accounts[4].pubkey = SYSTEM;
    s.refusal(&world, "two-hop with the system program", both, 1023, "account 3 is the system program");
    let mut empty = World::ready();
    empty.init(feed(), wsol());
    empty.observe(feed(), &r);
    s.refusal(&empty, "two-hop with a WSOL reference without history", ix.clone(), 1023, "WSOL has no accepted round yet");

    // Source slots at most 2 apart, in both directions.
    for (distance, ok) in [(-2i64, true), (2, true), (-3, false), (3, false)] {
        let mut world = vector_world();
        let r = vector_round().with(|r| r.obs_slot = (slot_at(998) as i64 + distance) as u64);
        world.observe(feed(), &r);
        let ix = ix_aggregate(feed(), &r, None);
        let name = format!("two-hop observed {} source slots {} WSOL", distance.abs(), if distance < 0 { "before" } else { "after" });
        if ok {
            let expected = MintRefV1::holding(feed(), token(), Accepted::of(&r, (30_054_714, 97_678, [749_866_650_000, 449_919_990_000]), slot_at(NOW)), Some(-4));
            s.stores(&mut world, &name, "A distance of 2 source slots is allowed in both directions", ix, &expected);
        } else {
            s.refusal(&world, &name, ix, 1023, "the source slots are 3 apart");
        }
    }
    // Unit and price bounds of the WSOL reference.
    for (name, unit, price, wsol_values, condition) in [
        ("a WSOL reference at unit 1", 1, 15_012_345, (0, 0), "a unit above 0 cannot be shown at unit 0"),
        ("a WSOL reference at unit -9", -9, 10_000, (0, 0), "the unit is below -8"),
        ("a WSOL price above the domain", -8, 10_001, (1_000_100_000_000, 1_000_000_000), "10,001 at unit -8 exceeds 10^12 at unit 0"),
    ] {
        let mut world = with_wsol(&wsol_round(unit, price));
        let r = hop(50, 0, 1_000, wsol_values);
        world.observe(feed(), &r);
        s.refusal(&world, &format!("two-hop with {name}"), ix_aggregate(feed(), &r, None), 1023, condition);
    }
    // Freshness of the WSOL reference, by time and by signed slot. The round itself is fresh.
    let fresh = |now: i64, slot: u64| {
        let mut world = vector_world();
        let r = vector_round().with(|r| { r.obs_time = now - 1; for l in &mut r.legs { l.signed_slot = slot; } });
        world.clock(slot, now).observe(feed(), &r);
        (world, r)
    };
    for (name, now, slot, ok) in [("60 s old", 1_058, slot_at(1_040), true), ("61 s old", 1_059, slot_at(1_040), false), ("signed at the slot limit", 1_010, slot_at(998) + EVIDENCE_AGE_SLOTS, true), ("signed one slot too long ago", 1_010, slot_at(998) + 1 + EVIDENCE_AGE_SLOTS, false)] {
        let (mut world, r) = fresh(now, slot);
        let ix = ix_aggregate(feed(), &r, None);
        let name = format!("two-hop with a WSOL reference {name}");
        if ok {
            let expected = MintRefV1::holding(feed(), token(), Accepted::of(&r, (30_054_714, 97_678, [749_866_650_000, 449_919_990_000]), slot), Some(-4));
            s.stores(&mut world, &name, "The WSOL reference has to be fresh itself; the ends of the windows count", ix, &expected);
        } else {
            s.refusal(&world, &name, ix, 1010, "the WSOL reference is stale although the round is fresh");
        }
    }
    // An armed WSOL reference is used while it is fresh.
    let mut armed = vector_world();
    let jump = Round::flat(wsol(), -1, 30_000_000, NOW - 1);
    armed.accept(feed(), &jump);
    armed.observe(feed(), &r);
    s.accepted(&mut armed, "two-hop with an armed WSOL reference", "The arming of the WSOL reference is not read; the last accepted WSOL round counts", ix.clone(), &[])
        .check(armed.reference(feed(), wsol())[13] == 1, "the WSOL reference is armed")
        .check(u64_at(&armed.reference(feed(), token()), 48) == 30_054_714, "the round uses the accepted WSOL price");
    s.sequence("two-hop refuses every nonzero reserved byte of the WSOL reference", "Each reserved byte (212 to 223) is checked before the reference is used", |t| {
        for at in 212..224 {
            let mut broken = world.clone();
            broken.patch(ref_key(feed(), wsol()).0, |a| a.data[at] = 1);
            t.send(&mut broken, &format!("byte {at}"), ix.clone(), 1020);
        }
    });
    // Constructed states: a two-hop round of WSOL itself, and unusable reference numbers.
    let direct = Round::flat(wsol(), -1, 15_012_345, NOW - 1);
    let mut own = vector_world();
    own.observe(feed(), &direct);
    for l in &direct.legs { own.patch(record_key(feed(), wsol(), l.venue, &l.pool).0, |a| a.data[161] = 1); }
    let mut ix_own = ix_aggregate(feed(), &direct, None);
    ix_own.accounts[3].pubkey = ref_key(feed(), other).0;
    s.refusal(&own, "two-hop round of WSOL", ix_own, 1037, "the records are two-hop records of the WSOL mint");
    for (name, at, value, condition) in [("price zero", 48, 0u64, "the price is zero"), ("confidence above 5 %", 56, 750_618, "the confidence is one atom above floor(price / 20)")] {
        let mut broken = world.clone();
        broken.patch(ref_key(feed(), wsol()).0, |a| put64(&mut a.data, at, value));
        s.refusal(&broken, &format!("two-hop with a WSOL reference of {name}"), ix.clone(), 1023, condition);
    }
}
