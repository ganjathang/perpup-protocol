// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode 1, steps 1 to 10 for direct rounds: two records become one round (section 8.3).

impl World {
    /// Two signed messages, whatever they say, and the `Aggregate` over their two records.
    fn records(&mut self, feed: Address, messages: &[Vec<u8>; 2]) -> Instruction {
        for m in messages {
            let ixs = signed(self, feed, m);
            self.must(&ixs);
        }
        let record = |m: &Vec<u8>| readonly(record_of(feed, m).0);
        let mint = Address::new_from_array(messages[0][80..112].try_into().unwrap());
        let accounts = vec![writable(ref_key(feed, mint).0), record(&messages[0]), record(&messages[1]), readonly(SYSTEM), readonly(SYSTEM)];
        Instruction { program_id: feed, accounts, data: vec![1] }
    }
}
fn messages(r: &Round) -> [Vec<u8>; 2] { [r.message(feed(), 0), r.message(feed(), 1)] }
/// A direct round with two prices and confidences.
fn split(prices: [u64; 2], confs: [u64; 2]) -> Round {
    direct().with(|r| for i in 0..2 { (r.legs[i].price, r.legs[i].conf) = (prices[i], confs[i]); })
}

fn round_cases(s: &mut Suite) {
    same_round_cases(s);
    number_cases(s);
    account_cases(s);
    freshness_cases(s);
}

fn same_round_cases(s: &mut Suite) {
    s.group = "FEED-ROUND";
    let world = World::ready();
    let mut both = |name: &str, code: u32, condition: &str, change: &dyn Fn(&mut [Vec<u8>; 2])| {
        let mut world = world.clone();
        let mut m = messages(&direct());
        change(&mut m);
        let ix = world.records(feed(), &m);
        s.refusal(&world, &format!("aggregate: {name}"), ix, code, condition);
    };
    both("two mints", 1008, "the records name different mints", &|m| put(&mut m[1], 80, wsol().as_ref()));
    both("different base decimals", 1008, "the records name different base decimals", &|m| m[1][180] = 8);
    both("the same venue", 1012, "both records come from venue 1", &|m| { m[1][176] = 1; m[1][178] = 2; });
    both("the same pool", 1014, "both records name the same pool", &|m| { put(&mut m[1], 112, &[1; 32]); put(&mut m[1], 144, &[2; 32]); });
    both("a peer venue that is not the other record", 1017, "the first record names venue 3 as its peer", &|m| m[0][178] = 3);
    both("a peer venue that is not the first record", 1017, "the second record names venue 3 as its peer", &|m| m[1][178] = 3);
    both("a peer pool that is not the other record", 1017, "the first record names another peer pool", &|m| put(&mut m[0], 144, &[9; 32]));
    both("a peer pool that is not the first record", 1017, "the second record names another peer pool", &|m| put(&mut m[1], 144, &[9; 32]));
    both("different source slots", 1017, "the source slots differ by one", &|m| put64(&mut m[1], 208, slot_at(NOW - 2) + 1));
    both("different observation times", 1017, "the observation times differ by one second", &|m| put64(&mut m[1], 216, NOW as u64 - 1));
    both("different units", 1017, "the units differ", &|m| m[1][182] = 0xff);
    both("different flags", 1017, "one record is direct and the other two-hop", &|m| m[1][183] = 1);
    both("different digests", 1017, "the digests differ in the last byte", &|m| m[1][255] ^= 1);
    for (name, at) in [("first", 232usize), ("middle", 243), ("last", 255)] {
        both(&format!("a signed digest that is wrong in the {name} byte"), 1039, "both records carry the same digest, but it is not that of the round", &|m| for r in m.iter_mut() { r[at] ^= 1; });
    }
    let unit = direct().with(|r| r.unit = -1);
    both("the digest of another unit", 1039, "the digest was computed for unit -1", &|m| for r in m.iter_mut() { put(r, 232, &unit.digest()); });
    let price = direct().with(|r| r.legs[1].conf += 1);
    both("the digest of another confidence", 1039, "the digest was computed with another confidence", &|m| for r in m.iter_mut() { put(r, 232, &price.digest()); });
    let mixed = direct().with(|r| r.wsol = (150_123_450, 150_120));
    both("a direct round with WSOL inputs in its digest", 1039, "a direct round has zero reference inputs", &|m| for r in m.iter_mut() { put(r, 232, &mixed.digest()); });
}

fn number_cases(s: &mut Suite) {
    s.group = "FEED-NUMBERS";
    // name, prices, confidences, round price, round confidence, selection
    for (name, prices, confs, price, conf, sel) in [
        ("equal prices", [1_000_000, 1_000_000], [10, 20], 1_000_000u64, 20u64, 0i8),
        ("prices 5 atoms apart", [1_000_000, 1_000_005], [20, 10], 1_000_002, 23, 0),
        ("exactly 1 % apart", [1_000_000, 1_010_000], [0, 0], 1_005_000, 5_000, 0),
        ("exactly 1 % apart, higher price first", [1_010_000, 1_000_000], [0, 0], 1_005_000, 5_000, 0),
        ("the widest confidence", [1_000_000, 1_010_000], [45_250, 0], 1_005_000, 50_250, 0),
        ("1 % of a price that is no multiple of 100", [10_050, 10_150], [0, 0], 10_100, 50, 2),
        ("the lowest prices", [10_000, 10_000], [500, 500], 10_000, 500, 2),
        ("the highest prices", [99_999_999, 99_999_998], [0, 0], 99_999_998, 1, -2),
    ] {
        let mut world = World::ready();
        let r = split(prices, confs);
        world.observe(feed(), &r);
        let expected = MintRefV1::holding(feed(), token(), Accepted::of(&r, (price, conf, [1_000_000_000; 2]), slot_at(NOW)), Some(sel));
        s.stores(&mut world, &format!("aggregate {name}"), "Round price and confidence follow steps 7 to 9 with floor and outward rounding", ix_aggregate(feed(), &r, None), &expected);
    }
    for (name, prices, confs, code, condition) in [
        ("prices one atom beyond 1 %", [1_000_000, 1_010_001], [0, 0], 1013, "the difference exceeds floor(lower x 100 / 10,000) by one"),
        ("prices one atom beyond the floored 1 %", [10_151, 10_050], [0, 0], 1013, "1 % of 10,050 is floored to 100"),
        ("confidence one atom too wide", [1_000_000, 1_010_000], [45_251, 0], 1015, "the widened confidence exceeds floor(price / 20) by one"),
    ] {
        let mut world = World::ready();
        let r = split(prices, confs);
        world.observe(feed(), &r);
        s.refusal(&world, &format!("aggregate {name}"), ix_aggregate(feed(), &r, None), code, condition);
    }
    // Depth and venues follow the order of the digest, not that of the accounts.
    let r = direct().with(|r| { r.legs[0].venue = 3; r.legs[1].venue = 2; (r.legs[0].depth, r.legs[1].depth) = (333, 222); r.legs[0].signed_slot -= 7; });
    let numbers = (PRICE, PRICE / 1_000, [222, 333]);
    let expected = MintRefV1::holding(feed(), token(), Accepted::of(&r, numbers, slot_at(NOW)), Some(-1));
    assert_eq!((expected.reference.as_ref().unwrap().venues, expected.reference.as_ref().unwrap().signed_slot), ([2, 3], slot_at(NOW - 2) - 7));
    for (name, swap) in [("records given in reverse order of the legs", false), ("records given in the order of the legs", true)] {
        let mut world = World::ready();
        world.observe(feed(), &r);
        let mut ix = ix_aggregate(feed(), &r, None);
        if swap { ix.accounts.swap(1, 2); }
        s.stores(&mut world, &format!("aggregate {name}"), "Venue A and depth A belong to the first leg of the digest; the lower signed slot counts", ix, &expected);
    }
}

fn account_cases(s: &mut Suite) {
    s.group = "FEED-ACCOUNTS";
    let r = direct();
    let mut world = World::ready();
    world.init(feed(), wsol());
    world.observe(feed(), &r).observe(successor(), &r);
    let ix = ix_aggregate(feed(), &r, None);
    let swapped = |i: usize, k: Address| {
        let mut ix = ix.clone();
        ix.accounts[i].pubkey = k;
        ix
    };
    let of_successor = record_key(successor(), token(), 1, &[1; 32]).0;
    for (name, i, k, code, condition) in [
        ("a record of another FEED", 1usize, of_successor, 1008u32, "the first record belongs to another FEED program"),
        ("a second record of another FEED", 2, record_key(successor(), token(), 2, &[2; 32]).0, 1008, "the second record belongs to another FEED program"),
        ("a wallet as a record", 1, stranger().pubkey(), 1008, "the first record is a wallet"),
        ("a mint reference as a record", 2, ref_key(feed(), wsol()).0, 1008, "the second record is a mint reference"),
        ("the reference of another mint", 0, ref_key(feed(), wsol()).0, 1024, "the mint reference belongs to WSOL"),
        ("the reference of another FEED", 0, ref_key(successor(), token()).0, 1025, "the mint reference belongs to the successor program"),
        ("a missing mint reference", 0, ref_key(feed(), named("token without reference")).0, 1025, "no mint reference exists at this address"),
        ("a WSOL reference in a direct round", 3, ref_key(feed(), wsol()).0, 1001, "account 3 of a direct round is not the system program"),
        ("a predecessor that this FEED does not have", 4, ref_key(successor(), token()).0, 1036, "a FEED without predecessor accepts only the system program in position 4"),
    ] {
        s.refusal(&world, &format!("aggregate with {name}"), swapped(i, k), code, condition);
    }
    let mut accepted = world.clone();
    accepted.must(std::slice::from_ref(&ix));
    s.refusal(&accepted, "aggregate with a predecessor although history exists", swapped(4, ref_key(successor(), token()).0), 1036, "a mint with history accepts only the system program in position 4");

    let (reference, record) = (ref_key(feed(), token()).0, record_key(feed(), token(), 1, &[1; 32]).0);
    type Change = Box<dyn Fn(&mut Account)>;
    let set = |at: usize, v: u8| -> Change { Box::new(move |a: &mut Account| a.data[at] = v) };
    for (name, k, change, code, condition) in [
        ("a record of a wrong magic", record, set(0, 0), 1008u32, "the magic of the first record is wrong"),
        ("a record of a wrong size", record, Box::new(|a: &mut Account| a.data.push(0)) as Change, 1008, "the first record is one byte long"),
        ("a record of a wrong bump", record, Box::new(|a| a.data[111] ^= 1), 1024, "the stored bump does not give the address of the record"),
        ("a record of a wrong mint", record, Box::new(|a| a.data[8] ^= 1), 1024, "the stored mint does not give the address of the record"),
        ("a record with an unknown flag", record, set(161, 2), 1020, "the record carries flag bit 1"),
        ("a record without a signer", record, set(160, 0), 1024, "the stored signer does not give the address"),
        ("a reference of a wrong magic", reference, set(7, b'1'), 1025, "the magic of the mint reference is wrong"),
        ("a reference of a wrong size", reference, Box::new(|a| { a.data.pop(); }), 1025, "the mint reference is one byte short"),
        ("a reference of a wrong bump", reference, Box::new(|a| a.data[8] ^= 1), 1024, "the stored bump does not give the address of the mint reference"),
        ("a reference with an unknown flag", reference, set(15, 2), 1020, "the mint reference carries flag bit 1"),
    ] {
        let mut broken = world.clone();
        broken.patch(k, change);
        s.refusal(&broken, &format!("aggregate with {name}"), ix.clone(), code, condition);
    }
    s.sequence("aggregate refuses every nonzero reserved byte", "Each reserved byte of a record (162 to 167) and of a mint reference (212 to 223) is checked", |t| {
        for (k, at) in (162..168).map(|at| (record, at)).chain((212..224).map(|at| (reference, at))) {
            let mut broken = world.clone();
            broken.patch(k, |a| a.data[at] = 1);
            t.send(&mut broken, &format!("byte {at}"), ix.clone(), 1020);
        }
    });

    s.group = "FEED-ORDER";
    let mut off = World::ready();
    let bad = split([1_000_000, 1_010_001], [0, 0]).with(|r| r.legs[0].signed_slot = slot_at(NOW) - EVIDENCE_AGE_SLOTS);
    off.observe(feed(), &bad);
    let mut wrong_four = ix_aggregate(feed(), &bad, None);
    wrong_four.accounts[4].pubkey = ref_key(successor(), token()).0;
    s.refusal(&off, "order: agreement before the predecessor position", wrong_four.clone(), 1013, "disagreeing prices and a wrong account 4");
    let mut wrong_three = wrong_four.clone();
    wrong_three.accounts[3].pubkey = stranger().pubkey();
    s.refusal(&off, "order: account 3 before agreement", wrong_three.clone(), 1001, "a wrong account 3, disagreeing prices and a wrong account 4");
    off.clock(slot_at(NOW) + 1, NOW);
    s.refusal(&off, "order: freshness before account 3", wrong_three, 1010, "a record signed too long ago and a wrong account 3");
    let mut twice = World::ready();
    let mut m = messages(&bad);
    for r in &mut m { r[255] ^= 1; }
    let ix = twice.records(feed(), &m);
    s.refusal(&twice, "order: digest before agreement", ix, 1039, "a wrong digest and disagreeing prices");
    let mut m = messages(&direct());
    (m[1][176], m[1][178]) = (1, 2);
    put(&mut m[0], 144, &[3; 32]);
    put(&mut m[1], 112, &[4; 32]);
    let mut twice = World::ready();
    let ix = twice.records(feed(), &m);
    s.refusal(&twice, "order: venues before peers", ix, 1012, "the same venue twice and wrong peers");
    // Accounts are validated before the round, and the records before the reference of their mint.
    let mut broken = World::ready();
    let mut m = messages(&direct());
    (m[1][176], m[1][178]) = (1, 2);
    let ix = broken.records(feed(), &m);
    broken.patch(ix.accounts[0].pubkey, |a| a.data[0] = 0);
    s.refusal(&broken, "order: mint reference before venues", ix.clone(), 1025, "a broken mint reference and the same venue twice");
    broken.patch(ix.accounts[2].pubkey, |a| a.data[0] = 0);
    s.refusal(&broken, "order: records before mint reference", ix, 1008, "a broken record and a broken mint reference");
    let mut held = World::holding(&direct(), NOW);
    let old = Round::flat(token(), -2, PRICE, NOW - 3).other_pools();
    held.observe(feed(), &old);
    let mut ix = ix_aggregate(feed(), &old, None);
    ix.accounts[4].pubkey = ref_key(successor(), token()).0;
    s.refusal(&held, "order: predecessor position before the table", ix, 1036, "a wrong account 4 and an older round");
}

/// No path makes an old price look new.
fn freshness_cases(s: &mut Suite) {
    s.group = "FEED-FRESHNESS";
    let mut world = World::ready();
    let r = direct().with(|r| r.legs[1].signed_slot = slot_at(NOW) - 100);
    world.observe(feed(), &r);
    let ix = ix_aggregate(feed(), &r, None);
    let slot = slot_at(NOW);
    let limit = slot - 100 + EVIDENCE_AGE_SLOTS;
    for (name, slot, now, ok, condition) in [
        ("60 s after its observation", slot + 1, NOW + 58, true, ""),
        ("61 s after its observation", slot + 1, NOW + 59, false, "both records are 61 s old"),
        ("at the slot limit of the older signature", limit, NOW, true, ""),
        ("one slot beyond the limit of the older signature", limit + 1, NOW, false, "one of the two records was signed one slot too long ago"),
    ] {
        let mut world = world.clone();
        world.clock(slot, now);
        if ok {
            let expected = MintRefV1::holding(feed(), token(), Accepted::flat(&r, slot), Some(-1));
            s.stores(&mut world, &format!("aggregate {name}"), "The windows of section 3.1 apply again when a round is accepted and include their ends", ix.clone(), &expected);
        } else {
            s.refusal(&world, &format!("aggregate {name}"), ix.clone(), 1010, condition);
        }
    }
    let mut mirrored = ix.clone();
    mirrored.accounts.swap(1, 2);
    let mut late = world.clone();
    late.clock(limit + 1, NOW);
    s.refusal(&late, "aggregate one slot beyond the limit of the older signature, records swapped", mirrored, 1010, "the record in the other position is the old one");

    let mut held = world.clone();
    held.must(std::slice::from_ref(&ix));
    held.init_price(feed(), token(), -1);
    held.must(&[ix_publish(feed(), token(), -1)]);
    let accepted = Accepted::flat(&r, slot);
    let kept = MintRefV1::holding(feed(), token(), accepted.clone(), Some(-1));
    held.at(NOW + 15);
    s.stores(&mut held, "aggregate the reference again 15 s later", "A repeated round changes neither the observation time nor the slot of acceptance", ix.clone(), &kept);
    let price = PriceV3 { feed: feed(), mint: token(), unit: -1, shown: Some((accepted.clone(), 299_900_000, 299_900)), previous_time: 0 };
    let row = s.accepted(&mut held, "publish the reference again 15 s later", "A repeated publication refreshes no time and no slot", ix_publish(feed(), token(), -1), &[]);
    row.wrote(&held, &[(price_key(feed(), token(), -1).0, price.bytes(), "price account")], &[]);
    let same = row.out.changed.is_empty();
    row.check(same, "nothing was written");
    held.init_price(feed(), token(), 0);
    held.clock(slot + EVIDENCE_AGE_SLOTS + 1, NOW + 59);
    s.refusal(&held, "aggregate a stale reference again", ix, 1010, "the round is 61 s old, although it is the stored reference");
    let row = s.accepted(&mut held, "publish a stale reference again", "An account that shows the round already stays as it is", ix_publish(feed(), token(), -1), &[]);
    row.wrote(&held, &[(price_key(feed(), token(), -1).0, price.bytes(), "price account")], &[]);
    let same = row.out.changed.is_empty();
    row.check(same, "nothing was written");
    let first = PriceV3 { feed: feed(), mint: token(), unit: 0, shown: Some((accepted, 2_999_000_000, 2_999_000)), previous_time: 0 };
    s.accepted(&mut held, "publish a stale reference for the first time", "Observation time, slot of acceptance and signed slot are those of the round, not of the publication 61 s and 251 slots later; the reader's age limit decides", ix_publish(feed(), token(), 0), &[])
        .wrote(&held, &[(price_key(feed(), token(), 0).0, first.bytes(), "price account")], &[]);
}
