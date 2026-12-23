// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode 0: signature, message, clocks and record (sections 8.2 and 8.3).

const PRICE: u64 = 29_990_000;

fn direct() -> Round { Round::flat(token(), -2, PRICE, NOW - 2) }
/// The record of a message: venue, mint and pool are read from it.
fn record_of(feed: Address, m: &[u8]) -> (Address, u8) {
    let venue = u16::from_le_bytes([m[176], m[177]]);
    record_key(feed, Address::new_from_array(m[80..112].try_into().unwrap()), venue, m[112..144].try_into().unwrap())
}
fn signed(world: &World, feed: Address, m: &[u8]) -> Vec<Instruction> {
    vec![ix_ed25519(&publisher(), m), ix_observe(feed, record_of(feed, m).0, world.rent(192))]
}
fn message(change: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> { message_for(feed(), change) }
fn message_for(feed: Address, change: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut m = direct().message(feed, 0);
    change(&mut m);
    m
}

impl Suite {
    fn observed(&mut self, world: &mut World, name: &str, proves: &str, feed: Address, m: &[u8]) -> &mut Row {
        let (record, bump) = record_of(feed, m);
        let ixs = signed(world, feed, m);
        // The fee payer also pays the rent of a new record.
        let paid = if world.data(record).is_empty() { vec![keeper().pubkey()] } else { vec![] };
        let row = self.case(world, name, proves, &ixs, &[], Expect::Ok, "");
        row.wrote(world, &[(record, record_bytes(m, bump), "record")], &paid)
    }
    fn unobserved(&mut self, world: &World, name: &str, ixs: &[Instruction], code: u32, condition: &str) -> &mut Row {
        let program = feed_name(ixs.last().unwrap().program_id);
        self.case(&mut world.clone(), name, &format!("Observe is refused: {condition}"), ixs, &[], Expect::Code(program, code), condition)
    }
    fn refuses_message(&mut self, world: &World, name: &str, m: &[u8], code: u32, condition: &str) -> &mut Row {
        let program = if *condition == *OTHER_PROGRAM { feed() } else { record_program(m) };
        let ixs = signed(world, program, m);
        self.unobserved(world, name, &ixs, code, condition)
    }
}
const OTHER_PROGRAM: &str = "the message is meant for another FEED program";
/// The program a message names, if it is one of the three; the FEED otherwise.
fn record_program(m: &[u8]) -> Address {
    [local_feed(), successor()].into_iter().find(|p| p.as_ref() == &m[48..80]).unwrap_or(feed())
}

fn observe_cases(s: &mut Suite) {
    let world = World::ready();
    signature_cases(s, &world);
    message_cases(s, &world);
    clock_cases(s, &world);
    record_cases(s, &world);
    observe_order_cases(s, &world);
}

fn signature_cases(s: &mut Suite, world: &World) {
    s.group = "FEED-SIGNATURE";
    let m = message(|_| {});
    s.observed(&mut world.clone(), "observe a new record", "A message signed by the publisher creates its record with exactly the signed values", feed(), &m);
    let [verify, observe]: [Instruction; 2] = signed(world, feed(), &m).try_into().unwrap();
    s.unobserved(world, "observe without a verification", std::slice::from_ref(&observe), 1003, "no instruction precedes Observe");
    s.unobserved(world, "observe before its verification", &[observe.clone(), verify.clone()], 1003, "the verification follows instead of preceding");
    s.unobserved(world, "observe with an instruction in between", &[verify.clone(), compute_limit(200_000), observe.clone()], 1003, "another instruction directly precedes Observe");
    let edit = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut ix = verify.clone();
        change(&mut ix.data);
        ix
    };
    // Each variant is a verification the runtime accepts, but not in the one form Observe reads.
    s.unobserved(world, "observe with an empty verification", &[edit(&|d| *d = vec![0, 0]), observe.clone()], 1003, "the preceding instruction verifies no signature");
    s.unobserved(world, "observe with two signatures", &[edit(&|d| {
        let first = d[2..16].to_vec();
        d[0] = 2;
        d.splice(16..16, first);
        for at in [2, 6, 10, 16, 20, 24] { let v = u16::from_le_bytes([d[at], d[at + 1]]) + 14; put(d, at, &v.to_le_bytes()); }
    }), observe.clone()], 1003, "the preceding instruction holds two signatures");
    s.unobserved(world, "observe with an explicit instruction index", &[edit(&|d| put(d, 8, &0u16.to_le_bytes())), observe.clone()], 1003, "the public key is taken from an instruction named by index");
    s.unobserved(world, "observe with a shorter message", &[ix_ed25519(&publisher(), &m[..255]), observe.clone()], 1003, "the signed message has 255 bytes");
    s.unobserved(world, "observe with a longer message", &[ix_ed25519(&publisher(), &[&m[..], &[0]].concat()), observe.clone()], 1003, "the signed message has 257 bytes");
    s.unobserved(world, "observe signed by another key", &[ix_ed25519(&stranger(), &m), observe.clone()], 1004, "a valid signature of a key that is not the publisher");
    s.unobserved(world, "observe signed by the payer", &[ix_ed25519(&keeper(), &m), observe.clone()], 1004, "the payer of the transaction has no right to publish");
    let mut forged = verify.clone();
    forged.data[112 + 184] ^= 1;
    s.case(&mut world.clone(), "observe a message changed after signing", "The runtime refuses the whole transaction: the signature does not cover the changed price", &[forged, observe.clone()], &[],
        Expect::Code("Ed25519", 2), "the signature does not match the message");
    let mut other = observe.clone();
    other.accounts[2] = readonly(Address::from_str_const("SysvarC1ock11111111111111111111111111111111"));
    s.unobserved(world, "observe with another sysvar", &[verify.clone(), other], 1002, "account 2 is not the instructions sysvar");
    let mut fake = world.clone();
    let copy = named("copy of the instructions sysvar");
    fake.sim.set_account(copy, Account { lamports: 10_000_000, data: vec![0; 600], owner: named("undeployed program"), executable: false, rent_epoch: 0 });
    let mut other = observe;
    other.accounts[2] = readonly(copy);
    s.unobserved(&fake, "observe with an imitated sysvar", &[verify, other], 1002, "account 2 only looks like the instructions sysvar");
}

fn message_cases(s: &mut Suite, world: &World) {
    s.group = "FEED-MESSAGE";
    let two_hop = |m: &mut Vec<u8>| m[183] = 1;
    for (name, at, bytes, code, condition) in [
        ("another domain", 15usize, vec![b'3'], 1005u32, "the domain is that of the previous message version"),
        ("another first domain byte", 0, vec![b'p'], 1005, "the domain differs in its first half"),
        ("another genesis hash", 47, vec![m_byte(47) ^ 1], 1005, "the message is meant for another cluster"),
        ("another program", 48, successor().to_bytes().to_vec(), 1005, OTHER_PROGRAM),
        ("flag bit 1", 183, vec![2], 1020, "bit 1 of the flags has no meaning"),
        ("flag bit 7 with the two-hop flag", 183, vec![129], 1020, "bit 7 of the flags has no meaning"),
        ("a zero digest", 232, vec![0; 24], 1017, "the pair digest is zero"),
        ("nine quote decimals", 181, vec![9], 1006, "the quote does not have six decimals"),
        ("a zero mint", 80, vec![0; 32], 1006, "the mint is zero"),
        ("the quote mint", 80, ids::QUOTE_MINT.to_vec(), 1006, "the mint is the platform's quote mint"),
        ("the quote mint of the source pools", 80, ids::SOURCE_QUOTE_MINT.to_vec(), 1006, "the mint is the quote of the observed pools"),
        ("venue 0", 176, vec![0, 0], 1007, "venue 0 is not registered"),
        ("venue 4", 176, vec![4, 0], 1007, "venue 4 is not registered"),
        ("venue 257", 176, vec![1, 1], 1007, "venue 257 is not registered, although its low byte is"),
        ("peer venue 4", 178, vec![4, 0], 1007, "the peer venue is not registered"),
        ("the same venue twice", 178, vec![1, 0], 1007, "venue and peer venue are equal"),
        ("a zero pool", 112, vec![0; 32], 1007, "the pool is zero"),
        ("a zero peer pool", 144, vec![0; 32], 1007, "the peer pool is zero"),
        ("the same pool twice", 144, vec![1; 32], 1007, "pool and peer pool are equal"),
        ("unit -10", 182, vec![0xf6], 1019, "the unit is below -9"),
        ("unit 19", 182, vec![19], 1019, "the unit is above 18"),
        ("unit 127", 182, vec![127], 1019, "the unit is the largest signed byte"),
        ("unit -128", 182, vec![128], 1019, "the unit is the smallest signed byte"),
        ("a price of 9,999", 184, 9_999u64.to_le_bytes().to_vec(), 1009, "a direct price is below the band"),
        ("a price of 100,000,000", 184, 100_000_000u64.to_le_bytes().to_vec(), 1009, "a direct price is at the excluded end of the band"),
        ("confidence above 5 %", 192, (PRICE / 20 + 1).to_le_bytes().to_vec(), 1015, "the confidence is one atom above floor(price / 20)"),
        ("depth above the maximum", 200, 100_000_000_000_000_001u64.to_le_bytes().to_vec(), 1018, "the depth is one atom above 10^17"),
    ] {
        s.refuses_message(world, &format!("observe: {name}"), &message(|m| put(m, at, &bytes)), code, condition);
    }
    s.refuses_message(world, "observe: two-hop price 0", &message(|m| { two_hop(m); put64(m, 184, 0); put64(m, 192, 0); }), 1009, "a two-hop price is zero");
    s.refuses_message(world, "observe: two-hop round of the WSOL mint", &message(|m| { two_hop(m); put(m, 80, &ids::WSOL_MINT); }), 1037, "WSOL cannot be priced through WSOL");
    for (name, change) in [
        ("the lowest price and confidence limit", Box::new(|m: &mut Vec<u8>| { put64(m, 184, 10_000); put64(m, 192, 500); }) as Box<dyn Fn(&mut Vec<u8>)>),
        ("the highest price and confidence limit", Box::new(|m| { put64(m, 184, 99_999_999); put64(m, 192, 4_999_999); })),
        ("the largest depth", Box::new(|m| put64(m, 200, 100_000_000_000_000_000))),
        ("depth and confidence zero", Box::new(|m| { put64(m, 192, 0); put64(m, 200, 0); })),
        ("unit -9", Box::new(|m| m[182] = 0xf7)),
        ("unit 18", Box::new(|m| m[182] = 18)),
        ("venue 3", Box::new(|m| m[176] = 3)),
        ("the WSOL mint, direct", Box::new(|m| put(m, 80, &ids::WSOL_MINT))),
        ("the smallest two-hop price", Box::new(|m| { m[183] = 1; put64(m, 184, 1); put64(m, 192, 0); })),
        ("the largest two-hop price", Box::new(|m| { m[183] = 1; put64(m, 184, u64::MAX); put64(m, 192, u64::MAX / 20); })),
        ("a source slot of another cluster", Box::new(|m| put64(m, 208, u64::MAX))),
    ] {
        s.observed(&mut world.clone(), &format!("observe accepts {name}"), "The limits of the message checks are inclusive where the specification says so", feed(), &message(change));
    }
}
fn m_byte(at: usize) -> u8 { direct().message(feed(), 0)[at] }

fn clock_cases(s: &mut Suite, world: &World) {
    s.group = "FEED-CLOCK";
    let slot = slot_at(NOW);
    for (name, at, value) in [("signed at the slot limit", 224usize, slot - EVIDENCE_AGE_SLOTS), ("signed in this slot", 224, slot), ("observed 60 s ago", 216, NOW as u64 - 60), ("observed 30 s ahead", 216, NOW as u64 + 30)] {
        s.observed(&mut world.clone(), &format!("observe accepts a message {name}"), "The windows of section 3.1 include their ends", feed(), &message(|m| put64(m, at, value)));
    }
    for (name, at, value, condition) in [
        ("signed one slot too long ago", 224usize, slot - EVIDENCE_AGE_SLOTS - 1, "the signed slot is one slot beyond the limit"),
        ("signed one slot ahead", 224, slot + 1, "the signed slot has not been reached"),
        ("signed in the last possible slot", 224, u64::MAX, "the signed slot is the largest number"),
        ("observed 61 s ago", 216, NOW as u64 - 61, "the observation is 61 s old"),
        ("observed 31 s ahead", 216, NOW as u64 + 31, "the observation lies 31 s ahead"),
        ("observed before 1970", 216, -1i64 as u64, "the observation time is negative"),
        ("observed at the largest time", 216, i64::MAX as u64, "the observation time is the largest number"),
    ] {
        s.refuses_message(world, &format!("observe: {name}"), &message(|m| put64(m, at, value)), 1010, condition);
    }
    // One bad message cannot block a mint.
    s.sequence("an extreme slot is refused and the next honest round accepted", "A message with an extreme slot leaves nothing behind that could block the mint", |t| {
        let mut world = world.clone();
        for (what, at, value) in [("extreme signed slot", 224, u64::MAX), ("extreme time", 216, i64::MAX as u64)] {
            let ixs = signed(&world, feed(), &message(|m| put64(m, at, value)));
            t.send_all(&mut world, what, &ixs, 1010);
        }
        let extreme = direct().with(|r| r.obs_slot = u64::MAX);
        world.observe(feed(), &extreme);
        t.send(&mut world, "a round with an extreme source slot", ix_aggregate(feed(), &extreme, None), 0);
        let honest = Round::flat(token(), -2, PRICE, NOW + 1);
        world.at(NOW + 3).observe(feed(), &honest);
        t.send(&mut world, "the next honest round", ix_aggregate(feed(), &honest, None), 0);
        t.stored(&world, "afterwards", feed(), &MintRefV1::holding(feed(), token(), Accepted::flat(&honest, slot_at(NOW + 3)), Some(-1)));
    });
    // Both values of SOURCE_IS_LOCAL.
    let at_signed = |feed, obs_slot: u64| message_for(feed, |m| { put64(m, 208, obs_slot); put64(m, 224, slot - 5); });
    s.observed(&mut world.clone(), "local source: observed in the signed slot", "With SOURCE_IS_LOCAL the source slot may equal the signed slot", local_feed(), &at_signed(local_feed(), slot - 5));
    s.refuses_message(world, "local source: observed after the signed slot", &at_signed(local_feed(), slot - 4), 1028, "the source slot is after the signed slot in a build for a local source");
    s.observed(&mut world.clone(), "other source: observed after the signed slot", "Without SOURCE_IS_LOCAL the two slots belong to different clusters and are not compared", feed(), &at_signed(feed(), slot - 4));
}

fn record_cases(s: &mut Suite, world: &World) {
    s.group = "FEED-RECORD";
    let first = message(|_| {});
    let (record, bump) = record_of(feed(), &first);
    let mut held = world.clone();
    held.must(&signed(world, feed(), &first));
    held.at(NOW + 1);

    let mut next = held.clone();
    let newer = message(|m| { put64(m, 216, NOW as u64 - 1); put64(m, 208, 7); put64(m, 224, slot_at(NOW) - 100); m[180] = 5; put(m, 144, &[9; 32]); m[178] = 3; put(m, 232, &[7; 24]); });
    let (before, payer) = (next.lamports(record), next.lamports(stranger().pubkey()));
    let mut ixs = signed(&next, feed(), &newer);
    put64(&mut ixs[1].data, 1, u64::MAX);
    ixs[1].accounts[0] = signer(stranger().pubkey());
    s.case(&mut next, "observe overwrites an older record", "A strictly newer observation replaces every signed field; an existing record takes no funding, whatever the input says", &ixs, &[&stranger()], Expect::Ok, "")
        .wrote(&next, &[(record, record_bytes(&newer, bump), "record")], &[])
        .check(next.lamports(record) == before && next.lamports(stranger().pubkey()) == payer, "record and payer keep their balances");
    s.refuses_message(&held, "observe the same message again", &first, 1011, "the observation time equals the stored one");
    s.refuses_message(&held, "observe an older message", &message(|m| put64(m, 216, NOW as u64 - 3)), 1011, "the observation time is before the stored one");
    s.refuses_message(&held, "observe another price for the same time", &message(|m| put64(m, 184, PRICE + 1)), 1011, "the time is not newer, whatever the price");

    let [verify, observe]: [Instruction; 2] = signed(world, feed(), &first).try_into().unwrap();
    for (name, target, condition) in [
        ("the record of another venue", record_key(feed(), token(), 2, &[1; 32]).0, "the address belongs to another venue"),
        ("the record of another pool", record_key(feed(), token(), 1, &[2; 32]).0, "the address belongs to another pool"),
        ("the record of another mint", record_key(feed(), wsol(), 1, &[1; 32]).0, "the address belongs to another mint"),
        ("the record of another publisher", record_by(2, feed(), token(), 1, &[1; 32]).0, "the address belongs to another publisher"),
        ("the record of another FEED", record_key(successor(), token(), 1, &[1; 32]).0, "the address belongs to another program"),
        ("a mint reference", ref_key(feed(), token()).0, "the address is that of a mint reference"),
    ] {
        let mut ix = observe.clone();
        ix.accounts[1] = writable(target);
        s.unobserved(world, &format!("observe into {name}"), &[verify.clone(), ix], 1024, condition);
    }
    for (name, change, condition) in [
        ("another owner", Box::new(|a: &mut Account| a.owner = named("undeployed program")) as Box<dyn Fn(&mut Account)>, "the record belongs to another program"),
        ("a missing byte", Box::new(|a| { a.data.pop(); }), "the record is one byte short"),
        ("an additional byte", Box::new(|a| a.data.push(0)), "the record is one byte long"),
        ("another magic", Box::new(|a| a.data[7] = b'4'), "the magic is another one"),
    ] {
        let mut broken = held.clone();
        broken.patch(record, change);
        s.refuses_message(&broken, &format!("observe into a record with {name}"), &newer, 1008, condition);
    }
    for (name, at, value, code, condition) in [
        ("another stored mint", 8usize, 0u8, 1024u32, "the stored mint does not give the address"),
        ("another stored pool", 40, 0, 1024, "the stored pool does not give the address"),
        ("another stored venue", 104, 2, 1024, "the stored venue does not give the address"),
        ("another stored bump", 111, bump ^ 1, 1024, "the stored bump does not give the address"),
        ("a signer of 0", 160, 0, 1024, "the stored signer does not give the address"),
        ("the signer of another publisher", 160, 2, 1024, "the stored signer does not give the address"),
        ("an unknown stored flag", 161, 2, 1020, "the record carries flag bit 1"),
    ] {
        let mut broken = held.clone();
        broken.patch(record, |a| a.data[at] = value);
        s.refuses_message(&broken, &format!("observe into a record with {name}"), &newer, code, condition);
    }
    s.sequence("observe refuses every nonzero reserved byte of the record", "Each reserved byte (162 to 167) is checked before the stored time is read", |t| {
        for at in 162..168 {
            let mut broken = held.clone();
            broken.patch(record, |a| a.data[at] = 1);
            let ixs = signed(&broken, feed(), &newer);
            t.send_all(&mut broken, &format!("byte {at}"), &ixs, 1020);
        }
    });
}

/// The checks of `Observe` in the order of section 8.3. Two neighbours fail together in every case.
fn observe_order_cases(s: &mut Suite, world: &World) {
    s.group = "FEED-ORDER";
    type Change = fn(&mut Vec<u8>);
    let checks: [(&str, u32, Change); 11] = [
        ("domain", 1005, |m| m[0] = 0),
        ("flags", 1020, |m| m[183] = 2),
        ("digest", 1017, |m| put(m, 232, &[0; 24])),
        ("pair", 1006, |m| m[181] = 9),
        ("venues", 1007, |m| m[176] = 4),
        ("unit", 1019, |m| m[182] = 19),
        ("price", 1009, |m| put64(m, 184, 9_999)),
        ("confidence", 1015, |m| put64(m, 192, 100_000_000)),
        ("depth", 1018, |m| put64(m, 200, u64::MAX)),
        ("freshness", 1010, |m| put64(m, 224, 0)),
        ("record address", 1024, |_| {}),
    ];
    let mut elsewhere = |name: &str, first: u32, m: &[u8], by: &Keypair, target: Option<Address>| {
        let mut ixs = signed(world, feed(), m);
        ixs[0] = ix_ed25519(by, m);
        if let Some(t) = target { ixs[1].accounts[1] = writable(t); }
        s.unobserved(world, name, &ixs, first, "two checks fail and the first one decides");
    };
    let wrong = record_key(feed(), token(), 3, &[1; 32]).0;
    elsewhere("order: publisher before domain", 1004, &message(checks[0].2), &stranger(), None);
    for pair in checks.windows(2) {
        let m = message(|m| { pair[0].2(m); pair[1].2(m); });
        elsewhere(&format!("order: {} before {}", pair[0].0, pair[1].0), pair[0].1, &m, &publisher(), (pair[1].1 == 1024).then_some(wrong));
    }
    elsewhere("order: pair before the two-hop rule", 1006, &message(|m| { m[181] = 9; m[183] = 1; put(m, 80, &ids::WSOL_MINT); }), &publisher(), None);
    elsewhere("order: the two-hop rule before venues", 1037, &message(|m| { m[176] = 4; m[183] = 1; put(m, 80, &ids::WSOL_MINT); }), &publisher(), None);

    // The record is validated before its time is read, so 1024 and 1008 come before 1011.
    let mut held = world.clone();
    let late = message_for(local_feed(), |m| put64(m, 208, slot_at(NOW - 2)));
    held.must(&signed(world, local_feed(), &late));
    let m = message_for(local_feed(), |m| { put64(m, 208, slot_at(NOW)); put64(m, 224, slot_at(NOW) - 1); });
    s.refuses_message(&held, "order: newer time before source slot", &m, 1011, "time not newer and source slot after the signed slot: the first check decides");
    let mut broken = held.clone();
    broken.patch(record_of(local_feed(), &late).0, |a| a.data[0] = 0);
    s.refuses_message(&broken, "order: record before newer time", &late, 1008, "a record is validated before any of its fields is used");
    let mut reserved = held.clone();
    reserved.patch(record_of(local_feed(), &late).0, |a| a.data[162] = 1);
    s.refuses_message(&reserved, "order: reserved bytes before newer time", &late, 1020, "a reserved byte of the record and a time that is not newer");
    let elsewhere = record_key(local_feed(), token(), 3, &[1; 32]).0;
    let mut ixs = signed(&held, local_feed(), &m);
    ixs[1].accounts[1] = writable(elsewhere);
    s.unobserved(&held, "order: record address before newer time and source slot", &ixs, 1024, "a wrong record address, a time that is not newer and a source slot after the signed slot");
    let ahead = message_for(local_feed(), |m| put64(m, 208, slot_at(NOW)));
    let mut ixs = signed(world, local_feed(), &ahead);
    ixs[1].accounts[1] = writable(elsewhere);
    s.unobserved(world, "order: record address before source slot", &ixs, 1024, "a wrong record address and a source slot after the signed slot");
    let mut ixs = signed(world, local_feed(), &ahead);
    put64(&mut ixs[1].data, 1, 0);
    s.unobserved(world, "order: source slot before funding", &ixs, 1028, "source slot after the signed slot and no funding");
    let mut ixs = signed(world, feed(), &message(|_| {}));
    put64(&mut ixs[1].data, 1, 0);
    ixs[1].accounts[1] = writable(wrong);
    s.unobserved(world, "order: record address before funding", &ixs, 1024, "a wrong record address and no funding");
}
