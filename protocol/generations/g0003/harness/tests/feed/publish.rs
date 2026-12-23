// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcodes 3 to 5: new mint references and price accounts, and the publication of a reference.

fn empty_price(feed: Address, mint: Address, unit: i8) -> PriceV3 { PriceV3 { feed, mint, unit, shown: None, previous_time: 0 } }
/// The price account after the publication of a `flat` round accepted at `now`.
fn shown(r: &Round, now: i64, unit: i8, price: u64, conf: u64, previous_time: i64) -> Vec<u8> {
    PriceV3 { feed: feed(), mint: r.mint, unit, shown: Some((Accepted::flat(r, slot_at(now)), price, conf)), previous_time }.bytes()
}

fn publish_cases(s: &mut Suite) {
    init_ref_cases(s);
    init_price_cases(s);
    exact_cases(s);
    publish_account_cases(s);
}

fn init_ref_cases(s: &mut Suite) {
    s.group = "FEED-INIT";
    let world = World::new();
    let rent = world.rent(224);
    let ix = ix_init_ref(feed(), token(), rent);
    s.stores(&mut world.clone(), "create a mint reference", "Anyone may create it; it holds magic, bump and mint and no history", ix.clone(), &MintRefV1::empty(feed(), token()));
    let to = |k: Address| {
        let mut ix = ix.clone();
        ix.accounts[1].pubkey = k;
        ix
    };
    for (name, k, condition) in [
        ("at the address of another mint", ref_key(feed(), wsol()).0, "the address belongs to WSOL"),
        ("at the address of another FEED", ref_key(successor(), token()).0, "the address belongs to another program"),
        ("at the address of a price account", price_key(feed(), token(), 0).0, "the address belongs to a price account"),
    ] {
        s.refusal(&world, &format!("create a mint reference {name}"), to(k), 1024, condition);
    }
    // A second valid address of the same seeds with a lower bump.
    let bump = ref_key(feed(), token()).1;
    let lower = (0..bump).rev().find_map(|b| Address::create_program_address(&[b"mfix", token().as_ref(), &[b]], &feed()).ok()).expect("a second address");
    s.refusal(&world, "create a mint reference at a lower bump", to(lower), 1024, "only the address with the canonical bump counts");
    s.refusal(&World::ready(), "create a mint reference twice", ix, 1026, "the account exists");
    let mut held = World::holding(&direct(), NOW);
    let again = ix_init_ref(feed(), token(), held.rent(224));
    held.at(NOW + 5_000);
    s.refusal(&held, "create a mint reference over a history", again, 1026, "nobody can reset a mint");
}

fn init_price_cases(s: &mut Suite) {
    s.group = "FEED-INIT";
    let world = World::ready();
    let rent = world.rent(304);
    for unit in [-9i8, 0, 18] {
        let target = price_key(feed(), token(), unit).0;
        let mut world = world.clone();
        s.accepted(&mut world, &format!("create a price account at unit {unit}"), "It shows no price yet: price, times and slots are zero", ix_init_price(feed(), token(), unit, rent), &[])
            .wrote(&world, &[(target, empty_price(feed(), token(), unit).bytes(), "price account")], &[keeper().pubkey()]);
    }
    for unit in [-10i8, 19, 127, -128] {
        s.refusal(&world, &format!("create a price account at unit {unit}"), ix_init_price(feed(), token(), unit, rent), 1019, "the unit is outside -9 to 18");
    }
    let ix = ix_init_price(feed(), token(), 0, rent);
    let with = |i: usize, k: Address| {
        let mut ix = ix.clone();
        ix.accounts[i].pubkey = k;
        ix
    };
    s.refusal(&world, "create a price account at the address of another unit", with(1, price_key(feed(), token(), 1).0), 1024, "the address belongs to unit 1");
    s.refusal(&world, "create a price account at the address of another mint", with(1, price_key(feed(), wsol(), 0).0), 1024, "the address belongs to WSOL");
    s.refusal(&world, "create a price account without a mint reference", ix_init_price(feed(), wsol(), 0, rent), 1025, "the mint has no reference account");
    s.refusal(&world, "create a price account with the reference of another FEED", with(2, ref_key(successor(), token()).0), 1025, "the reference belongs to another FEED program");
    let mut twice = world.clone();
    twice.init_price(feed(), token(), 0);
    s.refusal(&twice, "create a price account twice", ix.clone(), 1026, "the account exists");
    s.group = "FEED-ORDER";
    let mut both = with(2, ref_key(successor(), token()).0);
    both.data[1] = 19;
    s.refusal(&world, "order: unit before mint reference", both, 1019, "a unit out of range and a foreign reference");
    let mut both = with(2, ref_key(successor(), token()).0);
    both.accounts[1].pubkey = price_key(feed(), token(), 1).0;
    s.refusal(&world, "order: mint reference before address", both, 1025, "a foreign reference and a wrong address");
    let mut both = ix.clone();
    put64(&mut both.data, 2, 0);
    s.refusal(&twice, "order: existence before funding", both, 1026, "an existing account and no funding");
    twice.init(feed(), wsol());
    let mut both = ix_publish(feed(), token(), 0);
    both.accounts[1].pubkey = ref_key(feed(), wsol()).0;
    s.refusal(&twice, "order: belonging before history", both, 1024, "a reference of another mint that has no history");
    let mut finer = World::ready();
    finer.init_price(feed(), token(), -9);
    s.refusal(&finer, "order: history before unit", ix_publish(feed(), token(), -9), 1025, "no history yet and the finest unit");
    s.refusal(&twice, "order: address before existence", with(1, ref_key(feed(), wsol()).0), 1024, "a wrong address");
}

fn exact_cases(s: &mut Suite) {
    s.group = "PUBLISH-EXACT";
    // Reference unit and price, price account unit, shown price or code.
    for (name, from, price, unit, result) in [
        ("distance 0", -2i8, 29_990_123u64, -2i8, Ok(29_990_123u64)),
        ("distance 1", -2, 29_990_123, -1, Ok(299_901_230)),
        ("distance 4, the highest price", -2, 99_999_999, 2, Ok(999_999_990_000)),
        ("distance 5, the highest price", -2, 99_999_999, 3, Err(1035)),
        ("distance 5, exactly 10^12", -2, 10_000_000, 3, Ok(1_000_000_000_000)),
        ("distance 5, one atom above 10^12", -2, 10_000_001, 3, Err(1035)),
        ("distance 7", -2, 12_345, 5, Ok(123_450_000_000)),
        ("distance 8, exactly 10^12", -2, 10_000, 6, Ok(1_000_000_000_000)),
        ("distance 8, one atom above 10^12", -2, 10_001, 6, Err(1035)),
        ("distance 9", -2, 10_000, 7, Err(1035)),
        ("distance 27", -9, 10_000, 18, Err(1035)),
        ("distance -1", -2, 29_990_123, -3, Err(1034)),
        ("distance -27", 18, 10_000, -9, Err(1034)),
        ("distance 8 at the coarsest unit", 10, 10_000, 18, Ok(1_000_000_000_000)),
    ] {
        let r = at_unit(from, price, 998);
        let mut world = World::holding(&r, 1_000);
        world.init_price(feed(), token(), unit);
        world.at(1_003);
        let ix = ix_publish(feed(), token(), unit);
        match result {
            Ok(value) => {
                let conf = (price / 1_000) * (value / price);
                s.accepted(&mut world, &format!("publish at {name}"), "Price and confidence are multiplied exactly; time, slots, depths, venues and digest are copied", ix, &[])
                    .wrote(&world, &[(price_key(feed(), token(), unit).0, shown(&r, 1_000, unit, value, conf, 0), "price account")], &[]);
            }
            Err(code) => { s.refusal(&world, &format!("publish at {name}"), ix, code, if code == 1034 { "the account's unit is finer than the reference unit" } else { "the shown price would exceed 10^12, or the distance exceeds 8" }); }
        }
    }
    // Successive publications keep the time of the previous one.
    let (one, two) = (at_unit(-2, 29_990_000, 998), at_unit(-2, 30_010_000, 1_028));
    let mut world = World::holding(&one, 1_000);
    world.init_price(feed(), token(), -1);
    world.must(&[ix_publish(feed(), token(), -1)]);
    world.at(1_030).accept(feed(), &two);
    let price = price_key(feed(), token(), -1).0;
    s.accepted(&mut world, "publish the next reference", "The previous publication time is that of the price shown before", ix_publish(feed(), token(), -1), &[])
        .wrote(&world, &[(price, shown(&two, 1_030, -1, 300_100_000, 300_100, 998), "price account")], &[]);
    let row = s.accepted(&mut world, "publish the same reference again", "Nothing changes, the previous publication time included", ix_publish(feed(), token(), -1), &[]);
    row.check(row.out.changed.is_empty(), "nothing was written").wrote(&world, &[(price, shown(&two, 1_030, -1, 300_100_000, 300_100, 998), "price account")], &[]);
    let far = at_unit(-2, 60_000_000, 1_058);
    world.at(1_060).accept(feed(), &far);
    let row = s.accepted(&mut world, "publish while a price waits for confirmation", "The candidate is never shown", ix_publish(feed(), token(), -1), &[]);
    row.check(row.out.changed.is_empty(), "nothing was written").wrote(&world, &[(price, shown(&two, 1_030, -1, 300_100_000, 300_100, 998), "price account")], &[]);
    // The other markets of the mint stay served whatever the selection is.
    let mut world = World::holding(&two, 1_030);
    for unit in [0, 2] { world.init_price(feed(), token(), unit); }
    s.sequence("publish for markets of different units", "Every unresolved market's unit that is not finer than the reference is served from one reference", |t| {
        for (unit, value, conf) in [(0i8, 3_001_000_000u64, 3_001_000u64), (2, 300_100_000_000, 300_100_000)] {
            t.send(&mut world, &format!("unit {unit}"), ix_publish(feed(), token(), unit), 0);
            t.check(world.data(price_key(feed(), token(), unit).0) == shown(&two, 1_030, unit, value, conf, 0), &format!("unit {unit} shows {value}, byte for byte"));
        }
    });
}

fn publish_account_cases(s: &mut Suite) {
    s.group = "FEED-PUBLISH";
    let r = at_unit(-2, 29_990_000, 998);
    let mut world = World::holding(&r, 1_000);
    for unit in [-1, 0] { world.init_price(feed(), token(), unit); }
    world.init(feed(), wsol());
    world.init_price(feed(), wsol(), -1);
    world.init_price(successor(), token(), -1);
    let ix = ix_publish(feed(), token(), -1);
    let with = |i: usize, k: Address| {
        let mut ix = ix.clone();
        ix.accounts[i].pubkey = k;
        ix
    };
    s.accepted(&mut world.clone(), "publish as anyone", "Publish needs no right: everything shown comes from the accepted reference", ix.clone(), &[]);
    s.refusal(&world, "publish without history", ix_publish(feed(), wsol(), -1), 1025, "the mint has no accepted round");
    for (name, i, k, code, condition) in [
        ("into the price account of another mint", 0usize, price_key(feed(), wsol(), -1).0, 1024u32, "the price account names the reference of WSOL"),
        ("into the price account of another FEED", 0, price_key(successor(), token(), -1).0, 1024, "the price account belongs to another FEED program"),
        ("into a wallet", 0, stranger().pubkey(), 1024, "the price account is a wallet"),
        ("from the reference of another mint", 1, ref_key(feed(), wsol()).0, 1024, "the reference is not the one the price account names"),
        ("from the reference of another FEED", 1, ref_key(successor(), token()).0, 1025, "the reference belongs to another FEED program"),
        ("from a record", 1, record_key(feed(), token(), 1, &[1; 32]).0, 1025, "the account is an observation record"),
    ] {
        s.refusal(&world, &format!("publish {name}"), with(i, k), code, condition);
    }
    s.group = "FEED-ORDER";
    let mut both = world.clone();
    both.patch(price_key(feed(), token(), -1).0, |a| a.data[0] = 0);
    both.patch(ref_key(feed(), token()).0, |a| a.data[0] = 0);
    s.refusal(&both, "order: mint reference before price account", ix.clone(), 1025, "a broken price account and a broken mint reference");
    let mut both = world.clone();
    both.patch(price_key(feed(), token(), -1).0, |a| a.data[0] = 0);
    both.patch(ref_key(feed(), token()).0, |a| a.data[223] = 1);
    s.refusal(&both, "order: reserved bytes of the reference before the price account", ix.clone(), 1020, "a broken price account and a reserved byte in the mint reference");
    s.group = "FEED-PUBLISH";
    let price = price_key(feed(), token(), -1).0;
    type Change = Box<dyn Fn(&mut Account)>;
    let set = |at: usize, v: u8| -> Change { Box::new(move |a: &mut Account| a.data[at] = v) };
    for (name, change, code, condition) in [
        ("layout version 2", set(288, 2), 1031u32, "the account has another layout version"),
        ("another discriminator", set(0, 0), 1024, "the discriminator is wrong"),
        ("another size", Box::new(|a: &mut Account| { a.data.pop(); }) as Change, 1024, "the account is one byte short"),
        ("another bump", Box::new(|a| a.data[233] ^= 1), 1024, "the stored bump does not give the address"),
        ("another unit", set(232, 0), 1024, "the stored unit does not give the address"),
        ("another reference address", Box::new(|a| a.data[136] ^= 1), 1024, "the stored reference address is not that of account 1"),
        ("an unknown flag", set(238, 2), 1020, "the price account carries flag bit 1"),
    ] {
        let mut broken = world.clone();
        broken.patch(price, change);
        s.refusal(&broken, &format!("publish into a price account with {name}"), ix.clone(), code, condition);
    }
    s.sequence("publish refuses every nonzero reserved byte", "Each reserved byte of a price account (168 to 199, 239 to 263, 290 to 303) and of its mint reference (212 to 223) is checked", |t| {
        let reference = ref_key(feed(), token()).0;
        for (k, at) in (168..200).chain(239..264).chain(290..304).map(|at| (price, at)).chain((212..224).map(|at| (reference, at))) {
            let mut broken = world.clone();
            broken.patch(k, |a| a.data[at] = 1);
            t.send(&mut broken, &format!("byte {at}"), ix.clone(), 1020);
        }
    });
}
