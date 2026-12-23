// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Verifier's other operations: AssertReleaseV1 at a proposal, AssertOperatingV1 behind
// RecommendMarket and AssertResolvedV1 behind MarkResolved. The Register is real.

fn ix_assert_release() -> Instruction {
    let mut data = vec![1u8, 1, 0];
    data.extend(SCHEMA.to_le_bytes());
    data.push(3);
    verifier_ix(data, vec![wrapper(), feed(), quote(), vault(), dex(), core(), adapter_program(), matcher_program()])
}
fn ix_assert_operating(world: &World, p: &Pool) -> Instruction {
    verifier_ix(vec![2], vec![world.head(), p.market, p.portfolio, p.matcher, p.adapter, price_key(p.site.mint, p.unit), ref_key(p.site.mint), p.key])
}
fn ix_assert_resolved(world: &World, p: &Pool) -> Instruction { verifier_ix(vec![3], vec![world.head(), p.market, p.key]) }
fn ix_recommend_pool(world: &World, p: &Pool) -> Instruction {
    let s = &p.site;
    Instruction { program_id: register(), data: vec![11], accounts: vec![rs(operator().pubkey()), r(config_key()), w(slot_key(s.mint)), r(s.record().0), r(verifier()), r(world.head()),
        r(p.market), r(p.portfolio), r(p.matcher), r(p.adapter), r(price_key(s.mint, p.unit)), r(ref_key(s.mint)), r(p.key)] }
}

/// The number 0x44454144 as Core stores it.
const CLOSED: &[u8; 4] = b"DAED";

fn operation_cases(s: &mut Suite) {
    release_cases(s);
    operating_cases(s);
    resolved_cases(s);
}

fn shapes(s: &mut Suite, world: &World, ix: &Instruction) {
    let of = instruction_name(ix);
    s.code(world, &format!("{of}: one data byte more"), edited(ix, |d, _| d.push(0)), &[], 1300, "the data has one length");
    s.code(world, &format!("{of}: one account fewer"), edited(ix, |_, a| { a.pop(); }), &[], 1300, "the account list has one length");
    s.code(world, &format!("{of}: one account more"), edited(ix, |_, a| a.push(r(SYSTEM))), &[], 1300, "the account list has one length");
    s.code(world, &format!("{of}: a repeated account"), edited(ix, |_, a| a[2] = a[1].clone()), &[], 1300, "every account appears once");
    s.code(world, &format!("{of}: a writable account"), edited(ix, |_, a| a[1].is_writable = true), &[], 1329, "the Verifier takes no writable account");
    s.code(world, &format!("{of}: a signing account"), edited(ix, |_, a| a[0] = rs(operator().pubkey())), &[&operator()], 1329, "the Verifier takes no signing account");
}

fn release_cases(s: &mut Suite) {
    s.group = "VER-RELEASE";
    let mut world = World::programs(&[]);
    world.must(&[ix_initialize(&world, TARGET, FEE_BPS)], &[&bootstrap()]);
    let propose = |world: &World| ix_propose(world, wrapper(), release_key(1));
    let mut proposed = world.clone();
    let ix = propose(&world);
    s.case(&mut proposed, "a proposal of the real bundle", "The Register proposes a release whose DEX and vault the Verifier accepts; instruction 0 sets the compute limit", &[compute_limit(1_400_000), ix], &[&operator(), &opener()], Expect::Ok, "");
    let ix = ix_assert_release();
    s.accepted(&mut world.clone(), "bundle: the bundle", "Accepted when called directly", ix.clone(), &[]);
    shapes(s, &world, &ix);
    s.code(&world, "bundle: two components", edited(&ix, |d, a| { d[11] = 2; a.pop(); }), &[], 1370, "a bundle of this schema has three components");
    s.code(&world, "bundle: four components", edited(&ix, |d, a| { d[11] = 4; a.push(r(SYSTEM)); }), &[], 1370, "a bundle of this schema has three components");
    s.code(&world, "bundle: Verifier interface 2", edited(&ix, |d, _| d[1] = 2), &[], 1327, "this Verifier implements interface 1");
    s.code(&world, "bundle: schema 2", edited(&ix, |d, _| d[3] = 2), &[], 1328, "this Verifier implements schema 1");
    s.code(&world, "bundle: components in another order", edited(&ix, |_, a| a.swap(5, 6)), &[], 1339, "the first component is not the DEX's program");
    s.code(&world, "bundle: bundle with another quote mint", edited(&ix, |_, a| a[2] = r(key(ids::SOURCE_QUOTE_MINT))), &[], 1340, "the DEX has another quote mint");
    s.code(&world, "bundle: bundle with another vault", edited(&ix, |_, a| a[3] = r(quote_of("alice"))), &[], 1340, "the DEX has another vault");
    #[rustfmt::skip]
    let broken: [(&str, Address, usize, &[u8], u32); 12] = [
        ("DEX with another magic", dex(), 0, b"X", 1339), ("DEX with a byte after its magic", dex(), 4, &[1], 1339), ("DEX with nine decimals", dex(), 6, &[9], 1340), ("DEX with the other freeze setting", dex(), 7, &[0], 1340), ("DEX with a freeze setting of two", dex(), 7, &[2], 1340),
        ("vault not initialised", vault(), 108, &[0], 1346), ("frozen vault", vault(), 108, &[2], 1346), ("vault of another mint", vault(), 0, &[1, 2], 1526), ("vault under another authority", vault(), 32, &[1, 2], 1570),
        ("vault with a delegate", vault(), 72, &[1], 1527), ("vault with a close authority", vault(), 129, &[1], 1528), ("vault with a delegate tag in its last byte", vault(), 75, &[1], 1527),
    ];
    for (name, k, offset, bytes, code) in broken {
        let world = overwritten(&world, k, offset, bytes);
        s.code(&world, &format!("bundle: {name}"), ix.clone(), &[], code, name);
        s.case(&mut world.clone(), &format!("proposal: {name}"), "Register.ProposeRelease is refused; instruction 0 sets the compute limit", &[compute_limit(1_400_000), propose(&world)], &[&operator(), &opener()],
            if [1346, 1526].contains(&code) { Expect::Code("Register", 1230) } else { Expect::Code("Verifier", code) },
            "the Register checks the vault's state and mint itself and passes the Verifier's refusal on");
    }
    bundle_order(s, &world, &ix);
    freeze_setting(s);
    for (name, k, code) in [("DEX", dex(), 1339), ("vault", vault(), 1346)] {
        let original = world.sim.get_account(&k).unwrap();
        let mut foreign = world.clone();
        foreign.sim.set_constructed(k, Account { owner: third_party(), ..original.clone() });
        s.code(&foreign, &format!("bundle: {name} of another program"), ix.clone(), &[], code, &format!("the {name} belongs to another program"));
        let mut longer = world.clone();
        longer.sim.set_constructed(k, Account { data: [&original.data[..], &[0]].concat(), lamports: original.lamports + world.rent(1), ..original });
        s.code(&longer, &format!("bundle: {name} one byte longer"), ix.clone(), &[], code, &format!("the {name} has another size"));
    }
}

/// Section 15.4, order of AssertReleaseV1: each condition is broken together with the next one.
fn bundle_order(s: &mut Suite, world: &World, ix: &Instruction) {
    s.group = "VER-ORDER";
    type Break = fn(&mut World, &mut Instruction);
    fn byte(world: &mut World, k: Address, at: usize, value: u8) { world.patch(k, |a| { assert_ne!(a.data[at], value); a.data[at] = value; }); }
    #[rustfmt::skip]
    let steps: [(&str, u32, Break); 13] = [
        ("data length", 1300, |_, ix| ix.data.push(0)),
        ("component count", 1370, |_, ix| ix.data[11] = 4),
        ("account count", 1300, |_, ix| ix.accounts.push(r(SYSTEM))),
        ("repeated account", 1300, |_, ix| ix.accounts[7] = ix.accounts[6].clone()),
        ("interface", 1327, |_, ix| ix.data[1] = 2),
        ("schema", 1328, |_, ix| ix.data[3] = 2),
        ("DEX form", 1339, |w, _| byte(w, dex(), 0, 0)),
        ("DEX collateral", 1340, |w, _| byte(w, dex(), 7, 0)),
        ("vault state", 1346, |w, _| byte(w, vault(), 108, 2)),
        ("vault mint", 1526, |w, _| byte(w, vault(), 0, 1)),
        ("vault authority", 1570, |w, _| byte(w, vault(), 32, 1)),
        ("vault delegate", 1527, |w, _| byte(w, vault(), 72, 1)),
        ("vault close authority", 1528, |w, _| byte(w, vault(), 129, 1)),
    ];
    for pair in steps.windows(2) {
        let [(first, code, break_first), (next, _, break_next)] = pair else { unreachable!() };
        let (mut world, mut ix) = (world.clone(), ix.clone());
        break_first(&mut world, &mut ix);
        break_next(&mut world, &mut ix);
        s.code(&world, &format!("bundle order: {first} before {next}"), ix, &[], *code, &format!("{first} and {next} are both wrong"));
    }
    prefix_order(s, world, ix, "release", 7, ("data length", |ix| ix.data.push(0)), &[("interface", |ix| ix.data[1] = 2), ("schema", |ix| ix.data[3] = 2)]);
    s.code(world, "release prefix: component count before privilege", edited(ix, |d, a| { d[11] = 4; a[0].is_writable = true; }), &[], 1370, "four components and a writable account");
    s.group = "VER-RELEASE";
}

/// The freeze setting is compiled into the Verifier and has to match the DEX in both directions.
fn freeze_setting(s: &mut Suite) {
    let mut world = World::without_dex(&[], true);
    let without = world.ix_init_dex(0);
    s.refused(&world, "Core: setting 0 over a mint with a freeze authority", without, &[], Expect::Code("Core", 103), "Core opens a DEX over such a mint only with the setting 1");
    let with = world.ix_init_dex(1);
    s.accepted(&mut world, "Core: setting 1 over a mint with a freeze authority", "The DEX every other case uses", with, &[]);
    const PLAIN: &[(&str, &str)] = &[("VERIFIER", "VERIFIER_NO_FREEZE")];
    for (name, programs, collateral, accepted) in [
        ("setting 1 at a Verifier for 1", &[][..], LIKE_USDC, true),
        ("setting 0 at a Verifier for 1", &[], WITHOUT_FREEZE, false),
        ("setting 0 at a Verifier for 0", PLAIN, WITHOUT_FREEZE, true),
        ("setting 1 at a Verifier for 0", PLAIN, LIKE_USDC, false),
    ] {
        let mut world = World::programs_over(programs, collateral);
        world.must(&[ix_initialize(&world, TARGET, FEE_BPS)], &[&bootstrap()]);
        let ix = ix_propose(&world, wrapper(), release_key(1));
        let (expect, condition) = if accepted { (Expect::Ok, "") } else { (Expect::Code("Verifier", 1340), "the DEX has the other freeze setting than the release") };
        s.case(&mut world, &format!("proposal: {name}"), "A release is proposed only with a DEX whose freeze setting is the one its Verifier was built for; instruction 0 sets the compute limit", &[compute_limit(1_400_000), ix], &[&operator(), &opener()], expect, condition);
    }
    let mut world = World::programs(&[]);
    world.must(&[ix_initialize(&world, TARGET, FEE_BPS)], &[&bootstrap()]);
    world.freeze(vault());
    s.code(&world, "bundle: the issuer froze the vault", ix_assert_release(), &[], 1346, "the vault is frozen");
    world.thaw(vault());
    s.accepted(&mut world, "bundle: the issuer thawed the vault", "A thaw restores the state", ix_assert_release(), &[]);
}

fn operating_cases(s: &mut Suite) {
    s.group = "VER-OPERATING";
    let mut world = World::graduated();
    let p = Pool::new(site_a(), 1);
    let ix = ix_assert_operating(&world, &p);
    s.accepted(&mut world.clone(), "operating: a fresh market", "Accepted when called directly", ix.clone(), &[]);
    let recommend = ix_recommend_pool(&world, &p);
    let row = s.case(&mut world, "RecommendMarket", "The Register recommends a market the Verifier finds operating", &[recommend], &[&operator()], Expect::Ok, "");
    row.check(row.out.calls == ["Verifier"], "the Register called the Verifier once");
    shapes(s, &world, &ix);
    let keys: Vec<Address> = ix.accounts.iter().map(|a| a.pubkey).collect();
    #[rustfmt::skip]
    let broken: &[(&str, usize, usize, &[u8], u32)] = &[
        ("release: another magic", 0, 0, b"X", 1301), ("release: another Verifier", 0, 96, &[9], 1372), ("release: interface 2", 0, 18, &[2], 1327), ("release: schema 2", 0, 512, &[2], 1328), ("release: four components", 0, 26, &[4], 1370),
        ("release: another Wrapper", 0, 64, &[1, 2], 1348), ("pool: another magic", 7, 0, b"X", 1397), ("pool: another release", 7, 432, &[1, 2], 1513), ("pool: another market", 7, 112, &[1, 2], 1503),
        ("pool: another portfolio", 7, 144, &[1, 2], 1504), ("pool: another matcher context", 7, 176, &[1, 2], 1505), ("pool: another adapter state", 7, 208, &[1, 2], 1506),
        ("pool: another price account", 7, 240, &[1, 2], 1507), ("pool: another mint reference", 7, 272, &[1, 2], 1508), ("pool: another mint", 7, 16, &[1, 2], 1377),
        ("market: another magic", 1, 0, b"X", 1303), ("market: in wind-down", 1, 4, &[1], 1343), ("market: resolved", 1, 4, &[2], 1343), ("market: updated in a later slot", 1, 88, &[0xff; 8], 1395),
        ("matcher: another magic", 3, 0, b"X", 1388), ("portfolio: another magic", 2, 0, b"X", 1315), ("portfolio: another matcher context", 2, 112, &[1, 2], 1320),
        ("matcher: paused", 3, 168, &[1], 1344), ("matcher: exit request past its unlock slot", 3, 320, &[1], 1396), ("portfolio: no capital", 2, 88, &[0; 8], 1345),
        ("price account: another magic", 5, 0, &[0], 1376), ("price account: another mint reference", 5, 136, &[1, 2], 1529), ("price account: another round", 5, 264, &[1, 2], 1368),
        ("mint reference: another magic", 6, 0, b"X", 1378), ("mint reference: another bump", 6, 8, &[1], 1379), ("mint reference: no history", 6, 9, &[0], 1525), ("mint reference: another time", 6, 64, &[9], 1381),
        ("price account: signed in a later slot", 5, 208, &[0xff; 8], 1383),
    ];
    for (name, account, offset, bytes, code) in broken {
        s.code(&overwritten(&world, keys[*account], *offset, bytes), &format!("operating: {name}"), ix.clone(), &[], *code, name);
    }
    for (name, account, code) in [("release", 0, 1301), ("market", 1, 1303), ("portfolio", 2, 1315), ("matcher context", 3, 1388), ("price account", 5, 1355), ("mint reference", 6, 1378), ("pool", 7, 1348)] {
        let mut world = world.clone();
        world.patch(keys[account], |a| a.owner = third_party());
        s.code(&world, &format!("operating: {name} of another program"), ix.clone(), &[], code, &format!("the {name} belongs to another program"));
    }
    let (slot, now) = world.now();
    let leaving = |unlock: u64| {
        let mut world = world.clone();
        world.patch(p.matcher, |a| words(&mut a.data, &[(320, 7), (328, unlock)]));
        world
    };
    s.accepted(&mut leaving(slot + 1), "operating: an exit request before its unlock slot", "A requested exit counts from its unlock slot on", ix.clone(), &[]);
    s.code(&leaving(slot), "operating: an exit request at its unlock slot", ix.clone(), &[], 1396, "the pool may leave in this slot");
    let armed = |at: i64| {
        let mut world = world.clone();
        world.patch(ref_key(p.site.mint), |a| { a.data[13] = 1; put(&mut a.data, 136, &at.to_le_bytes()); });
        world
    };
    s.code(&armed(now - 1_199), "operating: a movement limit armed 1,199 s ago", ix.clone(), &[], 1361, "the movement limit is armed");
    s.accepted(&mut armed(now - 1_200), "operating: a movement limit armed 1,200 s ago", "An arming ends after 1,200 s", ix.clone(), &[]);

    // The clock passes the bounds; for the market's age the publisher goes on.
    let at = |slots: u64, seconds: i64| { let mut world = world.clone(); world.clock(slot + slots, now + seconds); world };
    s.accepted(&mut at(MARKET_PRICE_AGE_SLOTS, 60), "operating: at both age limits", "Both bounds themselves are accepted", ix.clone(), &[]);
    s.code(&at(100, 61), "operating: a round 61 s old", ix.clone(), &[], 1384, "the observation is 61 s old");
    let mut later = world.clone();
    later.clock(slot + MARKET_PRICE_AGE_SLOTS + 1, now + 60);
    let round = later.round(p.site.mint, 0, 5_000_000);
    later.deliver(&round);
    later.must(&[ix_publish(p.site.mint, 1)], &[]);
    s.code(&later, "operating: a market one slot too long without a price", ix.clone(), &[], 1395, "Core took no price for one slot more than the limit");
    s.refused(&later, "RecommendMarket of such a market", ix_recommend_pool(&later, &p), &[&operator()], Expect::Code("Verifier", 1395), "the Register passes the Verifier's refusal on");
    let mut refreshed = later.clone();
    refreshed.patch_u64(p.market, 88, slot + MARKET_PRICE_AGE_SLOTS + 1);
    s.accepted(&mut refreshed, "operating: the same market with a new price", "Only the market's age had been in the way", ix.clone(), &[]);
    let mut behind = world.clone();
    behind.clock(slot + MARKET_PRICE_AGE_SLOTS + 1, now + 20);
    behind.patch_u64(p.market, 88, slot + MARKET_PRICE_AGE_SLOTS + 1);
    s.code(&behind, "operating: a signature one slot too old", ix.clone(), &[], 1365, "the signed slot is one slot beyond the limit");
    let mut ended = world.clone();
    ended.end_market(&p);
    s.code(&ended, "operating: the market after its resolution", ix, &[], 1343, "Core has resolved the market");
}

fn resolved_cases(s: &mut Suite) {
    s.group = "VER-RESOLVED";
    let world = World::graduated();
    let p = Pool::new(site_a(), 1);
    let ix = ix_assert_resolved(&world, &p);
    let release = world.head();
    s.code(&world, "resolved: an active market", ix.clone(), &[], 1364, "the market trades");
    s.refused(&world, "MarkResolved of an active market", ix_mark_resolved(&site_a(), release, p.market, p.key), &[], Expect::Code("Verifier", 1364), "the Register passes the Verifier's refusal on");
    let mut ended = world.clone();
    ended.end_market(&p);
    s.accepted(&mut ended.clone(), "resolved: a market Core has resolved", "The first terminal form", ix.clone(), &[]);
    shapes(s, &ended, &ix);
    #[rustfmt::skip]
    let broken: &[(&str, usize, usize, &[u8], u32)] = &[
        ("release: another magic", 0, 0, b"X", 1301), ("release: another Verifier", 0, 96, &[9], 1372), ("pool: another magic", 2, 0, b"X", 1397), ("pool: another market", 2, 112, &[1, 2], 1503), ("pool: another release", 2, 432, &[1, 2], 1513),
        ("market: in wind-down", 1, 4, &[1], 1364), ("market: an unknown status", 1, 4, &[3], 1364), ("market: another magic", 1, 0, b"X", 1364),
    ];
    let keys = [release, p.market, p.key];
    for (name, account, offset, bytes, code) in broken {
        s.code(&overwritten(&ended, keys[*account], *offset, bytes), &format!("resolved: {name}"), ix.clone(), &[], *code, name);
    }
    for (name, account, code) in [("release", 0, 1301), ("pool", 2, 1348)] {
        let mut world = ended.clone();
        world.patch(keys[account], |a| a.owner = third_party());
        s.code(&world, &format!("resolved: {name} of another program"), ix.clone(), &[], code, &format!("the {name} belongs to another program"));
    }
    let with = |data: Vec<u8>, owner: Address, lamports: u64| { let mut world = world.clone(); world.sim.set_constructed(p.market, Account { lamports, data, owner, executable: false, rent_epoch: 0 }); world };
    let minimum = world.rent(464);
    for (name, data, owner) in [("a closed market still owned by Core", [&CLOSED[..], &[0; 460]].concat(), core()), ("a closed market shrunk to its marker", CLOSED.to_vec(), core()),
                                ("an address used by another program", b"MKTP".to_vec(), third_party()), ("an address that holds only lamports", vec![], SYSTEM)] {
        s.accepted(&mut with(data, owner, minimum), &format!("resolved: {name}"), "A terminal form in which no market field is read", ix.clone(), &[]);
    }
    s.accepted(&mut with(vec![], SYSTEM, 0), "resolved: an empty address", "The closed account has disappeared", ix.clone(), &[]);
    let mut short = ended.data(p.market);
    short.pop();
    for (name, data) in [("a resolved market of another size", short), ("three bytes of Core", CLOSED[..3].to_vec()), ("an empty account of Core", vec![])] {
        s.code(&with(data, core(), minimum), &format!("resolved: {name}"), ix.clone(), &[], 1364, "neither a resolved nor a closed market");
    }
}
