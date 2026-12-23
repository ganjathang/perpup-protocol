// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Direct calls of the Verifier on the accounts a real graduation left, with the data the Curve
// built for it: each condition of section 9.1 broken on its own.

/// Positions in the account list of AssertGraduationV1.
mod at {
    pub const RELEASE: usize = 0; pub const PRICE: usize = 1; pub const POOL: usize = 2; pub const DEX: usize = 3; pub const VAULT: usize = 4; pub const MARKET: usize = 5;
    pub const PORTFOLIO: usize = 6; pub const MATCHER: usize = 7; pub const ADAPTER: usize = 8; pub const REFERENCE: usize = 9; pub const DEPOSIT: usize = 10;
    pub const SHARE: usize = 11; pub const RELEASE_ESCROW: usize = 12; pub const FEE: usize = 13;
}

fn verifier_ix(data: Vec<u8>, accounts: Vec<Address>) -> Instruction {
    Instruction { program_id: verifier(), accounts: accounts.into_iter().map(r).collect(), data }
}

/// The accounts of the call in their order, by name.
fn asserted(world: &World, p: &Pool) -> [(Address, &'static str); 14] {
    [(world.head(), "release"), (price_key(p.site.mint, p.unit), "price account"), (p.key, "pool"), (dex(), "DEX"), (vault(), "vault"), (p.market, "market"),
     (p.portfolio, "portfolio"), (p.matcher, "matcher context"), (p.adapter, "adapter state"), (ref_key(p.site.mint), "mint reference"), (p.deposit_escrow, "deposit escrow"),
     (p.share_escrow, "share escrow"), (p.release_escrow, "release escrow"), (p.fee_escrow, "fee escrow")]
}
/// The call that FinalizeHandoverV1 made for the graduated curve (section 9.1).
fn ix_assert_graduation(world: &World, p: &Pool) -> Instruction {
    let c = world.curve(&p.site);
    let mut d = vec![0u8];
    for v in [u64_at(&world.data(p.portfolio), 88), c.u(crv::BUFFER_PAID), c.u(crv::SUPPLY)] { d.extend(v.to_le_bytes()); }
    for k in [p.site.mint, p.site.key, c.key(crv::SHARES)] { d.extend(k.as_ref()); }
    d.extend(p.site.epoch.to_le_bytes());
    d.extend(c.nonce().to_le_bytes());
    for k in [p.reserve_receiver, p.fee_escrow] { d.extend(k.as_ref()); }
    d.extend(&c.0[crv::PRE_STATE..crv::PRE_STATE + 32]);
    d.extend(u64::from(p.unit as u8).to_le_bytes());
    d.push(10);
    d.extend(&p.bumps[2..]);
    assert_eq!(d.len(), 240);
    verifier_ix(d, asserted(world, p).iter().map(|(k, _)| *k).collect())
}

/// A change of one account's content; the accounts are those of `asserted`.
type Break = (usize, usize, &'static [u8]);

fn verifier_cases(s: &mut Suite) {
    s.group = "VER-GRADUATION";
    let world = World::graduated();
    let p = Pool::new(site_a(), 1);
    let ix = ix_assert_graduation(&world, &p);
    let keys = asserted(&world, &p);
    s.accepted(&mut world.clone(), "the graduated accounts", "The Verifier accepts what the graduation left, called directly", ix.clone(), &[]);

    broken_accounts(s, &world, &ix, &keys);
    broken_data(s, &world, &ix);
    evidence_bounds(s, &world, &ix, &p);
    call_shape(s, &world, &ix);
    foreign_accounts(s, &world, &ix, &keys);
    order_of_checks(s, &world, &ix);
}

/// Bytes written over an account, and the code of the condition they break.
#[rustfmt::skip]
const BROKEN: &[(&str, Break, u32)] = &[
    ("release: another magic", (at::RELEASE, 0, b"PUREL003"), 1301),
    ("release: another Verifier", (at::RELEASE, 96, &[9]), 1372),
    ("release: Verifier interface 2", (at::RELEASE, 18, &[2]), 1327),
    ("release: schema 2", (at::RELEASE, 512, &[2]), 1328),
    ("release: four components", (at::RELEASE, 26, &[4]), 1370),
    ("release: another policy", (at::RELEASE, 416, &[0, 0]), 1326),
    ("release: another DEX", (at::RELEASE, 256, &[1, 2]), 1305),
    ("release: another vault", (at::RELEASE, 224, &[1, 2]), 1394),
    ("market: another magic", (at::MARKET, 0, b"DEAD"), 1303),
    ("market: in wind-down", (at::MARKET, 4, &[1]), 1304),
    ("market: another DEX", (at::MARKET, 16, &[1, 2]), 1305),
    ("market: another oracle authority", (at::MARKET, 48, &[1, 2]), 1306),
    ("market: another reward recipient", (at::MARKET, 312, &[1, 2]), 1313),
    ("market: not created in this slot", (at::MARKET, 88, &[0]), 1330),
    ("market: price one atom higher", (at::MARKET, 80, &[0x81]), 1307),
    ("market: front limit", (at::MARKET, 6, &[1]), 1386),
    ("market: exit window", (at::MARKET, 104, &[1]), 1386),
    ("market: staleness", (at::MARKET, 112, &[0x29]), 1386),
    ("market: initial margin", (at::MARKET, 128, &[7]), 1386),
    ("market: maintenance margin", (at::MARKET, 136, &[0]), 1386),
    ("market: liquidation fee", (at::MARKET, 144, &[0]), 1386),
    ("market: trading fee", (at::MARKET, 152, &[0]), 1386),
    ("market: move limit", (at::MARKET, 160, &[0]), 1386),
    ("market: smallest maintenance margin", (at::MARKET, 296, &[0]), 1386),
    ("market: funding switched on", (at::MARKET, 344, &[1]), 1386),
    ("market: ceiling one unit higher", (at::MARKET, 168, &[0x56]), 1360),
    ("market: realised pool", (at::MARKET, 176, &[1]), 1309),
    ("market: insurance", (at::MARKET, 184, &[1]), 1309),
    ("market: open interest", (at::MARKET, 208, &[1]), 1309),
    ("market: active legs", (at::MARKET, 288, &[1]), 1309),
    ("market: accrued reward", (at::MARKET, 304, &[1]), 1309),
    ("market: fronted insurance", (at::MARKET, 360, &[1]), 1309),
    ("market: long socialisation index", (at::MARKET, 240, &[1]), 1331),
    ("market: short socialisation index", (at::MARKET, 248, &[1]), 1331),
    ("market: long funding index", (at::MARKET, 256, &[1]), 1331),
    ("market: short funding index", (at::MARKET, 264, &[1]), 1331),
    ("market: premium average", (at::MARKET, 352, &[1]), 1331),
    ("market: bad debt paid before", (at::MARKET, 456, &[1]), 1332),
    ("market: wind-down slot", (at::MARKET, 96, &[1]), 1385),
    ("market: resolution price", (at::MARKET, 272, &[1]), 1385),
    ("market: resolution divisor", (at::MARKET, 280, &[1]), 1385),
    ("market: first reserved byte", (at::MARKET, 5, &[1]), 1333),
    ("market: reserved word", (at::MARKET, 120, &[1]), 1333),
    ("market: buffer one atom higher", (at::MARKET, 400, &[1]), 1310),
    ("market: a buffer authority", (at::MARKET, 408, &[1]), 1311),
    ("market: an insurance authority", (at::MARKET, 368, &[1]), 1312),
    ("portfolio: another magic", (at::PORTFOLIO, 0, &[0]), 1315),
    ("portfolio: another DEX", (at::PORTFOLIO, 24, &[1, 2]), 1387),
    ("portfolio: another owner", (at::PORTFOLIO, 56, &[1, 2]), 1316),
    ("portfolio: capital one atom higher", (at::PORTFOLIO, 88, &[1]), 1317),
    ("portfolio: locked margin", (at::PORTFOLIO, 16, &[1]), 1318),
    ("portfolio: maintenance margin", (at::PORTFOLIO, 96, &[1]), 1318),
    ("portfolio: initial margin", (at::PORTFOLIO, 104, &[1]), 1318),
    ("portfolio: a leg", (at::PORTFOLIO, 4, &[1]), 1319),
    ("portfolio: a byte of the last leg", (at::PORTFOLIO, 975, &[1]), 1319),
    ("portfolio: another matcher context", (at::PORTFOLIO, 112, &[1, 2]), 1320),
    ("portfolio: padding", (at::PORTFOLIO, 5, &[1]), 1334),
    ("portfolio: a number", (at::PORTFOLIO, 8, &[1]), 1334),
    ("matcher: another magic", (at::MATCHER, 0, &[0]), 1388),
    ("matcher: another portfolio", (at::MATCHER, 80, &[1, 2]), 1322),
    ("matcher: another DEX", (at::MATCHER, 112, &[1, 2]), 1322),
    ("matcher: another market", (at::MATCHER, 176, &[9]), 1322),
    ("matcher: another Core", (at::MATCHER, 272, &[1, 2]), 1322),
    ("matcher: another price account", (at::MATCHER, 424, &[1, 2]), 1322),
    ("matcher: another feed owner", (at::MATCHER, 456, &[1, 2]), 1322),
    ("matcher: another feed id", (at::MATCHER, 488, &[1, 2]), 1336),
    ("matcher: spread", (at::MATCHER, 144, &[16]), 1389),
    ("matcher: reducing spread", (at::MATCHER, 152, &[4]), 1389),
    ("matcher: skew", (at::MATCHER, 160, &[17]), 1389),
    ("matcher: paused", (at::MATCHER, 168, &[1]), 1389),
    ("matcher: two markets", (at::MATCHER, 169, &[2]), 1389),
    ("matcher: impact", (at::MATCHER, 240, &[9]), 1389),
    ("matcher: confidence multiplier", (at::MATCHER, 248, &[0]), 1389),
    ("matcher: utilisation", (at::MATCHER, 256, &[0]), 1389),
    ("matcher: volatility multiplier", (at::MATCHER, 266, &[0]), 1389),
    ("matcher: cooldown", (at::MATCHER, 304, &[0]), 1389),
    ("matcher: feed id not pinned", (at::MATCHER, 385, &[0]), 1389),
    ("matcher: price age", (at::MATCHER, 408, &[61]), 1389),
    ("matcher: price confidence", (at::MATCHER, 416, &[0]), 1389),
    ("matcher: smallest margin", (at::MATCHER, 560, &[0]), 1389),
    ("matcher: inventory one unit higher", (at::MATCHER, 392, &[0x2b]), 1323),
    ("matcher: order size one unit higher", (at::MATCHER, 400, &[0x08]), 1323),
    ("matcher: a status", (at::MATCHER, 4, &[1]), 1335),
    ("matcher: a quote", (at::MATCHER, 16, &[1]), 1335),
    ("matcher: a second market", (at::MATCHER, 184, &[1]), 1335),
    ("matcher: another start", (at::MATCHER, 312, &[0]), 1335),
    ("matcher: an exit request", (at::MATCHER, 320, &[1]), 1335),
    ("matcher: fills", (at::MATCHER, 336, &[1]), 1335),
    ("matcher: another reward slot", (at::MATCHER, 368, &[0]), 1335),
    ("matcher: smallest equity", (at::MATCHER, 376, &[1]), 1335),
    ("matcher: last price", (at::MATCHER, 520, &[0]), 1335),
    ("matcher: a quoted slot", (at::MATCHER, 528, &[1]), 1335),
    ("matcher: flow average", (at::MATCHER, 540, &[0]), 1335),
    ("matcher: inventory", (at::MATCHER, 544, &[1]), 1335),
    ("matcher: the last byte", (at::MATCHER, 1855, &[1]), 1335),
    ("adapter: another magic", (at::ADAPTER, 0, &[0]), 1391),
    ("adapter: another oracle bump", (at::ADAPTER, 4, &[1]), 1375),
    ("adapter: another Core", (at::ADAPTER, 8, &[1, 2]), 1325),
    ("adapter: another market", (at::ADAPTER, 40, &[1, 2]), 1325),
    ("adapter: another price account", (at::ADAPTER, 72, &[1, 2]), 1325),
    ("adapter: another feed owner", (at::ADAPTER, 128, &[1, 2]), 1325),
    ("adapter: another feed id", (at::ADAPTER, 160, &[1, 2]), 1325),
    ("adapter: another format", (at::ADAPTER, 5, &[0]), 1392),
    ("adapter: a quote format", (at::ADAPTER, 6, &[1]), 1392),
    ("adapter: feed id not pinned", (at::ADAPTER, 7, &[0]), 1392),
    ("adapter: price age", (at::ADAPTER, 104, &[61]), 1392),
    ("adapter: price confidence", (at::ADAPTER, 112, &[0]), 1392),
    ("adapter: funding", (at::ADAPTER, 120, &[1]), 1392),
    ("adapter: smoothing", (at::ADAPTER, 288, &[1]), 1392),
    ("adapter: deviation limit", (at::ADAPTER, 304, &[1]), 1392),
    ("adapter: a quote feed", (at::ADAPTER, 192, &[1]), 1337),
    ("adapter: a smoothed price", (at::ADAPTER, 296, &[1]), 1337),
    ("DEX: another magic", (at::DEX, 0, &[0]), 1339),
    ("DEX: another quote mint", (at::DEX, 8, &[1, 2]), 1340),
    ("DEX: another vault", (at::DEX, 40, &[1, 2]), 1340),
    ("DEX: other decimals", (at::DEX, 6, &[9]), 1340),
    ("DEX: the other freeze setting", (at::DEX, 7, &[0]), 1340),
    ("DEX: one market more", (at::DEX, 72, &[3]), 1341),
    ("DEX: no market", (at::DEX, 72, &[0]), 1341),
    ("DEX: vault balance below the deposit", (at::DEX, 88, &[0; 8]), 1342),
    ("DEX: capital below the reserve", (at::DEX, 96, &[0; 8]), 1342),
    ("DEX: buffers below the buffer", (at::DEX, 128, &[0; 8]), 1342),
    ("DEX: vault balance one atom higher", (at::DEX, 88, &[1]), 1347),
    ("DEX: insurance", (at::DEX, 104, &[1]), 1347),
    ("vault: frozen", (at::VAULT, 108, &[2]), 1346),
    ("vault: another mint", (at::VAULT, 0, &[1, 2]), 1526),
    ("vault: another authority", (at::VAULT, 32, &[1, 2]), 1570),
    ("vault: one atom short", (at::VAULT, 64, &503_999_999u64.to_le_bytes()), 1571),
    ("vault: a delegate", (at::VAULT, 72, &[1]), 1527),
    ("vault: a close authority", (at::VAULT, 129, &[1]), 1528),
    ("pool: another magic", (at::POOL, 0, b"PUPOOL01"), 1397),
    ("pool: another bump", (at::POOL, 8, &[1]), 1373),
    ("pool: another reward bump", (at::POOL, 9, &[1]), 1374),
    ("pool: another mint", (at::POOL, 16, &[1, 2]), 1500),
    ("pool: another curve", (at::POOL, 48, &[1, 2]), 1501),
    ("pool: another share mint", (at::POOL, 80, &[1, 2]), 1502),
    ("pool: another market", (at::POOL, 112, &[1, 2]), 1503),
    ("pool: another portfolio", (at::POOL, 144, &[1, 2]), 1504),
    ("pool: another matcher context", (at::POOL, 176, &[1, 2]), 1505),
    ("pool: another adapter state", (at::POOL, 208, &[1, 2]), 1506),
    ("pool: another price account", (at::POOL, 240, &[1, 2]), 1507),
    ("pool: another mint reference", (at::POOL, 272, &[1, 2]), 1508),
    ("pool: another fee escrow", (at::POOL, 304, &[1, 2]), 1509),
    ("pool: another release escrow", (at::POOL, 336, &[1, 2]), 1510),
    ("pool: another deposit escrow", (at::POOL, 368, &[1, 2]), 1511),
    ("pool: another share escrow", (at::POOL, 400, &[1, 2]), 1512),
    ("pool: another release", (at::POOL, 432, &[1, 2]), 1513),
    ("pool: another epoch", (at::POOL, 12, &[1]), 1514),
    ("pool: another market number", (at::POOL, 464, &[9]), 1515),
    ("pool: another unit", (at::POOL, 10, &[2]), 1516),
    ("pool: another price", (at::POOL, 472, &[1]), 1517),
    ("pool: another depth", (at::POOL, 480, &[1]), 1518),
    ("pool: another slot", (at::POOL, 600, &[0]), 1519),
    ("pool: another risk base", (at::POOL, 528, &[1]), 1520),
    ("pool: another buffer", (at::POOL, 488, &[1]), 1521),
    ("pool: matcher version 1", (at::POOL, 520, &[1]), 1522),
    ("pool: buffer recorded", (at::POOL, 11, &[1]), 1350),
    ("pool: fee carry", (at::POOL, 496, &[1]), 1350),
    ("pool: locked shares", (at::POOL, 504, &[1]), 1350),
    ("pool: treasury claim", (at::POOL, 536, &[1]), 1350),
    ("pool: returned buffer", (at::POOL, 592, &[1]), 1350),
    ("pool: unpaid settlement", (at::POOL, 608, &[1]), 1350),
    ("pool: inconsistent buffer", (at::POOL, 616, &[1]), 1350),
    ("pool: gap after the epoch", (at::POOL, 14, &[1]), 1523),
    ("pool: first reserved range", (at::POOL, 524, &[1]), 1523),
    ("pool: treasury claim held", (at::POOL, 624, &[1]), 1350),
    ("pool: second reserved range", (at::POOL, 617, &[1]), 1523),
    ("pool: last byte of that range", (at::POOL, 623, &[1]), 1523),
    ("pool: third reserved range", (at::POOL, 632, &[1]), 1523),
    ("pool: last byte", (at::POOL, 639, &[1]), 1523),
    ("price account: another discriminator", (at::PRICE, 0, &[0]), 1376),
    ("price account: layout version 2", (at::PRICE, 288, &[2]), 1376),
    ("price account: partial verification", (at::PRICE, 40, &[0]), 1376),
    ("price account: exponent -5", (at::PRICE, 89, &[0xfb]), 1376),
    ("price account: another bump", (at::PRICE, 233, &[1]), 1377),
    ("price account: another unit", (at::PRICE, 232, &[2]), 1377),
    ("price account: another mint", (at::PRICE, 41, &[1, 2]), 1529),
    ("price account: another mint reference", (at::PRICE, 136, &[1, 2]), 1529),
    ("price account: another round", (at::PRICE, 264, &[1, 2]), 1368),
    ("price account: another round in the last byte", (at::PRICE, 287, &[1]), 1368),
    ("price account: another time", (at::PRICE, 93, &[9]), 1381),
    ("price account: 9.999999 quote per lot", (at::PRICE, 73, &9_999_999u64.to_le_bytes()), 1356),
    ("price account: 1,000 quote per lot", (at::PRICE, 73, &1_000_000_000u64.to_le_bytes()), 1356),
    ("price account: confidence above 5 %", (at::PRICE, 81, &2_500_001u64.to_le_bytes()), 1358),
    ("price account: the largest confidence", (at::PRICE, 81, &[0xff; 8]), 1358),
    ("price account: first depth zero", (at::PRICE, 216, &[0; 8]), 1359),
    ("price account: second depth zero", (at::PRICE, 224, &[0; 8]), 1359),
    ("price account: depth overflow", (at::PRICE, 216, &[0xff; 8]), 1382),
    ("price account: depth without a capacity", (at::PRICE, 216, &[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), 1308),
    ("mint reference: another magic", (at::REFERENCE, 0, b"PUMREF01"), 1378),
    ("mint reference: another bump", (at::REFERENCE, 8, &[1]), 1379),
    ("mint reference: no history", (at::REFERENCE, 9, &[0]), 1525),
    ("mint reference: no selection", (at::REFERENCE, 11, &[0]), 1366),
    ("mint reference: another selection", (at::REFERENCE, 12, &[2]), 1380),
];

fn overwritten(world: &World, k: Address, offset: usize, bytes: &[u8]) -> World {
    let mut world = world.clone();
    world.patch(k, |a| { assert_ne!(&a.data[offset..offset + bytes.len()], bytes); put(&mut a.data, offset, bytes); });
    world
}

fn broken_accounts(s: &mut Suite, world: &World, ix: &Instruction, keys: &[(Address, &str); 14]) {
    for (name, (account, offset, bytes), code) in BROKEN {
        let world = overwritten(world, keys[*account].0, *offset, bytes);
        s.code(&world, name, ix.clone(), &[], *code, &format!("{} differs from byte {offset} on", keys[*account].1));
    }
    let escrows = [(at::DEPOSIT, 1530), (at::SHARE, 1540), (at::RELEASE_ESCROW, 1550), (at::FEE, 1560)];
    #[rustfmt::skip]
    let conditions: [(&str, usize, u32); 9] = [("not initialised", 108, 0), ("another mint", 0, 1), ("another authority", 32, 2), ("a balance", 64, 3), ("a delegate", 72, 4), ("a delegated amount", 121, 4),
        ("the last byte of a delegate", 107, 4), ("a native reserve", 109, 5), ("a close authority", 129, 6)];
    for (account, first) in escrows {
        for (name, offset, code) in conditions {
            let (k, escrow) = keys[account];
            let mut world = world.clone();
            world.patch(k, |a| a.data[offset] ^= 1);
            s.code(&world, &format!("{escrow}: {name}"), ix.clone(), &[], first + code, &format!("the {escrow} has {name}"));
        }
    }
}

/// Data that differs from what the Curve recorded.
fn broken_data(s: &mut Suite, world: &World, ix: &Instruction) {
    for (name, offset, bytes, code) in [
        ("another reserve", 1usize, &[1u8][..], 1317), ("another buffer", 9, &[1], 1310), ("supply below the reserve", 17, &[0; 8], 1362), ("another mint", 25, &[1, 2], 1349),
        ("another curve", 57, &[1, 2], 1501), ("another share mint", 89, &[1, 2], 1502), ("another epoch", 121, &[1], 1349), ("another reserve receiver", 125, &[1, 2], 1371),
        ("another buffer receiver", 157, &[1, 2], 1398), ("another pre-state", 189, &[1, 2], 1347), ("another unit identifier", 221, &[2], 1357), ("a unit identifier above one byte", 222, &[1], 1357),
        ("nine tail bytes announced", 229, &[9], 1300),
    ] {
        s.code(world, &format!("data: {name}"), edited(ix, |d, _| put(d, offset, bytes)), &[], code, name);
    }
    s.code(world, "data: a reserve of zero", edited(ix, |d, _| put(d, 1, &[0; 8])), &[], 1308, "a reserve of zero gives no capacity, which is judged before 1524");
}

/// Section 9.4 on both sides of every bound.
fn evidence_bounds(s: &mut Suite, world: &World, ix: &Instruction, p: &Pool) {
    s.group = "VER-EVIDENCE";
    let (slot, now) = world.now();
    let (price, reference) = (price_key(p.site.mint, p.unit), ref_key(p.site.mint));
    let timed = |time: i64| {
        let mut world = world.clone();
        world.patch(price, |a| put(&mut a.data, 93, &time.to_le_bytes()));
        world.patch(reference, |a| put(&mut a.data, 64, &time.to_le_bytes()));
        world
    };
    for (name, offset) in [("60 s old", -60), ("30 s ahead", 30)] {
        s.accepted(&mut timed(now + offset), &format!("an observation {name}"), "The bound itself is accepted", ix.clone(), &[]);
    }
    for (name, time, code) in [("61 s old", now - 61, 1384), ("31 s ahead", now + 31, 1363), ("at the lowest time", i64::MIN, 1363), ("at the highest time", i64::MAX, 1363)] {
        s.code(&timed(time), &format!("an observation {name}"), ix.clone(), &[], code, &format!("the round was observed {name}"));
    }
    let signed = |signed: u64| {
        let mut world = world.clone();
        world.patch_u64(price, 208, signed);
        world
    };
    s.accepted(&mut signed(slot - EVIDENCE_AGE_SLOTS), "a signature at the age limit", "The bound itself is accepted", ix.clone(), &[]);
    s.code(&signed(slot - EVIDENCE_AGE_SLOTS - 1), "a signature one slot too old", ix.clone(), &[], 1365, "the signed slot is one slot beyond the limit");
    s.code(&signed(slot + 1), "a signature of a later slot", ix.clone(), &[], 1383, "the signed slot is ahead of the clock");
    let armed = |at: i64| {
        let mut world = world.clone();
        world.patch(reference, |a| { a.data[13] = 1; put(&mut a.data, 136, &at.to_le_bytes()); });
        world
    };
    for (name, at) in [("now", now), ("1,199 s ago", now - 1_199)] {
        s.code(&armed(at), &format!("a movement limit armed {name}"), ix.clone(), &[], 1361, "the movement limit is armed");
    }
    for (name, at) in [("1,200 s ago", now - 1_200), ("at a later time", now + 1)] {
        s.accepted(&mut armed(at), &format!("a movement limit armed {name}"), "An arming counts for 1,200 s from its own time on (8.4)", ix.clone(), &[]);
    }
    let priced = |v: u64, conf: u64| {
        let mut world = world.clone();
        world.patch_u64(price, 73, v);
        world.patch_u64(price, 81, conf);
        world
    };
    for (name, v) in [("lowest eligible price", 10_000_000u64), ("highest eligible price", 999_999_999)] {
        s.code(&priced(v, v / 20), name, ix.clone(), &[], 1307, "the price is eligible with a confidence of 5 %, and the market has another price");
    }
}

fn call_shape(s: &mut Suite, world: &World, ix: &Instruction) {
    s.group = "VER-SHAPE";
    s.code(world, "Verifier: no data", edited(ix, |d, _| d.clear()), &[], 1300, "an instruction needs an opcode");
    s.refused(world, "Verifier: an unknown opcode", edited(ix, |d, _| d[0] = 4), &[], Expect::Runtime("Verifier", "InvalidInstructionData"), "no operation 4");
    s.code(world, "Verifier: one data byte fewer", edited(ix, |d, _| { d.pop(); }), &[], 1300, "239 bytes");
    s.code(world, "Verifier: one data byte more", edited(ix, |d, _| d.push(0)), &[], 1300, "241 bytes");
    s.code(world, "Verifier: one account fewer", edited(ix, |_, a| { a.pop(); }), &[], 1300, "13 accounts");
    s.code(world, "Verifier: one account more", edited(ix, |_, a| a.push(r(quote()))), &[], 1300, "15 accounts");
    s.code(world, "Verifier: a repeated account", edited(ix, |_, a| a[13] = a[12].clone()), &[], 1300, "the fee escrow is the release escrow");
    for i in 0..ix.accounts.len() {
        s.code(world, &format!("account {i} writable"), edited(ix, |_, a| a[i].is_writable = true), &[], 1329, "the Verifier takes no writable account");
    }
    let signer = operator();
    for i in [0, 13] {
        s.code(world, &format!("account {i} signing"), edited(ix, |_, a| a[i] = rs(signer.pubkey())), &[&signer], 1329, "the Verifier takes no signing account");
    }
}

/// Another account in each position, with the same content and owner: only the address differs. And
/// the right address with another owner or size.
fn foreign_accounts(s: &mut Suite, world: &World, ix: &Instruction, keys: &[(Address, &str); 14]) {
    s.group = "VER-IDENTITY";
    let codes: [(u32, u32, u32); 14] = [(1513, 1301, 1301), (1377, 1355, 1376), (1349, 1348, 1397), (1393, 1339, 1339), (1394, 1346, 1346), (1302, 1303, 1303), (1314, 1315, 1315), (1321, 1388, 1388),
        (1324, 1391, 1391), (1379, 1378, 1378), (1351, 1530, 1530), (1352, 1540, 1540), (1353, 1550, 1550), (1367, 1560, 1560)];
    for (i, ((k, name), (address, owner, size))) in keys.iter().zip(codes).enumerate() {
        let original = world.sim.get_account(k).unwrap();
        let mut copy = world.clone();
        let other = named(&format!("copy of the {name}"));
        copy.sim.set_constructed(other, original.clone());
        if i == at::REFERENCE { copy.patch(keys[at::PRICE].0, |a| put(&mut a.data, 136, other.as_ref())); }
        let ix_other = edited(ix, |d, a| { a[i].pubkey = other; if i == at::FEE { put(d, 157, other.as_ref()); } });
        s.code(&copy, &format!("a copy of the {name}"), ix_other, &[], address, &format!("the {name} stands at another address"));
        let mut foreign = world.clone();
        foreign.sim.set_constructed(*k, Account { owner: third_party(), ..original.clone() });
        s.code(&foreign, &format!("{name} of another program"), ix.clone(), &[], owner, &format!("the {name} belongs to another program"));
        let mut longer = world.clone();
        longer.sim.set_constructed(*k, Account { data: [&original.data[..], &[0]].concat(), lamports: original.lamports + world.rent(1), ..original });
        s.code(&longer, &format!("{name} one byte longer"), ix.clone(), &[], size, &format!("the {name} has another size"));
    }
}
