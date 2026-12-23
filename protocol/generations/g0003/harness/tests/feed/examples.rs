// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The worked examples E1, E2, E3 and E5 of section 8.8 on the program, with the literals of that
// section. E4 is in successor.rs.

/// Delivers `r` at `now` and returns the bytes 9 to 14 and the prices that tell the row.
fn step(t: &mut Steps, world: &mut World, what: &str, r: &Round, now: i64, code: u32) {
    let ix = world.deliver(r, now);
    t.send(world, what, ix, code);
}

fn example_cases(s: &mut Suite) {
    s.group = "FEED-UNIT";
    example_e1(s);
    s.group = "PUBLISH-EXACT";
    example_e2(s);
    s.group = "FEED-BREAKER";
    example_e3(s);
    s.group = "FEED-WSOL-RECOVERY";
    example_e5(s);
}

fn example_e1(s: &mut Suite) {
    s.sequence("E1: oscillation around every window edge", "Rows, acceptance times, selections and shown prices of table E1", |t| {
        let mut world = World::ready();
        for unit in [-2, -1, 0] { world.init_price(feed(), token(), unit); }
        // step, first delivery, unit, price, accepted at, selection, price in the selected unit
        for (name, start, unit, price, accepted, selection, shown) in [
            ("a", 1_000i64, -2i8, 29_990_000u64, 1_000i64, -1i8, 299_900_000u64),
            ("b", 1_030, -2, 30_010_000, 1_030, -1, 300_100_000),
            ("c", 1_060, -2, 29_990_000, 1_060, -1, 299_900_000),
            ("d", 1_090, 0, 99_900_000, 1_390, 0, 99_900_000),
            ("e", 1_420, -1, 10_010_000, 1_420, 0, 100_100_000),
            ("f", 1_450, -2, 10_001_000, 1_750, -1, 100_010_000),
            ("g", 1_780, -1, 99_990_000, 1_780, -1, 99_990_000),
        ] {
            let before = world.reference(feed(), token());
            for now in (start..accepted).step_by(30) {
                let r = at_unit(unit, price, now - 2);
                step(t, &mut world, &format!("step {name} at {now}"), &r, now, 0);
                let mut expected = before.clone();
                (expected[13], expected[14]) = (1, unit as u8);
                for (at, v) in [(136, start as u64), (144, price), (152, now as u64 - 2), (188, slot_at(now - 2)), (196, u64_at(&before, 64)), (204, slot_at(now))] { put64(&mut expected, at, v); }
                put(&mut expected, 160, &r.digest());
                t.check(world.reference(feed(), token()) == expected, &format!("step {name} at {now}: only arming and candidate changed, armed at {start}"));
            }
            let r = at_unit(unit, price, accepted - 2);
            step(t, &mut world, &format!("step {name} at {accepted}"), &r, accepted, 0);
            t.stored(&world, &format!("step {name}"), feed(), &holds(&r, accepted, Some(selection)));
            t.send(&mut world, &format!("step {name}: publish"), ix_publish(feed(), token(), selection), 0);
            t.check(u64_at(&world.data(price_key(feed(), token(), selection).0), 73) == shown, &format!("step {name} shows {shown} at unit {selection}"));
        }
    });
    let mut world = World::ready();
    let r = at_unit(-2, 30_010_000, 998);
    let ix = world.deliver(&r, 1_000);
    s.stores(&mut world, "E1: step b as the first round", "The same price selects unit -2 when no selection is in force", ix, &holds(&r, 1_000, Some(-2)));
}

fn example_e2(s: &mut Suite) {
    s.sequence("E2: publication in any order", "Every order of publication gives the same two price accounts", |t| {
        let r = at_unit(-2, 29_990_000, 998);
        let mut start = World::holding(&r, 1_000);
        for unit in [-2, -1] { start.init_price(feed(), token(), unit); }
        for order in [vec![-2i8, -1], vec![-1, -2], vec![-1, -1, -2, -2]] {
            let mut world = start.clone();
            for unit in &order { t.send(&mut world, &format!("order {order:?}, unit {unit}"), ix_publish(feed(), token(), *unit), 0); }
            for (unit, price, conf) in [(-2, 29_990_000, 29_990), (-1, 299_900_000, 299_900)] {
                let expected = PriceV3 { feed: feed(), mint: token(), unit, shown: Some((Accepted::flat(&r, slot_at(1_000)), price, conf)), previous_time: 0 };
                t.check(world.data(price_key(feed(), token(), unit).0) == expected.bytes(), &format!("order {order:?}: unit {unit} shows {price}, byte for byte"));
            }
        }
        let second = at_unit(-3, 2_999_000, 998).other_pools();
        step(t, &mut start, "a second representation (-3, 2,999,000) of the same time", &second, 1_001, 1011);
    });
}

fn example_e3(s: &mut Suite) {
    let r = |price, time| at_unit(0, price, time);
    let (reference, first, second) = (r(1_000_000, 0), r(1_500_000, 98), r(1_520_000, 1_148));
    // Shifting every time by 1,000 keeps all differences; the programs of the harness start at 1,000.
    let shift = |x: &Round| x.clone().with(|x| { x.obs_time += 1_000; x.obs_slot += slot_at(1_000); for l in &mut x.legs { l.signed_slot += slot_at(1_000); } });
    let (reference, first, second) = (shift(&reference), shift(&first), shift(&second));
    let base = holds(&reference, 1_000, Some(2));
    let world = World::holding(&reference, 1_000);
    s.sequence("E3: a stale candidate", "Table E3, with 1,000 added to every time", |t| {
        let mut world = world.clone();
        step(t, &mut world, "at 1,100", &first, 1_100, 0);
        t.stored(&world, "armed at 1,100", feed(), &base.clone().armed(Arming::of(&first, 1_100, 1_000)));
        step(t, &mut world, "at 2,150", &second, 2_150, 0);
        t.stored(&world, "candidate replaced, armed at 1,100", feed(), &base.clone().armed(Arming::of(&second, 1_100, 1_000).posted(slot_at(2_150))));
        let third = shift(&r(1_515_000, 1_158));
        step(t, &mut world, "at 2,160", &third, 2_160, 0);
        t.stored(&world, "confirmed", feed(), &holds(&third, 2_160, Some(2)));
    });
    s.sequence("E3: expiry", "After 1,200 s the arming is absent; the earliest confirmation is 300 s after the new one", |t| {
        let mut world = world.clone();
        step(t, &mut world, "at 1,100", &first, 1_100, 0);
        step(t, &mut world, "at 2,150", &second, 2_150, 0);
        for (now, price, time) in [(2_310, 1_515_000, 1_308), (2_580, 1_516_000, 1_578), (2_609, 1_517_000, 1_607)] {
            let x = shift(&r(price, time));
            step(t, &mut world, &format!("at {now}"), &x, now, 0);
            t.stored(&world, &format!("at {now}, armed at 2,310"), feed(), &base.clone().armed(Arming::of(&x, 2_310, 1_000).posted(slot_at(now))));
        }
        let last = shift(&r(1_518_000, 1_608));
        step(t, &mut world, "at 2,610", &last, 2_610, 0);
        t.stored(&world, "confirmed", feed(), &holds(&last, 2_610, Some(2)));
    });
    s.sequence("E3: ordering and slot freshness", "An inside round older than the candidate is refused; a candidate one slot beyond the limit confirms nothing, one at the limit does", |t| {
        let mut world = world.clone();
        step(t, &mut world, "at 1,100", &first, 1_100, 0);
        step(t, &mut world, "inside round of time 1,097", &shift(&r(1_010_000, 97)).other_pools(), 1_101, 1011);
        let candidate = shift(&r(1_520_000, 400));
        step(t, &mut world, "candidate at 1,400", &candidate, 1_400, 0);
        let late = shift(&r(1_520_500, 458)).signed(slot_at(1_456));
        let signed = candidate.legs[0].signed_slot;
        for (slot, confirmed) in [(signed + 1 + EVIDENCE_AGE_SLOTS, false), (signed + EVIDENCE_AGE_SLOTS, true)] {
            let mut world = world.clone();
            world.clock(slot, 1_459).observe(feed(), &late);
            t.send(&mut world, &format!("at 1,459 and slot {slot}"), ix_aggregate(feed(), &late, None), 0);
            let expected = if confirmed { MintRefV1::holding(feed(), token(), Accepted::flat(&late, slot), Some(2)) } else { base.clone().armed(Arming::of(&late, 1_100, 1_000).posted(slot)) };
            t.stored(&world, &format!("slot {slot}"), feed(), &expected);
        }
    });
}

fn example_e5(s: &mut Suite) {
    s.sequence("E5: the WSOL reference stops and returns", "Without a fresh WSOL reference no two-hop round is accepted; recovery needs an accepted WSOL round and a round signed against it", |t| {
        let wsol_first = Round::flat(wsol(), -1, 15_012_345, 1_000);
        let mut world = World::ready();
        world.init(feed(), wsol());
        world.init_price(feed(), token(), -4);
        world.at(1_002).accept(feed(), &wsol_first);
        let hop_at = |time: i64, slot: u64| vector_round().with(|r| { r.obs_time = time; r.obs_slot = slot; for l in &mut r.legs { l.signed_slot = slot_at(time); } });
        let numbers = (30_054_714, 97_678, [749_866_650_000, 449_919_990_000]);
        let last = hop_at(1_058, slot_at(1_000) + 2);
        step(t, &mut world, "a two-hop round at 1,060, WSOL 60 s old", &last, 1_060, 0);
        let held = MintRefV1::holding(feed(), token(), Accepted::of(&last, numbers, slot_at(1_060)), Some(-4));
        t.stored(&world, "accepted at 1,060", feed(), &held);
        step(t, &mut world, "a two-hop round at 1,061, WSOL 61 s old", &hop_at(1_059, slot_at(1_000) + 2), 1_061, 1010);
        t.stored(&world, "the token keeps its reference", feed(), &held);
        t.send(&mut world, "its price account is still served", ix_publish(feed(), token(), -4), 0);
        let shown = PriceV3 { feed: feed(), mint: token(), unit: -4, shown: Some((Accepted::of(&last, numbers, slot_at(1_060)), 30_054_714, 97_678)), previous_time: 0 };
        t.check(world.data(price_key(feed(), token(), -4).0) == shown.bytes(), "the price account shows the two-hop round, all 304 bytes");
        // A mint with direct venues is not affected.
        let direct = named("token with direct venues");
        world.init(feed(), direct);
        step(t, &mut world, "a direct round of another mint", &Round::flat(direct, -2, 20_000_000, 1_060), 1_061, 0);
        // WSOL returns at a price outside the allowance: armed, replaced, confirmed.
        for now in (2_000..2_300).step_by(30) {
            step(t, &mut world, &format!("WSOL round at {now}"), &Round::flat(wsol(), -1, 30_000_000 + now as u64, now - 2), now, 0);
            t.check(u64_at(&world.reference(feed(), wsol()), 48) == 15_012_345, "the WSOL reference has not moved");
        }
        step(t, &mut world, "a two-hop round while WSOL is armed", &hop_at(2_290, slot_at(2_290)), 2_299, 1010);
        let back = Round::flat(wsol(), -1, 30_000_000, 2_298);
        step(t, &mut world, "WSOL confirmation at 2,300", &back, 2_300, 0);
        t.stored(&world, "WSOL is back", feed(), &MintRefV1::holding(feed(), wsol(), Accepted::flat(&back, slot_at(2_300)), Some(0)));
        // The accepted WSOL round alone does not restore the token.
        t.send(&mut world, "the round signed before the recovery again", ix_aggregate(feed(), &last, None), 1023);
        step(t, &mut world, "a round signed against the old WSOL price", &hop_at(2_299, slot_at(2_298)), 2_301, 1039);
        let far = hop_at(2_300, slot_at(2_298) + 3).with(|r| r.wsol = (300_000_000, 300_000));
        step(t, &mut world, "a round 3 source slots away", &far, 2_302, 1023);
        let paired = hop_at(2_301, slot_at(2_298) + 2).with(|r| { r.wsol = (300_000_000, 300_000); for l in &mut r.legs { (l.price, l.conf) = (100_000, 100); } });
        step(t, &mut world, "a paired round", &paired, 2_303, 0);
        t.stored(&world, "the token is back", feed(), &MintRefV1::holding(feed(), token(), Accepted::of(&paired, (30_000_000, 60_030, [1_498_500_000_000, 899_100_000_000]), slot_at(2_303)), Some(-4)));
    });
    // The conditional recovery bound: with rounds 2 s old and period P, confirmed at 2,000 + 300 + P at the latest.
    for (period, confirmed) in [(30i64, 2_300i64), (45, 2_315), (58, 2_348)] {
        s.sequence(&format!("E5: recovery with a round every {period} s"), "A mint armed at 2,000 is confirmed at the time the specification states", |t| {
            let start = Round::flat(token(), 0, 20_000_000, 1_938);
            let mut world = World::holding(&start, 1_940);
            let mut price = 30_000_000;
            for now in (2_000..=confirmed).step_by(period as usize) {
                let r = Round::flat(token(), 0, price, now - 2);
                step(t, &mut world, &format!("round at {now}"), &r, now, 0);
                let expected = if now == confirmed { holds(&r, now, Some(1)) } else { holds(&start, 1_940, Some(1)).armed(Arming::of(&r, 2_000, 1_938).posted(slot_at(now))) };
                t.stored(&world, &format!("at {now}"), feed(), &expected);
                price += 1_000;
            }
        });
    }
    s.sequence("E5: rounds that arrive too old", "Rounds every 60 s that are 20 s old on arrival replace the candidate and never confirm", |t| {
        let start = Round::flat(token(), 0, 20_000_000, 1_900);
        let mut world = World::holding(&start, 1_940);
        for i in 0..9i64 {
            let now = 2_000 + 60 * i;
            let r = Round::flat(token(), 0, 30_000_000 + 1_000 * i as u64, now - 20);
            step(t, &mut world, &format!("round at {now}"), &r, now, 0);
            t.stored(&world, &format!("at {now}"), feed(), &holds(&start, 1_940, Some(1)).armed(Arming::of(&r, 2_000, 1_900).posted(slot_at(now))));
        }
    });
}
