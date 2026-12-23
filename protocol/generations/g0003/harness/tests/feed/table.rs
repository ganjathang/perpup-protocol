// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The transition table of section 8.4 row by row, comparison across units and the selection of 8.6.
// The successor's rows are in successor.rs.

const X: (i8, u64) = (-2, 20_000_000);

fn round(price: u64, time: i64) -> Round { Round::flat(token(), X.0, price, time) }
fn at_unit(unit: i8, price: u64, time: i64) -> Round { Round::flat(token(), unit, price, time) }
/// The state after `r` was accepted at local time `now`.
fn holds(r: &Round, now: i64, selection: Option<i8>) -> MintRefV1 {
    MintRefV1::holding(feed(), r.mint, Accepted::flat(r, slot_at(now)), selection)
}
impl World {
    /// Goes to `now`, stores both records and returns the `Aggregate` over them.
    fn deliver(&mut self, r: &Round, now: i64) -> Instruction {
        self.at(now).observe(feed(), r);
        ix_aggregate(feed(), r, None)
    }
    /// Reference 20,000,000 of time 998 and an arming at 1,028 by 40,000,000 of time 1,026.
    fn armed() -> (Self, Round, Round) {
        let (reference, candidate) = (round(X.1, 998), round(40_000_000, 1_026));
        let mut world = Self::holding(&reference, 1_000);
        let ix = world.deliver(&candidate, 1_028);
        world.must(&[ix]);
        (world, reference, candidate)
    }
}

fn table_cases(s: &mut Suite) {
    row_cases(s);
    allowance_cases(s);
    confirmation_cases(s);
    lifetime_cases(s);
    candidate_slot_cases(s);
    cross_unit_cases(s);
    selection_cases(s);
}

fn row_cases(s: &mut Suite) {
    s.group = "FEED-TABLE";
    let first = round(X.1, 998);
    let held = holds(&first, 1_000, Some(-1));
    let mut world = World::ready();
    let ix = world.deliver(&first, 1_000);
    s.stores(&mut world, "row 1: first round of a mint", "Without a reference in force the round is accepted and a unit selected", ix.clone(), &held);
    world.at(1_003);
    s.stores(&mut world.clone(), "row 2: the reference again", "The own reference delivered again succeeds and writes nothing", ix, &held);
    let old = round(X.1, 997).other_pools();
    let ix = world.deliver(&old, 1_003);
    s.refusal(&world, "row 3: an older round", ix, 1011, "the round is one second older than the reference");
    let same_time = at_unit(-3, 2_000_000, 998).other_pools();
    let ix = world.deliver(&same_time, 1_003);
    s.refusal(&world, "row 3: a second representation of the same time", ix, 1011, "the round has the time of the reference and another digest");
    let inside = round(21_000_000, 1_008);
    let ix = world.deliver(&inside, 1_010);
    s.stores(&mut world, "row 6: a round inside the allowance", "The round replaces the reference; the selection in force is kept", ix, &holds(&inside, 1_010, Some(-1)));

    let (mut world, reference, candidate) = World::armed();
    let armed = holds(&reference, 1_000, Some(-1)).armed(Arming::of(&candidate, 1_028, 998));
    let mut before = World::holding(&reference, 1_000);
    let ix = before.deliver(&candidate, 1_028);
    s.stores(&mut before, "row 7: a round outside the allowance", "The round becomes the candidate and the local time the arming time; the reference stays", ix.clone(), &armed);
    world.at(1_040);
    s.stores(&mut world.clone(), "row 4: the candidate again", "The candidate delivered again succeeds, writes nothing and does not extend the arming", ix, &armed);
    let mut late = world.clone();
    let candidate_ix = ix_aggregate(feed(), &candidate, None);
    late.at(1_086);
    s.stores(&mut late, "row 4: the candidate again at its last moment", "60 s after its observation the candidate still changes nothing", candidate_ix, &armed);
    for (name, r, condition) in [
        ("row 5: another round of the candidate's time", round(41_000_000, 1_026).other_pools(), "the round has the time of the candidate and another digest"),
        ("row 5: an inside round older than the candidate", round(20_100_000, 1_025).other_pools(), "the ordering is checked before the allowance"),
    ] {
        let mut world = world.clone();
        let ix = world.deliver(&r, 1_040);
        s.refusal(&world, name, ix, 1011, condition);
    }
    let mut world_6 = world.clone();
    let back = round(20_500_000, 1_056);
    let ix = world_6.deliver(&back, 1_058);
    s.stores(&mut world_6, "row 6: an inside round while armed", "The price returned: the round is accepted and the whole arming cleared", ix, &holds(&back, 1_058, Some(-1)));
    let next = round(40_100_000, 1_056);
    let ix = world.deliver(&next, 1_058);
    let replaced = holds(&reference, 1_000, Some(-1)).armed(Arming::of(&next, 1_028, 998).posted(slot_at(1_058)));
    s.stores(&mut world, "row 9: an outside round during the cooldown", "The candidate is replaced; arming time and reference time stay", ix, &replaced);
    // A chain of replacements up to the confirmation.
    for now in (1_088..1_328).step_by(30) {
        let ix = world.deliver(&round(40_100_000, now - 2), now);
        world.must(&[ix]);
    }
    let last = round(40_200_000, 1_326);
    let ix = world.deliver(&last, 1_328);
    s.stores(&mut world, "row 8: confirmation", "300 s after the arming an agreeing round that finds a fresh candidate becomes the reference; the arming is cleared", ix, &holds(&last, 1_328, Some(-1)));
}

fn allowance_cases(s: &mut Suite) {
    s.group = "FEED-BREAKER";
    // The allowance is min(3,500, 500 + 50 x min(dt, 1,000)) basis points of the reference.
    for (dt, limit) in [(1i64, 550u64), (30, 2_000), (59, 3_450), (60, 3_500), (61, 3_500), (1_000, 3_500), (1_001, 3_500), (100_000, 3_500)] {
        let reference = round(X.1, 998);
        let world = World::holding(&reference, 1_000);
        let (move_, now) = (X.1 * limit / 10_000, 998 + dt + 2);
        for (side, inside, outside) in [("up", X.1 + move_, X.1 + move_ + 1), ("down", X.1 - move_, X.1 - move_ - 1)] {
            let (mut a, mut b) = (world.clone(), world.clone());
            let (near, far) = (round(inside, 998 + dt), round(outside, 998 + dt));
            let ix = a.deliver(&near, now);
            s.stores(&mut a, &format!("{limit} bps {side} after {dt} s"), "A move of exactly the allowance is accepted", ix, &holds(&near, now, Some(-1)));
            let ix = b.deliver(&far, now);
            let armed = holds(&reference, 1_000, Some(-1)).armed(Arming::of(&far, now, 998));
            s.stores(&mut b, &format!("one atom more than {limit} bps {side} after {dt} s"), "One atom beyond the allowance arms the limit", ix, &armed);
        }
    }
}

/// Reference 20,000,000 of time 998, armed at 1,028, with `candidate` stored at `stored_at`.
fn with_candidate(candidate: &Round, stored_at: i64) -> World {
    let (mut world, ..) = World::armed();
    let ix = world.deliver(candidate, stored_at);
    world.must(&[ix]);
    world
}

fn confirmation_cases(s: &mut Suite) {
    s.group = "FEED-BREAKER";
    let reference = round(X.1, 998);
    let candidate = round(40_000_000, 1_268);
    let keep = |c: &Round, slot: u64| holds(&reference, 1_000, Some(-1)).armed(Arming::of(c, 1_028, 998).posted(slot));
    let mut early = with_candidate(&candidate, 1_270);
    let r = round(40_000_000, 1_325);
    let ix = early.deliver(&r, 1_327);
    s.stores(&mut early, "299 s after the arming", "The cooldown of 300 s is not over: the candidate is replaced", ix, &keep(&r, slot_at(1_327)));
    // 300 s with the candidate 60 s old: both ends count.
    let r = round(40_000_000, 1_326);
    let mut world = with_candidate(&candidate, 1_270);
    let ix = world.deliver(&r, 1_328);
    s.stores(&mut world, "300 s after the arming, candidate 60 s old", "Cooldown and candidate age include their ends", ix, &holds(&r, 1_328, Some(-1)));
    let late = slot_at(1_328);
    let r = round(40_000_000, 1_327).signed(late);
    let mut world = with_candidate(&candidate, 1_270);
    world.clock(late, 1_329).observe(feed(), &r);
    s.stores(&mut world, "candidate 61 s old", "A candidate that is stale by time and fresh by slots confirms nothing: it is replaced and the arming time stays", ix_aggregate(feed(), &r, None), &keep(&r, late));
    // Slots: the candidate was signed at its own time. The clock advances more slots than seconds.
    for (slot, confirmed) in [(slot_at(1_268) + EVIDENCE_AGE_SLOTS, true), (slot_at(1_268) + 1 + EVIDENCE_AGE_SLOTS, false)] {
        let mut world = with_candidate(&candidate, 1_270);
        let r = round(40_000_000, 1_326).signed(slot);
        world.clock(slot, 1_328).observe(feed(), &r);
        let ix = ix_aggregate(feed(), &r, None);
        let (name, proves, expected) = if confirmed {
            ("candidate signed at the slot limit", "The slot age of the candidate includes its end", MintRefV1::holding(feed(), token(), Accepted::flat(&r, slot), Some(-1)))
        } else {
            ("candidate signed one slot too long ago", "A candidate that is fresh by time and stale by slots confirms nothing", keep(&r, slot))
        };
        s.stores(&mut world, name, proves, ix, &expected);
    }
    // A candidate observed ahead of the local clock counts as fresh.
    let ahead = round(40_000_000, 1_310).signed(slot_at(1_290));
    let mut world = with_candidate(&round(40_000_000, 1_268), 1_270);
    world.at(1_290).observe(feed(), &ahead);
    world.must(&[ix_aggregate(feed(), &ahead, None)]);
    let r = round(40_000_000, 1_350).signed(slot_at(1_328));
    world.at(1_328).observe(feed(), &r);
    s.stores(&mut world, "rounds observed ahead of the local clock", "Cooldown and freshness use local time; observations up to 30 s ahead confirm normally", ix_aggregate(feed(), &r, None), &holds(&r, 1_328, Some(-1)));
    // Agreement: 1 % of the lower price.
    for (name, price, confirmed) in [("1 % above the candidate", 40_400_000, true), ("one atom more than 1 % above the candidate", 40_400_001, false),
                                     ("1 % below the candidate", 39_603_961, true), ("one atom more than 1 % below the candidate", 39_603_960, false)] {
        let mut world = with_candidate(&candidate, 1_270);
        let r = round(price, 1_326);
        let ix = world.deliver(&r, 1_328);
        let expected = if confirmed { holds(&r, 1_328, Some(-1)) } else { keep(&r, slot_at(1_328)) };
        s.stores(&mut world, name, "Candidate and round agree when they differ by at most 1 % of the lower price", ix, &expected);
    }
}

fn lifetime_cases(s: &mut Suite) {
    s.group = "FEED-CLOCK";
    let reference = round(X.1, 998);
    let keep = |c: &Round, at: i64, now: i64| holds(&reference, 1_000, Some(-1)).armed(Arming::of(c, at, 998).posted(slot_at(now)));
    let (world, ..) = World::armed();
    let r = round(40_000_000, 2_225);
    let mut a = world.clone();
    let ix = a.deliver(&r, 2_227);
    s.stores(&mut a, "1,199 s after the arming", "The arming is live for less than 1,200 local seconds: the round replaces the candidate", ix, &keep(&r, 1_028, 2_227));
    let r = round(40_000_000, 2_226);
    let mut b = world;
    let ix = b.deliver(&r, 2_228);
    s.stores(&mut b, "1,200 s after the arming", "The arming has expired: the round arms anew", ix, &keep(&r, 2_228, 2_228));
    // The same interval when the arming observation was 30 s ahead of the local clock.
    let ahead = round(40_000_000, 1_058).signed(slot_at(1_028));
    let mut world = World::holding(&reference, 1_000);
    world.at(1_028).observe(feed(), &ahead);
    s.stores(&mut world, "arming by an observation 30 s ahead", "The arming time is the local time, not that of the observation", ix_aggregate(feed(), &ahead, None), &keep(&ahead, 1_028, 1_028));
    for (now, at, name) in [(2_227, 1_028, "1,199 s after an arming by an observation 30 s ahead"), (2_228, 2_228, "1,200 s after an arming by an observation 30 s ahead")] {
        let mut world = world.clone();
        let r = round(40_000_000, now + 30).signed(slot_at(now));
        world.at(now).observe(feed(), &r);
        s.stores(&mut world, name, "An observation ahead of the clock does not stretch the interval of 1,200 local seconds", ix_aggregate(feed(), &r, None), &keep(&r, at, now));
    }
    // An expired candidate neither blocks nor confirms.
    let (mut world, ..) = World::armed();
    let r = round(20_000_000, 2_226);
    let ix = world.deliver(&r, 2_228);
    s.stores(&mut world, "an inside round after the arming expired", "The round is judged against the reference alone and clears the expired arming", ix, &holds(&r, 2_228, Some(-1)));
    // The local clock goes back behind the arming.
    let (mut world, ..) = World::armed();
    let r = round(40_000_000, 1_027).signed(slot_at(1_026));
    world.clock(slot_at(1_029), 1_027).observe(feed(), &r);
    let expected = holds(&reference, 1_000, Some(-1)).armed(Arming::of(&r, 1_027, 998).posted(slot_at(1_029)));
    s.stores(&mut world, "local time before the arming", "An arming later than the local clock counts for nothing: the round neither confirms nor replaces, it arms anew", ix_aggregate(feed(), &r, None), &expected);
}

/// The two slots of a candidate: when its records were signed and when it was stored.
fn candidate_slot_cases(s: &mut Suite) {
    s.group = "FEED-BREAKER";
    let (mut world, reference, first) = World::armed();
    let armed = holds(&reference, 1_000, Some(-1));
    let next = round(40_100_000, 1_029).signed(slot_at(1_030) - 150);
    world.at(1_030).observe(feed(), &next);
    s.stores(&mut world, "a candidate with a lower signed slot", "A replacement needs a newer observation only: the signed slot falls while the slot of storage rises",
        ix_aggregate(feed(), &next, None), &armed.clone().armed(Arming::of(&next, 1_028, 998).posted(slot_at(1_030))))
        .check((first.legs[0].signed_slot, next.legs[0].signed_slot) == (slot_at(1_026), slot_at(1_030) - 150), "the signed slots are those of the statement");
    let back = round(20_100_000, 1_039);
    let mut accepted = world.clone();
    let ix = accepted.deliver(&back, 1_040);
    s.stores(&mut accepted, "acceptance after a candidate with a lower signed slot", "The acceptance clears every field of the arming, both slots included", ix, &holds(&back, 1_040, Some(-1)));
    // Slot and time run independently: the stored slot is the clock's, not one derived from the time.
    let later = round(40_200_000, 1_031).signed(slot_at(1_040));
    world.clock(slot_at(1_040) + 100, 1_031).observe(feed(), &later);
    s.stores(&mut world, "a candidate stored 100 slots after its signature", "The slot of storage is that of the clock account", ix_aggregate(feed(), &later, None), &armed.armed(Arming::of(&later, 1_028, 998).posted(slot_at(1_040) + 100)));
}

fn cross_unit_cases(s: &mut Suite) {
    s.group = "FEED-CROSSUNIT";
    // Reference (unit, price), round (unit, price) 1,000 s later, inside or not, selection afterwards.
    for (name, from, to, inside, selection) in [
        ("distance 0", (0i8, 20_000_000u64), (0i8, 27_000_000u64), true, Some(1i8)),
        ("distance 1 to a coarser unit", (-2, 20_000_000), (-1, 99_999_999), false, Some(-1)),
        ("distance 1 to a coarser unit, one atom above the allowance", (-2, 2_000_000), (-1, 27_000_001), false, Some(0)),
        ("distance 1 to a coarser unit, at the allowance", (-2, 2_000_000), (-1, 27_000_000), true, Some(0)),
        ("distance 1 to a finer unit, at the allowance", (-1, 20_000_000), (-2, 2_700_000), true, Some(0)),
        ("distance 1 to a finer unit, one atom above the allowance", (-1, 20_000_000), (-2, 2_700_001), false, Some(0)),
        ("distance 4 to a coarser unit, largest operands", (-2, 10_000), (2, 99_999_999), true, Some(2)),
        ("distance 4 to a finer unit, largest operands", (2, 99_999_999), (-2, 10_000), true, Some(2)),
        ("distance 4 to a coarser unit, at the lower allowance", (-2, 10_000), (2, 65_000_000), true, Some(2)),
        ("distance 4 to a coarser unit, one atom below the allowance", (-2, 10_000), (2, 64_999_999), false, Some(2)),
        ("distance 4 with the largest product", (-2, 99_999_999), (2, 10_000), false, Some(-2)),
        ("distance 5 to a coarser unit", (-2, 10_000), (3, 99_999_999), false, Some(2)),
        ("distance 5 to a finer unit", (3, 99_999_999), (-2, 10_000), false, Some(3)),
        ("distance 27 to a coarser unit", (-9, 99_999_999), (18, 10_000), false, Some(-9)),
        ("distance 27 to a finer unit", (18, 10_000), (-9, 99_999_999), false, None),
    ] {
        let reference = at_unit(from.0, from.1, 998);
        let mut world = World::holding(&reference, 1_000);
        let r = at_unit(to.0, to.1, 1_998);
        let ix = world.deliver(&r, 2_000);
        let expected = if inside { holds(&r, 2_000, selection) } else { holds(&reference, 1_000, selection).armed(Arming::of(&r, 2_000, 998)) };
        s.stores(&mut world, &format!("compare at {name}"), "Prices are compared exactly at the coarser unit; a distance of 5 or more is always outside", ix, &expected);
    }
    // Agreement with a candidate in another unit.
    for (name, cand, r, confirmed) in [
        ("distance 1, exactly 1 % apart", (-2i8, 4_000_000u64), (-1i8, 40_400_000u64), true),
        ("distance 1, one atom more than 1 % apart", (-2, 4_000_000), (-1, 40_400_001), false),
        ("distance 1 to a finer unit", (-1, 40_000_000), (-2, 4_000_001), true),
        ("distance 4", (-4, 40_000), (0, 99_999_999), false),
        ("distance 5", (-3, 10_000), (2, 99_999_999), false),
        ("distance 5 to a finer unit", (2, 99_999_999), (-3, 10_000), false),
    ] {
        let reference = at_unit(-2, 400_000, 998);
        let mut world = World::holding(&reference, 1_000);
        for now in [1_028, 1_058, 1_118, 1_178, 1_238, 1_288] {
            let ix = world.deliver(&at_unit(cand.0, cand.1, now - 2), now);
            world.must(&[ix]);
        }
        let round = at_unit(r.0, r.1, 1_326);
        let ix = world.deliver(&round, 1_328);
        // The reference selects unit 0; every confirmed price here stays eligible at it.
        let expected = if confirmed { holds(&round, 1_328, Some(0)) } else { holds(&reference, 1_000, Some(0)).armed(Arming::of(&round, 1_028, 998).posted(slot_at(1_328))) };
        s.stores(&mut world, &format!("confirm at {name}"), "The agreement of 1 % uses the same scaling; a distance of 5 or more never agrees", ix, &expected);
    }
}

fn selection_cases(s: &mut Suite) {
    s.group = "FEED-UNIT";
    // First rounds: every edge of the choice, of the supported units and of both domains.
    for (unit, price, selection) in [
        (-2i8, 99_999_999u64, Some(-2i8)), (-2, 30_000_000, Some(-2)), (-2, 29_999_999, Some(-1)), (-2, 3_000_000, Some(-1)), (-2, 2_999_999, Some(0)), (-2, 300_000, Some(0)),
        (-2, 299_999, Some(1)), (-2, 30_000, Some(1)), (-2, 29_999, Some(2)), (-2, 10_000, Some(2)),
        (-9, 99_999_999, Some(-9)), (-9, 10_000, Some(-5)),
        (18, 99_999_999, Some(18)), (18, 30_000_000, Some(18)), (18, 29_999_999, Some(18)), (18, 10_000_000, Some(18)), (18, 9_999_999, None), (18, 10_000, None),
        (17, 3_000_000, Some(18)), (17, 2_999_999, Some(18)), (17, 1_000_000, Some(18)), (17, 999_999, None), (14, 10_000, Some(18)), (15, 10_000, Some(18)), (15, 9_999 + 1, Some(18)), (16, 100_000, Some(18)), (16, 99_999, None),
    ].into_iter().collect::<std::collections::BTreeSet<_>>() {
        let mut world = World::ready();
        let r = at_unit(unit, price, 998);
        let ix = world.deliver(&r, 1_000);
        s.stores(&mut world, &format!("first round of {price} at unit {unit}"), "The smallest step to at least 30 quote per lot is chosen; above unit 18 only unit 18 inside 10 to 1,000 is left", ix, &holds(&r, 1_000, selection));
    }
    // 29 quote per lot at the selected unit: a first round would choose the next unit.
    let mut world = World::holding(&at_unit(-1, 40_000_000, 998), 1_000);
    let r = at_unit(-2, 2_900_000, 1_998);
    let ix = world.deliver(&r, 2_000);
    s.stores(&mut world, "selection kept inside its window", "Rule 1 of section 8.6 keeps the selection in force although rule 2 would choose unit 0", ix, &holds(&r, 2_000, Some(-1)));
    // Moves that need a confirmation. Start, end, selection before and after.
    for (name, from, to, before, after) in [
        ("kept at the lower edge", (-2i8, 300_000u64), (-2i8, 100_000u64), 0i8, 0i8),
        ("dropped below the lower edge", (-2, 300_000), (-2, 99_999), 0, 1),
        ("kept at the upper edge", (-2, 300_000), (-2, 9_999_999), 0, 0),
        ("dropped at the upper edge", (-2, 300_000), (-2, 10_000_000), 0, -1),
        ("dropped when finer than the reference unit", (-2, 30_000_000), (0, 10_000), -2, 4),
        ("dropped at unit distance 5", (-2, 10_000), (-3, 99_999_999), 2, -3),
        ("dropped for a mint that leaves the graduation domain", (18, 10_000_000), (18, 1_000_000), 18, 0),
    ] {
        let mut world = World::holding(&at_unit(from.0, from.1, 998), 1_000);
        let first = world.reference(feed(), token())[11..13].to_vec();
        for now in (1_030..1_330).step_by(30) {
            let ix = world.deliver(&at_unit(to.0, to.1, now - 2), now);
            world.must(&[ix]);
        }
        let r = at_unit(to.0, to.1, 1_328);
        let ix = world.deliver(&r, 1_330);
        let selection = (to != (18, 1_000_000)).then_some(after);
        s.stores(&mut world, &format!("selection {name}"), "The confirmed round decides together with the selection in force, and nothing else", ix, &holds(&r, 1_330, selection)).check(first == [1, before as u8], "the selection before the move is the expected one");
    }
    // The smallest and the largest price per token that can be signed at all.
    s.group = "FEED-DOMAIN";
    for (name, unit, price) in [("10^-20 quote per token, the lower end", 18i8, 10_000u64), ("just below 10^11 quote per token, the upper end", -9, 99_999_999)] {
        let mut world = World::ready();
        let r = at_unit(unit, price, 998);
        let ix = world.deliver(&r, 1_000);
        s.stores(&mut world, &format!("reference domain: {name}"), "Both ends of the reference domain are served", ix, &holds(&r, 1_000, (unit == -9).then_some(-9)));
    }
}
