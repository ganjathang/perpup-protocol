// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A FEED that follows another one: sections 8.3 (step 11), 8.5 and example E4.

const S: i8 = -3;

fn e4(price: u64, time: i64) -> Round { Round::flat(token(), S, price, time) }
fn successor_holds(r: &Round, now: i64, selection: Option<i8>) -> MintRefV1 { MintRefV1::holding(successor(), token(), Accepted::flat(r, slot_at(now)), selection) }
fn successor_empty() -> MintRefV1 { MintRefV1::empty(successor(), token()) }

impl World {
    /// The predecessor holds 50,000,000 of time 968, accepted at 970. Its selection is -3.
    fn followed() -> Self {
        let mut world = Self::new();
        world.at(960);
        for f in [feed(), successor()] { world.init(f, token()); }
        world.at(970).accept(feed(), &e4(50_000_000, 968));
        world
    }
    /// Delivers `r` to the successor, which has no history yet.
    fn hand(&mut self, r: &Round, now: i64) -> Instruction {
        self.at(now).observe(successor(), r);
        ix_aggregate(successor(), r, Some(feed()))
    }
}

fn successor_cases(s: &mut Suite) {
    s.group = "FEED-SUCCESSOR";
    let new = || {
        let mut sim = World::new();
        sim.at(NOW);
        sim
    };
    let r = e4(50_000_000, 998);
    // No reference to inherit.
    let mut world = new();
    world.init(successor(), token());
    let ix = world.hand(&r, 1_000);
    s.stores(&mut world, "row 1: no account at the predecessor address", "An empty predecessor address counts as no reference", ix, &successor_holds(&r, 1_000, Some(-3)));
    let mut world = World::ready();
    let ix = world.hand(&r, 1_000);
    s.stores(&mut world, "row 1: predecessor without history", "A predecessor reference without history counts as no reference", ix, &successor_holds(&r, 1_000, Some(-3)));
    let mut world = new();
    world.init(successor(), token());
    let ix = world.hand(&r, 1_000);
    let dusted = ref_key(feed(), token()).0;
    world.sim.airdrop(&dusted, 5_000_000);
    s.stores(&mut world, "row 1: lamports at the empty predecessor address", "Lamports sent to the empty address change nothing", ix, &successor_holds(&r, 1_000, Some(-3)));

    // A predecessor whose selection a first round would not choose.
    let mut world = World::ready();
    let (one, two) = (Round::flat(token(), -2, 29_990_000, 998), Round::flat(token(), -2, 30_010_000, 1_028));
    world.accept(feed(), &one);
    world.at(1_030).accept(feed(), &two);
    let ix = world.hand(&two, 1_031);
    s.stores(&mut world, "row 2: adopt the predecessor's reference", "The same round becomes the successor's own reference with its own acceptance slot and the predecessor's selection", ix, &successor_holds(&two, 1_031, Some(-1)));
    let again = ix_aggregate(successor(), &two, None);
    world.at(1_035);
    s.stores(&mut world, "row 2: the adopted reference again", "From now on it is the own reference: nothing is written", again, &successor_holds(&two, 1_031, Some(-1)));

    let world = World::followed();
    let mut first = world.clone();
    let ix = first.hand(&r, 1_000);
    s.stores(&mut first, "row 6: the successor receives the round first", "The round is judged against the inherited reference", ix, &successor_holds(&r, 1_000, Some(-3)));
    let mut old = world.clone();
    let ix = old.hand(&e4(50_000_000, 967), 1_000);
    s.refusal(&old, "row 3: older than the inherited reference", ix, 1011, "the round is older than the predecessor's reference");
    let mut same = world.clone();
    let ix = same.hand(&e4(50_000_001, 968), 1_000);
    s.refusal(&same, "row 3: the inherited time with another digest", ix, 1011, "another round of the time of the predecessor's reference");
    let mut far = world.clone();
    let ix = far.hand(&e4(80_000_000, 998), 1_000);
    let armed = successor_empty().armed(Arming::of(&e4(80_000_000, 998), 1_000, 968));
    s.stores(&mut far, "row 7: armed against the inherited reference", "The arming names the predecessor's reference time; no history begins", ix.clone(), &armed);
    s.stores(&mut far.clone(), "row 4: the successor's candidate again", "A duplicate of the candidate changes nothing", ix, &armed);
    let mut five = far.clone();
    let ix = five.hand(&e4(50_000_000, 998).other_pools(), 1_001);
    s.refusal(&five, "row 5: not newer than the successor's candidate", ix, 1011, "an inside round of the candidate's time");

    position_cases(s, &world);
    example_e4(s);
}

fn position_cases(s: &mut Suite, world: &World) {
    let r = e4(50_100_000, 998);
    let mut world = world.clone();
    let ix = world.hand(&r, 1_000);
    let other = named("token Y");
    world.init(feed(), other);
    let with = |k: Address| {
        let mut ix = ix.clone();
        ix.accounts[4].pubkey = k;
        ix
    };
    for (name, k, condition) in [
        ("the system program", SYSTEM, "the predecessor has to be shown even if it might be empty"),
        ("the predecessor's reference of another mint", ref_key(feed(), other).0, "account 4 is the predecessor's reference of token Y"),
        ("an empty address", named("nothing here"), "account 4 is an empty address, but not that of the predecessor's reference"),
        ("the reference of a FEED that is not the predecessor", ref_key(local_feed(), token()).0, "the address belongs to another program"),
    ] {
        s.refusal(&world, &format!("successor with {name} in position 4"), with(k), 1036, condition);
    }
    let mut own = ix.clone();
    own.accounts[4].pubkey = ref_key(successor(), token()).0;
    s.refusal(&world, "successor with its own reference in position 4", own, 1001, "accounts 0 and 4 are the same account");
    let mut accepted = world.clone();
    accepted.must(std::slice::from_ref(&ix));
    s.refusal(&accepted, "successor with history and the predecessor in position 4", ix.clone(), 1036, "after its first own round the successor no longer reads the predecessor");
    type Change = Box<dyn Fn(&mut Account)>;
    let set = |at: usize, v: u8| -> Change { Box::new(move |a: &mut Account| a.data[at] = v) };
    for (name, change, code, condition) in [
        ("another owner", Box::new(|a: &mut Account| a.owner = named("undeployed program")) as Change, 1036u32, "the account at the predecessor's address belongs to another program"),
        ("a missing byte", Box::new(|a| { a.data.pop(); }), 1036, "the predecessor reference is one byte short"),
        ("an additional byte", Box::new(|a| a.data.push(0)), 1036, "the predecessor reference is one byte long"),
        ("another magic", set(0, 0), 1036, "an account of the predecessor that is no valid mint reference is not an empty predecessor"),
        ("another bump", set(8, 0), 1036, "the stored bump does not give the address"),
        ("another mint", Box::new(|a| a.data[16] ^= 1), 1036, "the stored mint does not give the address"),
        ("an unknown flag", set(15, 2), 1020, "the predecessor reference carries flag bit 1"),
    ] {
        let mut broken = world.clone();
        broken.patch(ref_key(feed(), token()).0, change);
        s.refusal(&broken, &format!("successor and a predecessor reference with {name}"), ix.clone(), code, condition);
    }
    s.sequence("a successor refuses every nonzero reserved byte of the predecessor's reference", "Each reserved byte (212 to 223) is checked before the inherited reference is used", |t| {
        for at in 212..224 {
            let mut broken = world.clone();
            broken.patch(ref_key(feed(), token()).0, |a| a.data[at] = 1);
            t.send(&mut broken, &format!("byte {at}"), ix.clone(), 1020);
        }
    });
}

fn example_e4(s: &mut Suite) {
    let start = World::followed;
    s.sequence("E4: independence after the first own round", "A later round of the predecessor changes nothing in the successor", |t| {
        let mut world = start();
        let r = e4(50_000_000, 998);
        let ix = world.hand(&r, 1_000);
        t.send(&mut world, "successor first", ix, 0);
        step(t, &mut world, "the predecessor moves on", &e4(51_000_000, 1_028), 1_030, 0);
        t.stored(&world, "successor", successor(), &successor_holds(&r, 1_000, Some(-3)));
        let next = e4(50_500_000, 1_030);
        world.at(1_032).observe(successor(), &next);
        t.send(&mut world, "an own round older in price than the predecessor", ix_aggregate(successor(), &next, None), 0);
        t.stored(&world, "successor", successor(), &successor_holds(&next, 1_032, Some(-3)));
    });
    s.sequence("E4: the predecessor advances while the successor is armed", "The arming is void and the next round is judged against the new inherited reference", |t| {
        let mut world = start();
        let ix = world.hand(&e4(80_000_000, 998), 1_000);
        t.send(&mut world, "the successor arms", ix, 0);
        step(t, &mut world, "the predecessor accepts 52,000,000", &e4(52_000_000, 1_028), 1_030, 0);
        let next = e4(52_100_000, 1_058);
        let ix = world.hand(&next, 1_060);
        t.send(&mut world, "an inside round", ix, 0);
        t.stored(&world, "accepted, arming cleared", successor(), &successor_holds(&next, 1_060, Some(-3)));
    });
    s.sequence("E4: adoption with a live arming", "Adoption keeps arming, candidate and cooldown; the confirmation comes 300 s after the arming. The candidate comes from other pools because a record refuses the older round", |t| {
        let mut world = start();
        let old = e4(50_000_000, 968);
        let big = e4(80_000_000, 998).other_pools();
        let ix = world.hand(&big, 1_000);
        t.send(&mut world, "arm at 1,000", ix, 0);
        t.stored(&world, "armed", successor(), &successor_empty().armed(Arming::of(&big, 1_000, 968)));
        let ix = world.hand(&old, 1_001);
        t.send(&mut world, "adopt at 1,001", ix, 0);
        let adopted = successor_holds(&old, 1_001, Some(-3));
        t.stored(&world, "adopted, arming kept", successor(), &adopted.clone().armed(Arming::of(&big, 1_000, 968)));
        for (now, price, time) in [(1_270, 80_100_000, 1_268), (1_299, 80_200_000, 1_298)] {
            let r = e4(price, time);
            world.at(now).observe(successor(), &r);
            t.send(&mut world, &format!("replacement at {now}"), ix_aggregate(successor(), &r, None), 0);
            t.stored(&world, &format!("at {now}"), successor(), &adopted.clone().armed(Arming::of(&r, 1_000, 968).posted(slot_at(now))));
        }
        let last = e4(80_300_000, 1_299);
        world.at(1_300).observe(successor(), &last);
        t.send(&mut world, "confirmation at 1,300", ix_aggregate(successor(), &last, None), 0);
        t.stored(&world, "confirmed", successor(), &successor_holds(&last, 1_300, Some(-3)));
    });
    s.sequence("E4: adoption with an expired arming", "An arming that has expired is cleared by the adoption", |t| {
        let mut world = start();
        let ix = world.hand(&e4(80_000_000, 998).other_pools(), 1_000);
        t.send(&mut world, "arm at 1,000", ix, 0);
        let current = e4(50_100_000, 2_198);
        step(t, &mut world, "the predecessor accepts a new round", &current, 2_200, 0);
        let ix = world.hand(&current, 2_201);
        t.send(&mut world, "adopt at 2,201", ix, 0);
        t.stored(&world, "adopted without arming", successor(), &successor_holds(&current, 2_201, Some(-3)));
    });
    s.sequence("E4: sequence A, superseded rounds", "A successor that always receives the preceding round makes no progress: nine refusals, no history", |t| {
        let mut world = World::ready();
        let rounds: Vec<Round> = (0..10).map(|i| e4(50_000_000 + 1_000 * i as u64, 1_000 + 10 * i)).collect();
        step(t, &mut world, "the predecessor's first round", &rounds[0], 1_000, 0);
        for i in 1..10usize {
            step(t, &mut world, &format!("predecessor round {i}"), &rounds[i], rounds[i].obs_time, 0);
            let ix = world.hand(&rounds[i - 1], rounds[i - 1].obs_time + 11);
            t.send(&mut world, &format!("successor receives round {}", i - 1), ix, 1011);
        }
        t.stored(&world, "successor", successor(), &successor_empty());
    });
    s.sequence("E4: sequence B, the arming does not survive a changed reference", "An agreeing round after 300 s arms anew because the inherited reference changed", |t| {
        let mut world = start();
        for (now, price, time) in [(1_000, 80_000_000, 998), (1_270, 80_100_000, 1_268)] {
            let r = e4(price, time);
            let ix = world.hand(&r, now);
            t.send(&mut world, &format!("successor at {now}"), ix, 0);
            t.stored(&world, &format!("at {now}"), successor(), &successor_empty().armed(Arming::of(&r, 1_000, 968).posted(slot_at(now))));
        }
        step(t, &mut world, "the predecessor accepts 52,000,000 at 1,280", &e4(52_000_000, 1_278), 1_280, 0);
        let r = e4(80_200_000, 1_298);
        let ix = world.hand(&r, 1_300);
        t.send(&mut world, "successor at 1,300", ix, 0);
        t.stored(&world, "armed anew at 1,300", successor(), &successor_empty().armed(Arming::of(&r, 1_300, 1_278)));
    });
    s.sequence("the successor never shows a predecessor price", "Publish needs the successor's own history", |t| {
        let mut world = start();
        world.init_price(successor(), token(), S);
        t.send(&mut world, "publish before the first own round", ix_publish(successor(), token(), S), 1025);
        let ix = world.hand(&e4(80_000_000, 998), 1_000);
        t.send(&mut world, "arm", ix, 0);
        t.send(&mut world, "publish while armed without history", ix_publish(successor(), token(), S), 1025);
    });
}
