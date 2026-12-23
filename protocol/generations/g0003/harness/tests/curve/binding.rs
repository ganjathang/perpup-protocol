// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A curve with holders graduates only into the release that was the head at its first purchase
// (sections 7.2, 7.8 and 22.26). The model writes the binding at supply zero and clears it on a
// restart, so every step of the suite compares it as well.

fn binding_cases(s: &mut Suite) {
    s.group = "CRV-BIND";
    let site = site_a();
    let mint = site.shares(0);
    let bound = |world: &World| { let c = world.curve(&site); (c.key(crv::RELEASE), c.u(crv::HEAD)) };
    let (first, second, none) = ((release_key(1), 1), (release_key(2), 2), (ZERO, 0));
    let version = |ix: Instruction, v: u64| edited(&ix, |d, _| put(d, 29, &v.to_le_bytes()));

    let mut world = World::open();
    let early = ix_buy(&world, &site, "alice", 1_000_000);
    world.release(next_wrapper());
    world.share_account("alice", mint);
    s.code(&world, "binding: purchase of an empty curve signed before an activation", early, &[&wallet("alice")], 1157, "the head changed after the buyer signed, and nothing binds the curve yet");
    let step = step_buy(&mut world, &site, "alice", 1_000_000);
    s.step(&mut world, "binding: first purchase", "An empty curve is bound to the head of that moment, not to the head at its opening", &step)
        .check(bound(&world) == second, "the curve names release 2");

    let mut world = World::funded();
    let signed = ix_buy(&world, &site, "alice", 1_000_000);
    world.release(next_wrapper());
    let step = Step { ixs: vec![signed.clone()], ..step_buy(&mut world, &site, "alice", 1_000_000) };
    s.code(&world, "binding: purchase for the head's version", version(signed, 2), &[&wallet("alice")], 1157, "the curve is bound to release 1 and cannot reach the head");
    s.step(&mut world, "binding: purchase after an activation", "A curve with holders keeps its release and stays open; a purchase signed before the activation still holds", &step)
        .check(bound(&world) == first && world.head_version() == 2, "the curve names release 1");

    // Whoever fills the open part decides nothing about the destination.
    let step = step_buy(&mut world, &site, "carol", 2 * TARGET);
    s.step(&mut world, "binding: somebody fills the curve after an activation", "The last purchase does not move the holders to another release", &step).check(bound(&world) == first, "the curve names release 1");
    let mut hostile = world.graduation_of(site, 0xf7, 1, vec![0; 10], next_wrapper());
    hostile.wrapper.accounts[2].pubkey = release_key(2);
    hostile.finalize.accounts[2].pubkey = release_key(2);
    put(&mut hostile.wrapper.data, 1, &2u64.to_le_bytes());
    s.graduation_code(&world, "binding: graduation of the filled curve into the new release", &hostile, 1102, "the curve is bound to the release of its first holder");
    let mut full = world.clone();
    let own = full.graduation();
    s.graduates(&mut full, "binding: graduation into the bound release after an activation", "The curve graduates into the release its holders bought into, whatever the head is", &own)
        .check(bound(&full) == first && full.head_version() == 2, "release 1 got the reserve while release 2 is the head");
    let mut twice = world.clone();
    twice.release(next_wrapper());
    let own = twice.graduation();
    s.graduates(&mut twice, "binding: graduation after two activations", "Older releases stay valid destinations of the curves bound to them", &own).check(twice.head_version() == 3, "release 3 is the head");

    world.wait(600);
    let step = step_reopen(&mut world, &site);
    s.step(&mut world, "binding: reopening", "A reopened curve keeps its release", &step).check(bound(&world) == first, "the curve names release 1");
    let step = step_sell(&mut world, &site, "alice", 1_000_000, false);
    s.step(&mut world, "binding: sale after an activation", "A sale reads no release", &step).check(bound(&world) == first, "the curve names release 1");
    let step = step_buy(&mut world, &site, "bob", 2 * TARGET);
    s.step(&mut world, "binding: refill of the reopened curve", "A second filling keeps the release too", &step).check(bound(&world) == first, "the curve names release 1");

    let mut sold = world.clone();
    for user in ["alice", "bob"] {
        let held = sold.tokens(shares_of(user, mint));
        sold.run(|w| step_sell(w, &site, user, held, true));
    }
    let held = sold.tokens(shares_of("carol", mint));
    let step = step_sell(&mut sold, &site, "carol", held, false);
    s.step(&mut sold, "binding: sale of the last shares", "Without holders the binding ends", &step).check(bound(&sold) == none, "no release is stored");
    let step = step_buy(&mut sold, &site, "bob", 1_000_000);
    s.step(&mut sold, "binding: purchase after the last sale", "The next first purchase binds the curve to the head", &step).check(bound(&sold) == second, "the curve names release 2");

    for user in ["alice", "bob", "carol"] {
        let held = world.tokens(shares_of(user, mint));
        world.run(|w| step_burn(w, user, mint, held));
    }
    let step = step_buy(&mut world, &site, "bob", 1_000_000);
    s.step(&mut world, "binding: purchase over a reserve without holders", "BuyV1 is refused: burned shares do not open the reserve to another release", &step)
        .check(bound(&world) == first, "the refused purchase left the binding alone");
}
