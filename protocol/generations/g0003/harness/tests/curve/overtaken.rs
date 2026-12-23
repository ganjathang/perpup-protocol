// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The next epoch of a mint whose funding curve is bound to a release older than the head (sections
// 6.1, 7.1 and 22.26). The older curve keeps its purchases, sales and its own graduation.

fn overtaken_cases(s: &mut Suite) {
    s.group = "CRV-OVERTAKEN";
    let (site, next) = (site_a(), Site::new("mint A", 1));
    let mint = site.shares(0);
    let register = |code| Expect::Code("Register", code);
    let opener = opener();
    let signers = [&opener];

    let world = World::funded();
    s.refused(&world, "overtaken: funding curve bound to the head", ix_open(&world, &next), &signers, register(1217), "the mint already funds a market of the head");
    let mut world = World::open();
    world.release(next_wrapper());
    s.refused(&world, "overtaken: empty funding curve", ix_open(&world, &next), &signers, register(1217), "an empty curve binds itself to the head");
    let mut base = World::funded();
    base.release(next_wrapper());
    let ix = ix_open(&base, &next);
    let named_last = |k| edited(&ix, |_, a| a[12] = w(k));
    let mut world = base.clone();
    let copy = world.copy_of(site.key);
    s.refused(&world, "overtaken: copy of the funding curve", named_last(copy), &signers, register(1217), "account 12 is not the curve that holds the slot");
    world.run(|w| step_open_at(w, &site_b()));
    s.refused(&world, "overtaken: curve of another mint", named_last(site_b().key), &signers, register(1217), "account 12 is not the curve that holds the slot");
    s.code(&base, "overtaken: funding curve is read-only", edited(&ix, |_, a| a[12] = r(site.key)), &signers, 1152, "the older curve is marked");

    let step = step_open_at(&mut base, &next);
    let before = base.curve(&site);
    s.step(&mut base, "overtaken: next epoch beside a curve of an older release", "Anyone may open the next epoch; of the older curve only the mark changes", &step);
    let changed: Vec<usize> = (0..576).filter(|at| before.0[*at] != base.curve(&site).0[*at]).collect();
    s.rows.last_mut().unwrap().check(changed == [crv::OVERTAKEN], "one byte of the older curve changed");
    let third = Site::new("mint A", 2);
    s.refused(&base, "overtaken: a third epoch", edited(&ix_open(&base, &third), |_, a| a[12] = w(site.key)), &signers, register(1217), "the slot is held by the curve of epoch 1");

    // Both curves live side by side.
    let step = step_sell(&mut base, &site, "alice", 1_000_000, false);
    s.step(&mut base, "overtaken: sale", "Holders of the older curve sell as before", &step);
    let step = step_buy(&mut base, &next, "bob", 3_000_000);
    s.step(&mut base, "overtaken: purchase of the new curve", "The new curve binds to the head", &step).check(base.curve(&next).u(crv::HEAD) == 2, "it is bound to release 2");
    let step = step_buy(&mut base, &site, "carol", 2 * TARGET);
    s.step(&mut base, "overtaken: purchase that fills the older curve", "The older curve still sells shares under its own release", &step);
    let slot = base.data(slot_key(site.mint));
    let mut older_first = base.clone();
    let g = older_first.graduation();
    s.graduates(&mut older_first, "overtaken: graduation of the older curve", "It graduates into its own release and leaves the slot of the newer epoch alone", &g)
        .check(older_first.data(slot_key(site.mint))[16..] == slot[16..], "of the slot only the number of markets changed");
    older_first.run(|w| step_buy(w, &next, "bob", 2 * TARGET));
    let g = older_first.graduation_of(next, 0xf8, 1, vec![0; 10], next_wrapper());
    s.graduates(&mut older_first, "overtaken: graduation of the newer curve after it", "Both markets of the mint exist under different releases", &g);
    let again = older_first.graduation().flags(fault::SKIP_CREATION);
    s.graduation_code(&older_first, "overtaken: second graduation of the older curve", &again, 1118, "the curve graduated");
    let mut newer_first = base.clone();
    newer_first.run(|w| step_buy(w, &next, "bob", 2 * TARGET));
    let g = newer_first.graduation_of(next, 0xf8, 1, vec![0; 10], next_wrapper());
    newer_first.must(&g.ixs(), &[&opener]);
    let g = newer_first.graduation();
    s.graduates(&mut newer_first, "overtaken: graduation of the older curve after the newer one", "The last market of the slot stays the one of the newer epoch", &g)
        .check(key_at(&newer_first.data(slot_key(site.mint)), 80) == next.record().0, "the slot names the market of epoch 1");
    s.refused(&newer_first, "overtaken: next epoch while the newer market is current", ix_open(&newer_first, &third), &signers, register(1218), "the market of an older release frees nothing");

    several_overtaken(s);

    // Without holders an overtaken curve is over.
    let mut empty = World::funded();
    empty.release(next_wrapper());
    let mut burned = empty.clone();
    for world in [&mut empty, &mut burned] { world.run(|w| step_open_at(w, &next)); }
    for user in ["alice", "bob"] {
        let held = empty.tokens(shares_of(user, mint));
        let step = step_sell(&mut empty, &site, user, held, false);
        s.step(&mut empty, &format!("overtaken: {user} sells everything"), "The whole reserve leaves through ordinary sales", &step);
        burned.run(|w| step_burn(w, user, mint, held));
    }
    let step = step_buy(&mut empty, &site, "bob", 1_000_000);
    s.step(&mut empty, "overtaken: purchase after the last sale", "BuyV1 is refused: the mint funds its next market in the newer epoch", &step).check(step.expect == Expect::Code("Curve", 1198), "the model says 1198");
    burned.run(|w| step_recovery(w, &site));
    let step = step_buy(&mut burned, &site, "bob", 1_000_000);
    s.step(&mut burned, "overtaken: purchase after a recovery reset", "BuyV1 is refused: the reset does not remove the mark", &step).check(step.expect == Expect::Code("Curve", 1198), "the model says 1198");
}

/// Three epochs of one mint overtaken at the same time, each bound to its own release, beside the
/// funding curve of the fourth.
fn several_overtaken(s: &mut Suite) {
    let sites = [site_a(), Site::new("mint A", 1), Site::new("mint A", 2), Site::new("mint A", 3)];
    let register = |code| Expect::Code("Register", code);
    let mut base = World::funded();
    base.release(next_wrapper());
    base.run(|w| step_open_at(w, &sites[1]));
    for next in [2, 3] {
        let step = step_buy(&mut base, &sites[next - 1], "bob", 3_000_000);
        s.step(&mut base, &format!("overtaken: curve of epoch {} binds to the head", next - 1), "Its first purchase binds it", &step);
        base.release(next_wrapper());
        let step = step_open_at(&mut base, &sites[next]);
        s.step(&mut base, &format!("overtaken: epoch {next} beside {next} overtaken curves"), "Each release overtakes the curve that holds the slot", &step);
    }
    let marks: Vec<u8> = sites.iter().map(|x| base.curve(x).0[crv::OVERTAKEN]).collect();
    let releases: Vec<u64> = sites[..3].iter().map(|x| base.curve(x).u(crv::HEAD)).collect();
    let row = s.rows.last_mut().unwrap();
    row.check(marks == [1, 1, 1, 0], &format!("the three older curves are marked: {marks:?}"));
    row.check(releases == [1, 2, 3], &format!("each keeps its own release: {releases:?}"));
    s.refused(&base, "overtaken: epoch beside a holder that was never bought", ix_open(&base, &Site::new("mint A", 4)), &[&opener()], register(1217), "the curve of epoch 3 binds itself to the head");

    let slot = base.data(slot_key(sites[0].mint));
    for (epoch, site) in sites[..3].iter().enumerate() {
        let step = step_buy(&mut base, site, "carol", 1_000_000);
        s.step(&mut base, &format!("overtaken: purchase of epoch {epoch} among several"), "Every overtaken curve still sells shares under its own release", &step);
        let step = step_sell(&mut base, site, "carol", 100_000, false);
        s.step(&mut base, &format!("overtaken: sale of epoch {epoch} among several"), "Holders of every overtaken curve sell", &step);
    }
    s.rows.last_mut().unwrap().check(base.data(slot_key(sites[0].mint)) == slot, "trading on overtaken curves leaves the slot as it is");

    // Graduations in an order that is not that of the epochs.
    let mut world = base.clone();
    for epoch in [1, 0, 2] {
        world.run(|w| step_buy(w, &sites[epoch], "bob", 2 * TARGET));
        let g = if epoch == 0 { world.graduation() } else { world.graduation_of(sites[epoch], 0xf8, 1, vec![0; 10], next_wrapper()) };
        s.graduates(&mut world, &format!("overtaken: graduation of epoch {epoch} among several"), "Each graduates into its own release and leaves the funding curve of the slot alone", &g)
            .check(world.data(slot_key(sites[0].mint))[16..] == slot[16..], "of the slot only the number of markets changed");
    }
    let user = sites[3];
    let step = step_buy(&mut world, &user, "alice", 2 * TARGET);
    s.step(&mut world, "overtaken: the funding curve after three graduations", "The holder of the slot is untouched by the older markets", &step);
    let g = world.graduation_of(user, 0xf8, 1, vec![0; 10], next_wrapper());
    s.graduates(&mut world, "overtaken: fourth market of the mint", "Four markets of one mint exist, the slot naming the last one", &g)
        .check(key_at(&world.data(slot_key(sites[0].mint)), 80) == user.record().0, "the slot names the market of epoch 3");

    // One of them runs empty while the others live.
    for user in ["carol", "bob"] {
        let held = base.tokens(shares_of(user, sites[1].shares(0)));
        let step = step_sell(&mut base, &sites[1], user, held, false);
        s.step(&mut base, &format!("overtaken: {user} leaves the middle epoch"), "Every holder of one overtaken curve sells everything", &step);
    }
    let step = step_buy(&mut base, &sites[1], "bob", 1_000_000);
    s.step(&mut base, "overtaken: purchase of the emptied middle epoch", "BuyV1 is refused", &step).check(step.expect == Expect::Code("Curve", 1198), "the model says 1198");
    let step = step_buy(&mut base, &sites[0], "bob", 1_000_000);
    s.step(&mut base, "overtaken: oldest epoch beside an emptied one", "The other overtaken curves keep selling", &step);
}
