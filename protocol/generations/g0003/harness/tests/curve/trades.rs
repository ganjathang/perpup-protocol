// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Open, BuyV1, SellV1 and Reopen (sections 7.1 to 7.4).

/// Token accounts nobody could use what arrives in, and accounts that are not plain.
fn unusable_accounts(world: &mut World, site: &Site, mint: Address, owner: Address) -> Vec<(&'static str, Address)> {
    let mut all = vec![];
    let mut add = |world: &mut World, name: &'static str, change: &dyn Fn(&mut Vec<u8>, Address)| {
        let k = named(&format!("unusable account for {mint}: {name}"));
        let mut d = token_bytes(mint, owner, 0);
        change(&mut d, k);
        world.seed(k, d);
        all.push((name, k));
    };
    add(world, "of another mint", &|d, _| put(d, 0, named("mint B").as_ref()));
    add(world, "not initialised", &|d, _| d[108] = 0);
    add(world, "frozen", &|d, _| d[108] = 2);
    add(world, "with a delegate", &|d, _| { d[72] = 1; put(d, 76, named("delegate").as_ref()); });
    add(world, "with a close authority", &|d, _| { d[129] = 1; put(d, 133, named("closer").as_ref()); });
    add(world, "under the curve", &|d, _| put(d, 32, site.key.as_ref()));
    add(world, "under the Curve program", &|d, _| put(d, 32, curve_program().as_ref()));
    add(world, "under the system program", &|d, _| put(d, 32, SYSTEM.as_ref()));
    add(world, "under the incinerator", &|d, _| put(d, 32, INCINERATOR.as_ref()));
    add(world, "under itself", &|d, k| put(d, 32, k.as_ref()));
    let copy = named(&format!("third-party token account for {mint}"));
    world.third_party(copy, token_bytes(mint, owner, 0));
    all.push(("of a third-party program", copy));
    all
}

fn open_cases(s: &mut Suite) {
    s.group = "CRV-OPEN";
    let base = World::with_head();
    let site = site_a();
    let ix = ix_open(&base, &site);
    let signer = opener();
    let signers = [&signer];
    let at = |position: usize, k: Address| edited(&ix, |_, a| a[position].pubkey = k);
    // Section 7.1, in the order of its checks.
    s.code(&base, "open: another token program", at(6, third_party()), &signers, 1152, "account 6 is not the classic Token program");
    s.code(&base, "open: another system program", at(7, third_party()), &signers, 1152, "account 7 is not the system program");
    s.code(&base, "open: another Register program", at(10, third_party()), &signers, 1152, "account 10 is not the Register");
    s.code(&base, "open: another quote mint", at(5, named("mint B")), &signers, 1152, "account 5 is not the quote mint");
    s.code(&base, "open: mint in the data differs", at(11, named("mint B")), &signers, 1152, "the mint key in the data is not account 11");
    s.refused(&base, "open: payer did not sign", edited(&ix, |_, a| a[0].is_signer = false), &[], UNSIGNED, "the payer must sign");
    for (name, mint) in [("the quote mint", quote()), ("the source quote mint", key(ids::SOURCE_QUOTE_MINT))] {
        let mut ix = ix_open(&base, &Site::at(mint, 0));
        // Position 5 already holds the quote mint, so its curve needs the exact forbidden key once.
        if mint == quote() { ix.accounts[5].pubkey = named("mint B"); }
        let code = if mint == quote() { 1152 } else { 1194 };
        s.code(&base, &format!("open: curve for {name}"), ix, &signers, code, if code == 1152 { "the collateral mint would stand at two positions" } else { "the source quote mint gets no curve" });
    }
    // The coin mint names a coin of the source cluster. This cluster need not have an account there.
    for (name, coin, proves) in [
        ("coin without a mint account", "absent coin", "A coin whose mint account does not exist on this cluster gets a curve that sells and buys back"),
        ("coin of a Token-2022 mint", "token-2022 coin", "A coin whose mint belongs to Token-2022 gets a curve that sells and buys back"),
    ] {
        let mut world = base.clone();
        if coin == "absent coin" { world.absent_coin(coin); } else { world.token_2022_coin(coin); }
        let site = Site::new(coin, 0);
        let step = step_open_at(&mut world, &site);
        s.step(&mut world, &format!("open: {name}"), proves, &step);
        // A refused opening is reported above; nothing can follow it.
        if !world.exists(site.key) { continue; }
        let step = step_buy(&mut world, &site, "alice", 10_000_000);
        s.step(&mut world, &format!("buy: {name}"), proves, &step);
        let shares = world.tokens(shares_of("alice", site.shares(0))) / 2;
        let step = step_sell(&mut world, &site, "alice", shares, false);
        s.step(&mut world, &format!("sell: {name}"), proves, &step);
    }
    let mut world = base.clone();
    let copy = world.copy_of(config_key());
    s.code(&world, "open: copied config", at(8, copy), &signers, 1100, "the config is a third party's copy");
    s.code(&base, "open: release as config", at(8, release_key(1)), &signers, 1100, "account 8 is a Register account of another type");
    for (name, offset, value) in [("target below the range", 176, 999_999), ("target above the range", 176, 1_000_000_000_001), ("fee below the range", 184, 79), ("fee above the range", 184, 111)] {
        let mut world = base.clone();
        world.patch_u64(config_key(), offset, value);
        s.code(&world, &format!("open: {name}"), ix.clone(), &signers, 1165, "the setting is outside the range compiled into the Curve");
    }
    for (position, name) in [(1, "curve"), (2, "share mint"), (3, "reserve escrow"), (4, "fee escrow")] {
        s.code(&base, &format!("open: {name} at another address"), at(position, named("another address")), &signers, 1191, &format!("the {name} is not at its derived address"));
    }
    // A supplied bump does not exist: a second valid bump cannot be used.
    let mut world = base.clone();
    let step = step_open(&mut world);
    s.step(&mut world, "open: first curve of a mint", "Curve, share mint, both escrows and the mint slot are created with the current terms", &step);
    let mut twice = world.clone();
    let mut again = ix_open(&twice, &site);
    again.accounts[12].pubkey = SYSTEM;
    s.refused(&twice, "open: the same curve again", again, &signers, Expect::Code("Curve", 1191), "the curve exists");
    twice.run(|w| step_buy(w, &site, "alice", 10_000_000));
    let mut later = ix_open(&twice, &Site::new("mint A", 1));
    later.accounts[12].pubkey = SYSTEM;
    s.refused(&twice, "open: second epoch while the first curve is open", later, &signers, Expect::Code("Register", 1217), "the Register refuses a second funding curve of the mint");
    let step = step_open_at(&mut world, &site_b());
    s.step(&mut world, "open: another mint at the same time", "Curves of two mints do not touch each other", &step);

    // The next curve of a mint, once the release of the first is no longer the head.
    let mut world = World::graduated();
    let second = Site::new("mint A", 1);
    let ix = ix_open(&world, &second);
    s.refused(&world, "open: next curve while the market is current", ix, &signers, Expect::Code("Register", 1218), "the Register refuses while the last market is neither resolved nor superseded");
    world.release(next_wrapper());
    let mut wrong = ix_open(&world, &second);
    wrong.accounts[12].pubkey = SYSTEM;
    s.refused(&world, "open: next curve without the last market record", wrong, &signers, Expect::Code("Register", 1270), "position 12 must name the last market record");
    let step = step_open_at(&mut world, &second);
    s.step(&mut world, "open: next curve of a mint", "Epoch 1 opens after a newer release became the head; the first curve is untouched", &step);

    // CRV-TARGET: a curve keeps the terms it opened with.
    s.group = "CRV-TARGET";
    let mut world = World::open();
    world.must(&[ix_set_params(&world, 2 * TARGET, 110)], &[&operator()]);
    let step = step_buy(&mut world, &site, "alice", 2 * TARGET);
    s.step(&mut world, "terms: a later change leaves an open curve alone", "An open curve fills at its own target with its own fee after the operator changed both", &step)
        .check(world.curve(&site).u(crv::RESERVE) == TARGET, "the curve is full at the target it opened with");
    let terms = |world: &World| { let c = world.curve(&site); (c.u(crv::TARGET), c.u(crv::FEE_BPS), c.u(crv::TERMS)) };
    world.wait(600);
    world.run(|w| step_reopen(w, &site));
    let held = world.tokens(shares_of("alice", site.shares(0)));
    let mut burned = world.clone();
    let step = step_sell(&mut world, &site, "alice", held, false);
    s.step(&mut world, "terms: after the sale of the last shares", "The restarted curve keeps its own target and fee, not the operator's present ones", &step)
        .check(terms(&world) == (TARGET, FEE_BPS, 1), "target, fee and terms version are those of the opening");
    burned.run(|w| step_burn(w, "alice", site.shares(0), held));
    let step = step_recovery(&mut burned, &site);
    s.step(&mut burned, "terms: after the recovery reset", "The restarted curve keeps its own target and fee, not the operator's present ones", &step)
        .check(terms(&burned) == (TARGET, FEE_BPS, 1), "target, fee and terms version are those of the opening");
    let step = step_open_at(&mut world, &site_b());
    s.step(&mut world, "terms: a new curve takes the new terms", "A curve opened after the change copies target, fee and version", &step)
        .check(world.curve(&site_b()).u(crv::TERMS) == 2, "the terms version is the new one");
}

fn trade_cases(s: &mut Suite) {
    let site = site_a();
    s.group = "CRV-BUY";
    let empty = World::open();
    let base = World::funded();
    let mint = site.shares(0);
    let alice = wallet("alice");
    let signers = [&alice];
    let ix = ix_buy(&base, &site, "alice", 1_000_000);
    let term = |offset: usize, bytes: &[u8]| edited(&ix, |d, _| put(d, offset, bytes));
    let at = |position: usize, k: Address| edited(&ix, |_, a| a[position].pubkey = k);

    s.refused(&base, "buy: buyer did not sign", edited(&ix, |_, a| a[0].is_signer = false), &[], UNSIGNED, "the buyer must sign");
    s.code(&base, "buy: another quote mint", at(4, named("mint B")), &signers, 1152, "account 4 is not the quote mint");
    s.code(&base, "buy: another token program", at(8, third_party()), &signers, 1152, "account 8 is not the classic Token program");
    s.code(&base, "buy: another epoch", term(17, &1u16.to_le_bytes()), &signers, 1160, "the buyer signed another epoch");
    s.code(&base, "buy: another reset nonce", term(19, &1u16.to_le_bytes()), &signers, 1161, "the buyer signed another reset nonce");
    s.code(&base, "buy: another terms version", term(21, &2u64.to_le_bytes()), &signers, 1158, "the buyer signed other terms");
    s.code(&base, "buy: another release version", term(29, &2u64.to_le_bytes()), &signers, 1157, "the buyer signed the version of another release");
    let mut world = base.clone();
    let copy = world.copy_of(config_key());
    s.code(&world, "buy: copied config", at(9, copy), &signers, 1167, "account 9 is a third party's copy of the config");
    s.code(&base, "buy: release as config", at(9, release_key(1)), &signers, 1167, "account 9 is not the Register's config");
    let mut world = base.clone();
    world.run(|w| step_open_at(w, &site_b()));
    for (position, name, k) in [(2, "share mint", site_b().shares(0)), (5, "reserve escrow", site_b().escrow()), (7, "fee escrow", site_b().fee_escrow())] {
        s.code(&world, &format!("buy: {name} of another curve"), at(position, k), &signers, 1168, &format!("the {name} is not the one stored in the curve"));
    }
    s.code(&world, "buy: curve of another mint", at(1, site_b().key), &signers, 1168, "the accounts belong to another curve");
    let mut world = base.clone();
    for (name, k) in unusable_accounts(&mut world, &site, mint, alice.pubkey()) {
        s.code(&world, &format!("buy: share account {name}"), at(3, k), &signers, 1175, &format!("the share destination is an account {name}"));
    }
    for (name, spend) in [("nothing", 0), ("one atom, less than the fee leaves", 1)] {
        let step = step_buy(&mut empty.clone(), &site, "alice", spend);
        let mut world = empty.clone();
        world.share_account("alice", mint);
        s.step(&mut world, &format!("buy: maximum spend of {name}"), "BuyV1 is refused: the net amount is zero", &step).check(step.expect == Expect::Code("Curve", 1173), "the model says 1173");
    }
    let expected = base.curve(&site).purchase(1_000_000).ok().expect("a purchase").minted;
    s.code(&base, "buy: one share more than the quote", term(9, &(expected + 1).to_le_bytes()), &signers, 1174, "fewer shares than the buyer's minimum");
    let mut world = base.clone();
    s.accepted(&mut world, "buy: exactly the minimum", "The buyer's minimum is met exactly", term(9, &expected.to_le_bytes()), &signers)
        .check(world.tokens(shares_of("alice", mint)) - base.tokens(shares_of("alice", mint)) == expected, "the buyer got exactly the minimum");

    let mut world = empty.clone();
    for (name, user, spend) in [("first purchase", "alice", 10_000_000), ("smallest purchase", "bob", 2), ("purchase with an odd amount", "bob", 7_777_777)] {
        let step = step_buy(&mut world, &site, user, spend);
        s.step(&mut world, &format!("buy: {name}"), "Net amount, fee, shares and the whole curve account follow section 7.2", &step);
    }
    let step = step_buy(&mut world, &site, "carol", 2 * TARGET);
    s.step(&mut world, "buy: last purchase", "The last buyer pays only what is missing, and the curve freezes", &step)
        .check(world.curve(&site).u(crv::RESERVE) == TARGET && world.curve(&site).phase() == FROZEN, "the reserve is exactly the target and the curve is frozen");
    let ix = ix_buy(&world, &site, "alice", 1_000_000);
    s.code(&world, "buy: frozen curve", ix, &signers, 1172, "the curve is not open");
    world.wait(600);
    world.run(|w| step_reopen(w, &site));
    let ix = ix_buy(&world, &site, "alice", 1_000_000);
    s.code(&world, "buy: reopened full curve", ix, &signers, 1172, "the curve is open but full");
    let held = world.tokens(shares_of("alice", mint));
    world.run(|w| step_sell(w, &site, "alice", held, false));
    let step = step_buy(&mut world, &site, "bob", 2 * TARGET);
    s.step(&mut world, "buy: a reopened curve fills again", "A reopened curve does not freeze a second time", &step)
        .check(world.curve(&site).u(crv::RESERVE) == TARGET && world.curve(&site).phase() == OPEN, "the curve is full and open");

    // Holders burned every share directly in the Token program; the reserve has no owner.
    let world = ownerless();
    let ix = ix_buy(&world, &site, "alice", 1_000_000);
    s.code(&world, "buy: reserve without holders", ix, &signers, 1171, "a new buyer would own a reserve that others paid");
    s.group = "CRV-GRADUATED";
    let world = World::graduated();
    let ix = ix_buy(&world, &site, "alice", 1_000_000);
    s.code(&world, "buy: graduated curve", ix, &signers, 1172, "the curve graduated");
    let ix = ix_sell(&world, &site, "alice", 1, true);
    s.code(&world, "sell: graduated curve", ix, &signers, 1176, "the curve graduated");

    sell_cases(s, &base);
    reopen_cases(s);
}

/// A curve with a reserve whose shares were all burned outside the Curve.
fn ownerless() -> World {
    let mut world = World::funded();
    for user in ["alice", "bob"] {
        let mint = site_a().shares(0);
        let held = world.tokens(shares_of(user, mint));
        world.run(|w| step_burn(w, user, mint, held));
    }
    world
}

fn sell_cases(s: &mut Suite, base: &World) {
    s.group = "CRV-SELL";
    let site = site_a();
    let mint = site.shares(0);
    let alice = wallet("alice");
    let signers = [&alice];
    let held = base.tokens(shares_of("alice", mint));
    let ix = ix_sell(base, &site, "alice", held / 3, false);
    let at = |position: usize, k: Address| edited(&ix, |_, a| a[position].pubkey = k);
    s.refused(base, "sell: seller did not sign", edited(&ix, |_, a| a[0].is_signer = false), &[], UNSIGNED, "the seller must sign");
    s.code(base, "sell: another quote mint", at(4, named("mint B")), &signers, 1152, "account 4 is not the quote mint");
    s.code(base, "sell: another token program", at(8, third_party()), &signers, 1152, "account 8 is not the classic Token program");
    for flags in [2u8, 3, 128] {
        s.code(base, &format!("sell: flags {flags}"), edited(&ix, |d, _| d[17] = flags), &signers, 1152, "only flag bit 0 is defined");
    }
    let mut world = base.clone();
    world.run(|w| step_open_at(w, &site_b()));
    for (position, name, k) in [(2, "share mint", site_b().shares(0)), (5, "reserve escrow", site_b().escrow()), (7, "fee escrow", site_b().fee_escrow())] {
        s.code(&world, &format!("sell: {name} of another curve"), at(position, k), &signers, 1168, &format!("the {name} is not the one stored in the curve"));
    }
    s.code(base, "sell: no shares", ix_sell(base, &site, "alice", 0, true), &signers, 1177, "zero shares");
    let supply = base.supply(mint);
    s.code(base, "sell: more than the supply", ix_sell(base, &site, "alice", supply + 1, true), &signers, 1177, "more shares than exist");
    s.refused(base, "sell: more than the seller holds", ix_sell(base, &site, "alice", held + 1, true), &signers, Expect::Code("Token", 1), "the Token program refuses the burn");
    s.refused(base, "sell: shares of somebody else", at(3, shares_of("bob", mint)), &signers, Expect::Code("Token", 4), "the Token program refuses a foreign signature");
    let mut world = base.clone();
    for (name, owner) in [("system program", SYSTEM), ("incinerator", INCINERATOR)] {
        let k = named(&format!("shares under the {name}"));
        world.seed(k, token_bytes(mint, owner, 0));
        s.code(&world, &format!("sell: shares under the {name}"), at(3, k), &signers, 1175, "nobody can sign for this source");
    }
    let copy = world.copy_of(shares_of("alice", mint));
    s.code(&world, "sell: shares in a third-party account", at(3, copy), &signers, 1175, "the source is not a classic token account");
    for (name, k) in unusable_accounts(&mut world, &site, quote(), alice.pubkey()) {
        s.code(&world, &format!("sell: quote account {name}"), at(6, k), &signers, 1175, &format!("the quote destination is an account {name}"));
    }
    s.code(base, "sell: one share atom without the flag", ix_sell(base, &site, "alice", 1, false), &signers, 1179, "the output rounds to zero and the seller did not accept that");
    let sale = base.curve(&site).sale(held / 3, supply, false).ok().expect("a sale");
    let minimum = |value: u64| edited(&ix, |d, _| put(d, 9, &value.to_le_bytes()));
    s.code(base, "sell: one atom above the quote", minimum(sale.out - sale.fee + 1), &signers, 1178, "less than the seller's minimum");
    let mut world = base.clone();
    s.accepted(&mut world, "sell: exactly the minimum", "The seller's minimum is met exactly", minimum(sale.out - sale.fee), &signers)
        .check(world.tokens(quote_of("alice")) - base.tokens(quote_of("alice")) == sale.out - sale.fee, "the seller got exactly the minimum");

    let mut world = base.clone();
    for (name, user, amount, zero) in [("part of a holding", "alice", held / 3, false), ("one share atom with the flag", "bob", 1, true), ("the rest of a holding", "alice", held - held / 3, false)] {
        let step = step_sell(&mut world, &site, user, amount, zero);
        s.step(&mut world, &format!("sell: {name}"), "Output, fee and the whole curve account follow section 7.3", &step);
    }
    // Rounding always favours the reserve, so something is left that only the last seller gets.
    let left = world.tokens(shares_of("bob", mint));
    let reserve = world.curve(&site).u(crv::RESERVE);
    let formula = { let c = world.curve(&site); (u128::from(left) * c.w(crv::VQ) / (c.w(crv::VS) + u128::from(left))) as u64 };
    let step = step_sell(&mut world, &site, "bob", left, false);
    s.step(&mut world, "sell: last outstanding shares", "The last outstanding shares receive the whole contractual reserve", &step)
        .check(formula <= reserve, "the price formula gives no more than the reserve")
        .check(world.curve(&site).u(crv::RESERVE) == 0 && world.tokens(site.escrow()) == 0, "nothing of the reserve is left")
        .metric("roundingRemainderAtoms", reserve - formula);
    let step = step_buy(&mut world, &site, "carol", 3_000_000);
    s.step(&mut world, "buy: after everybody left", "An empty curve accepts a new first buyer", &step);
    let world = World::full();
    let ix = ix_sell(&world, &site, "alice", held, false);
    s.code(&world, "sell: frozen curve", ix, &signers, 1176, "the curve is not open");
}

fn reopen_cases(s: &mut Suite) {
    s.group = "CRV-REOPEN";
    let site = site_a();
    let base = World::full();
    s.code(&World::funded(), "reopen: open curve", ix_reopen(&site), &[], 1180, "the curve is not frozen");
    s.code(&World::graduated(), "reopen: graduated curve", ix_reopen(&site), &[], 1180, "the curve graduated");
    for (seconds, name) in [(0, "at once"), (599, "one second early")] {
        let mut world = base.clone();
        world.wait(seconds);
        s.code(&world, &format!("reopen: {name}"), ix_reopen(&site), &[], 1181, "600 seconds have not passed since the curve froze");
    }
    for (seconds, name) in [(600, "after exactly 600 seconds"), (86_400, "a day later")] {
        let mut world = base.clone();
        world.wait(seconds);
        let step = step_reopen(&mut world, &site);
        s.step(&mut world, &format!("reopen: {name}"), "Anyone reopens a full curve that did not graduate; no funds move", &step);
        let held = world.tokens(shares_of("alice", site.shares(0)));
        let step = step_sell(&mut world, &site, "alice", held, false);
        s.step(&mut world, &format!("reopen: sale {name}"), "Holders of a reopened curve can sell", &step);
    }
    let mut world = base.clone();
    world.wait(600);
    world.clock(world.now().0, BASE_TIME - 5);
    s.code(&world, "reopen: clock before the freezing time", ix_reopen(&site), &[], 1181, "a clock that went back never counts as waiting time");
}
