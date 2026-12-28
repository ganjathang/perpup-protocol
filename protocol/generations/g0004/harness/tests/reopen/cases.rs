// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The whole way to a second market, every condition by one atom, and what the old pool still owes.

fn hex(d: &[u8]) -> String { d.iter().map(|b| format!("{b:02x}")).collect() }

impl World {
    /// What `client/reopen-vectors.mjs` reads and builds for the coin of `p`.
    fn client_on(&self, p: &Pool) -> serde_json::Value {
        let (rent_base, rent_per_byte) = self.rent_terms();
        let text = |k: Address| k.to_string();
        let slot = self.data(slot_key(p.site.offer));
        let holder = key_at(&slot, 48);
        let record = key_at(&slot, 80);
        let input = serde_json::json!({
            "platform": { "curve": text(curve_program()), "register": text(register()), "quoteMint": text(quote()), "tokenProgram": text(TOKEN) },
            "verifier": text(verifier()), "mint": text(p.site.mint), "terms": p.site.terms.named(), "payer": text(wallet("stranger").pubkey()),
            "rentBase": rent_base.to_string(), "rentPerByte": rent_per_byte.to_string(), "slotFund": self.rent(160).to_string(),
            "config": hex(&self.data(config_key())), "slot": hex(&slot), "record": hex(&self.data(record)),
            "holder": if holder == ZERO { None } else { Some(hex(&self.data(holder))) },
            "pool": hex(&self.data(p.key)), "shareMint": hex(&self.data(self.share_mint(p))), "terminal": self.status(p) == 2,
        });
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/reopen-vectors.mjs");
        let out = std::process::Command::new("node").arg(script).arg(input.to_string()).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice(&out.stdout).unwrap()
    }
    #[track_caller]
    fn client_says(&self, p: &Pool, next: Option<&str>, reason: Option<&str>) -> serde_json::Value {
        let answer = self.client_on(p);
        assert_eq!((answer["next"].as_str(), answer["reason"].as_str()), (next, reason), "{answer}");
        answer
    }
}

#[test]
fn an_emptied_market_gives_its_coin_a_new_curve_while_its_traders_still_close() {
    let (mut world, p) = World::graduated();
    for user in ["tom", "dana"] { world.trader(user, 200 * USDC); }
    let quantity = world.capacity(&p) / 8;
    // A position against the pool, opened and closed, and one between two traders that stays open.
    world.trade(&p, "tom", true, false, quantity);
    world.trade(&p, "tom", false, true, quantity);
    world.bilateral(&p, "tom", "dana", false, quantity);
    world.client_says(&p, None, Some("shares"));
    let next = next_site();
    let stranger = wallet("stranger");
    let open = world.ix_open_by(&next, &stranger);
    world.refused("a market with shares holds the coin", open.clone(), &[&stranger], "Register", 1218);
    world.everyone_leaves(&p);
    world.client_says(&p, Some("markEmptied"), None);
    world.refused("an emptied pool alone opens nothing", open.clone(), &[&stranger], "Register", 1218);

    let mark = world.ix_mark_emptied(&p);
    let answer = world.client_on(&p);
    assert_eq!(built(&answer["markEmptied"]), mark);
    assert_eq!(built(&answer["open"]), open);
    let out = send_by(&mut world.clone(), &stranger, &[], &[compute_limit(1_400_000), open.clone(), mark.clone()]);
    assert!(out.matches(&Expect::Code("Register", 1218)), "the mark has to come first: {} {}", out.program, out.error);

    let untouched = [p.market, p.portfolio, p.matcher, p.key, p.adapter];
    let before: Vec<Vec<u8>> = untouched.iter().map(|k| world.data(*k)).collect();
    let mut expected = world.data(p.site.record().0);
    expected[rec::EMPTIED] = 1;
    // A stranger sends both in one transaction and signs nothing but their own opening.
    let out = send_by(&mut world, &stranger, &[], &[compute_limit(1_400_000), mark, open]);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    println!("[measure] MarkEmptied and Open in one transaction: {} CU, {} bytes, depth {}", out.cu, out.bytes, out.max_invoke_depth);
    assert_eq!(world.data(p.site.record().0), expected, "one byte of the record changes");
    assert_eq!(untouched.map(|k| world.data(k)).to_vec(), before, "the old market is not written");
    world.client_says(&p, None, Some("curveOpen"));

    let second = world.fills_and_graduates(next, 0);
    assert!(world.total(&second) > 0 && second.key != p.key && second.market != p.market);
    assert_eq!(untouched.map(|k| world.data(k)).to_vec(), before);
    world.trader("erin", 200 * USDC);
    let quantity_new = world.capacity(&second) / 8;
    world.trade(&second, "erin", true, false, quantity_new);
    assert!(world.position(&second, portfolio_of("erin")).is_some());

    // The traders of the old market close and take their money.
    world.priced_round(&p);
    world.bilateral(&p, "dana", "tom", true, quantity);
    for user in ["tom", "dana"] {
        assert!(world.withdraws(user) > 199 * USDC, "{user}");
    }
}

#[test]
fn locked_shares_hold_the_coin_until_the_cohort_is_settled() {
    let (mut world, p) = World::graduated();
    world.trader("tom", 200 * USDC);
    let quantity = world.capacity(&p) / 4;
    world.trade(&p, "tom", true, false, quantity);
    for user in HOLDERS { world.leaves(&p, user, 0, true); }
    let locked = world.u(p.key, pol::LOCKED);
    assert_eq!((world.pool_supply(&p), locked > 0), (0, true));
    let mark = world.ix_mark_emptied(&p);
    world.refused("locked shares are shares", mark.clone(), &[], "Verifier", 1532);
    world.client_says(&p, None, Some("shares"));
    world.trade(&p, "tom", false, true, quantity);
    let epoch = world.u(p.key, pol::EPOCH);
    let settle = world.ix_settle_locked(&p);
    world.ok("SettleLocked", settle, &[&opener()]);
    assert_eq!(world.total(&p), 0);
    world.ok("MarkEmptied", mark, &[]);
    let next = next_site();
    let open = world.ix_open_by(&next, &wallet("stranger"));
    world.ok("Open", open, &[&wallet("stranger")]);
    // The settled payments are collected afterwards.
    for user in HOLDERS {
        let before = world.tokens(quote_of(user));
        let ix = world.ix_collect_locked(&p, user, epoch, 7);
        world.ok("CollectLocked", ix, &[&wallet(user)]);
        assert!(world.tokens(quote_of(user)) > before, "{user}");
    }
    assert_eq!(world.pool_supply(&p), 0);
}

#[test]
fn every_condition_of_the_mark_holds_by_one_atom() {
    let (mut world, p) = World::graduated();
    world.leaves(&p, "bob", 0, false);
    world.leaves(&p, "carol", 0, false);
    world.leaves(&p, "alice", 1, false);
    assert_eq!(world.total(&p), 1);
    let mark = world.ix_mark_emptied(&p);
    world.refused("one share in circulation", mark.clone(), &[], "Verifier", 1531);
    world.client_says(&p, None, Some("shares"));
    let open = world.ix_open_by(&next_site(), &wallet("stranger"));
    world.refused("one share holds the coin", open, &[&wallet("stranger")], "Register", 1218);
    world.leaves(&p, "alice", 0, false);

    let shares = world.share_mint(&p);
    let atom = |change: &dyn Fn(&mut World), code: u32, label: &str| {
        let mut off = world.clone();
        change(&mut off);
        off.refused(label, mark.clone(), &[], "Verifier", code);
    };
    atom(&|w| w.patch(shares, |a| a.owner = SYSTEM), 1530, "a mint of another owner");
    atom(&|w| w.patch(shares, |a| a.data.push(0)), 1530, "another size");
    atom(&|w| w.patch(shares, |a| a.data[45] = 0), 1530, "not initialized");
    atom(&|w| { let d = w.with_supply(shares, 1); w.patch(shares, |a| a.data = d) }, 1531, "supply");
    atom(&|w| w.patch_u64(p.key, pol::LOCKED, 1), 1532, "locked");
    atom(&|w| w.patch_u64(p.key, pol::PENDING_REDEEM, 1), 1533, "pending redemption");
    atom(&|w| w.patch_u64(p.key, pol::OWED_SHARES, 1), 1534, "owed");

    // Another coin's market, a second release and copies of the right accounts.
    world.bound(&site_b());
    world.complete(&site_b());
    let reserve = world.ix_reserve(&site_b(), 0);
    world.must(&[reserve], &[]);
    world.pass(1);
    let g = world.graduation_of(site_b(), 0);
    world.must(&g.ixs(), &[]);
    let other = g.pool;
    let first = world.head();
    let later = world.release(wrapper());
    let copy = world.copy_of(p.key);
    for (at, key, code, label) in [
        (0, slot_key(site_b().offer), 1260, "another coin's slot"),
        (1, other.site.record().0, 1260, "another coin's market record"),
        (2, named("another verifier"), 1247, "another Verifier"),
        (3, later, 1247, "another release"),
        (4, other.market, 1272, "another market"),
        (5, other.key, 1272, "another pool"),
        (5, copy, 1272, "a copy of the pool"),
        (6, world.share_mint(&other), 1272, "another share mint"),
    ] {
        let mut ix = mark.clone();
        ix.accounts[at].pubkey = key;
        world.refused(label, ix, &[], "Register", code);
    }
    // The Verifier alone, with the same wrong accounts.
    let asks = |world: &World, at: usize, key: Address, code: u32| {
        let mut accounts = [first, p.market, p.key, shares].map(r).to_vec();
        accounts[at].pubkey = key;
        world.refused("AssertEmptiedV1", Instruction { program_id: verifier(), accounts, data: vec![4] }, &[], "Verifier", code);
    };
    asks(&world, 1, other.market, 1503);
    asks(&world, 2, copy, 1348);
    asks(&world, 3, world.share_mint(&other), 1502);
    asks(&world, 0, later, 1513);

    // A later release has superseded the market; the mark is still set, once.
    world.ok("MarkEmptied", mark.clone(), &[]);
    world.refused("a second time", mark, &[], "Register", 1278);
    assert_eq!(world.mark_of(&other), 0);
}

/// The released line kept a key in these bytes of the slot. Here they are zero from the first opening on.
#[test]
fn the_reserved_bytes_of_the_slot_stay_zero_and_a_mark_leaves_the_slot_alone() {
    let (mut world, p) = World::graduated();
    let slot = |world: &World| {
        let data = world.data(slot_key(p.site.offer));
        assert_eq!((data.len(), &data[RESERVED]), (160, &[0u8; 32][..]));
        data
    };
    let before = slot(&world);
    let mut ended = world.clone();
    let release = ended.head();
    ended.wind_down(&p);
    ended.resolve(&p, &[]);
    ended.ok("MarkResolved", ix_mark_resolved(&p.site, release, p.market, p.key), &[]);
    assert_eq!(slot(&ended), before);

    world.everyone_leaves(&p);
    let mark = world.ix_mark_emptied(&p);
    world.ok("MarkEmptied", mark, &[]);
    assert_eq!(slot(&world), before);
    let next = next_site();
    let open = world.ix_open_by(&next, &wallet("stranger"));
    world.ok("Open", open, &[&wallet("stranger")]);
    slot(&world);
    let second = world.fills_and_graduates(next, 0);
    slot(&world);
    assert_eq!((world.mark_of(&p), world.mark_of(&second)), (1, 0));
}

/// Opcodes 11 and 12 of the Register and 2 of the Verifier belonged to the released line.
#[test]
fn the_retired_instructions_are_refused_like_unknown_ones() {
    let (world, p) = World::graduated();
    let asked = [r(p.market), r(p.portfolio), r(p.matcher), r(p.adapter), r(p.price()), r(p.reference()), r(p.key)];
    let head = [rs(operator().pubkey()), r(config_key()), w(slot_key(p.site.offer))];
    let release = r(world.head());
    let recommend = [&head[..], &[r(p.site.record().0), r(verifier()), release.clone()], &asked].concat();
    for (program, name, op, accounts) in [(register(), "Register", 11, recommend), (register(), "Register", 12, head.to_vec()),
        (verifier(), "Verifier", 2, [&[release][..], &asked].concat())] {
        let ix = Instruction { program_id: program, accounts, data: vec![op] };
        let signer = operator();
        let signers = if name == "Register" { vec![&signer] } else { vec![] };
        let out = send(&mut world.clone(), &signers, &[ix]);
        assert!(out.matches(&Expect::Runtime(name, "InvalidInstructionData")), "{name} {op}: {} from {}", out.error, out.program);
        assert!(out.changed.is_empty(), "a refusal changes nothing");
    }
}

#[test]
fn what_waits_in_the_old_pool_is_returned_after_the_new_curve_opened() {
    let (mut world, p) = World::graduated();
    // Carol's quote account is frozen when her redemption is paid: the payment stays owed.
    world.leaves(&p, "bob", 0, false);
    let join = world.requests_deposit(&p, &deposit("bob", USDC));
    let shares = world.held(&p, "carol");
    let q = Redemption { nonce: 9, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("carol", shares) };
    let leave = world.requests_redemption(&p, &q);
    world.patch(quote_of("carol"), |a| a.data[108] = 2);
    world.priced_round(&p);
    // The waiting deposit stays where it is until the end.
    world.executes(&p, leave);
    world.leaves(&p, "alice", 0, false);
    let owed = world.u(p.key, pol::OWED_QUOTE);
    assert!(owed > 0 && world.u(p.key, pol::PENDING_DEPOSIT) == USDC);
    assert_eq!(world.total(&p), 0);

    let mark = world.ix_mark_emptied(&p);
    let stranger = wallet("stranger");
    let open = world.ix_open_by(&next_site(), &stranger);
    let out = send_by(&mut world, &stranger, &[], &[compute_limit(1_400_000), mark, open]);
    assert!(out.accepted, "a waiting deposit and owed quote do not block: {} from {}", out.error, out.program);
    world.patch(quote_of("carol"), |a| a.data[108] = 1);
    let second = world.fills_and_graduates(next_site(), 0);

    // The waiting deposit mints nothing and comes back; anyone sends its execution.
    let before = world.tokens(quote_of("bob"));
    world.priced_round(&p);
    world.executes(&p, join);
    assert_eq!((world.tokens(quote_of("bob")) - before, world.pool_supply(&p)), (USDC, 0));
    // So does one asked for after the mark.
    let late = world.requests_deposit(&p, &Deposit { nonce: 102, ..deposit("bob", USDC) });
    world.priced_round(&p);
    world.executes(&p, late);
    assert_eq!((world.tokens(quote_of("bob")) - before, world.pool_supply(&p)), (USDC, 0));
    // Nobody can ask to redeem what does not exist.
    let ix = world.ix_request_redeem(&p, &Redemption { nonce: 11, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("bob", 1) });
    let out = send(&mut world.clone(), &[&wallet("bob")], &[compute_limit(1_400_000), ix]);
    assert_eq!((out.accepted, out.program.as_str()), (false, "Token"), "{}", out.error);
    let before = world.tokens(quote_of("carol"));
    let ix = world.ix_collect_request(&p, "carol", leave);
    world.ok("CollectRequest", ix, &[&wallet("carol")]);
    assert_eq!(world.tokens(quote_of("carol")) - before, owed);
    assert_eq!((world.pool_supply(&p), world.total(&second) > 0), (0, true));
}

#[test]
fn a_third_curve_follows_one_that_a_later_release_overtook() {
    let (mut world, p) = World::graduated();
    world.everyone_leaves(&p);
    let mark = world.ix_mark_emptied(&p);
    world.ok("MarkEmptied", mark, &[]);
    let second = next_site();
    let stranger = wallet("stranger");
    let open = world.ix_open_by(&second, &stranger);
    world.ok("Open", open, &[&stranger]);
    world.run(|w| step_buy(w, &second, "alice", 10_000_000));
    world.client_says(&p, None, Some("curveOpen"));
    world.release(wrapper());

    let third = Site::new("mint A", 2);
    let answer = world.client_says(&p, Some("open"), None);
    assert_eq!(answer["epoch"].as_u64(), Some(2));
    let open = built(&answer["open"]);
    assert_eq!(open, world.ix_open_by(&third, &stranger));
    assert_eq!(open.accounts[12], w(second.key), "the curve that holds the slot");
    let mut without = open.clone();
    without.accounts[12] = r(p.site.record().0);
    world.refused("the last market in the holder's place", without, &[&stranger], "Register", 1217);
    world.ok("Open", open, &[&stranger]);
    assert_eq!(key_at(&world.data(slot_key(p.site.offer)), 48), third.key);
    world.client_says(&p, None, Some("curveOpen"));
}

#[test]
fn a_share_given_to_the_escrow_keeps_the_pool_until_a_later_release() {
    let (mut world, p) = World::graduated();
    let give = Instruction { program_id: TOKEN, data: [&[3][..], &1u64.to_le_bytes()].concat(),
        accounts: vec![w(world.shares(&p, "alice")), w(p.share_escrow), rs(at("alice"))] };
    world.ok("a share sent to the escrow", give, &[&wallet("alice")]);
    for user in HOLDERS { world.leaves(&p, user, 0, false); }
    assert_eq!((world.total(&p), world.pool_supply(&p), world.tokens(p.share_escrow)), (1, 1, 1));

    let mark = world.ix_mark_emptied(&p);
    world.refused("a gift is a share", mark, &[], "Verifier", 1531);
    world.client_says(&p, None, Some("shares"));
    let stranger = wallet("stranger");
    let open = world.ix_open_by(&next_site(), &stranger);
    world.refused("the gift holds the coin", open, &[&stranger], "Register", 1218);
    world.release(wrapper());
    world.client_says(&p, Some("open"), None);
    let open = world.ix_open_by(&next_site(), &stranger);
    world.ok("Open", open, &[&stranger]);
}
