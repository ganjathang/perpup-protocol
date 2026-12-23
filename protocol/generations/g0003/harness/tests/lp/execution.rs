// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// ExecuteLpRequest: outcomes against the reference arithmetic, deliveries and receipts, what a state
// needs before it may be priced, and markets that are no longer Active.

/// The price a graduated pool starts with, in its unit.
const START: u64 = 50_000_000;

fn pool_a() -> Pool { Pool::new(site_a(), 1) }

impl World {
    /// A graduated pool against which `tess` holds a long position of `quantity`, everything settled.
    fn with_long(quantity: u64) -> Self {
        let (mut world, p) = (Self::graduated(), pool_a());
        world.trader("tess", 1_000 * USDC);
        world.next_round(&p, START);
        world.trade(&p, "tess", true, quantity);
        world
    }
    /// The largest long the matcher sells: a fifteenth of the pool's capital.
    fn with_largest_long() -> Self { Self::with_long(600_000) }
    /// As `with_long`; the price then fell, so the pool has a profit that `tess` has not paid yet.
    fn with_pending_profit() -> Self {
        let (mut world, p) = (Self::with_largest_long(), pool_a());
        world.market_at(&p, START * 9 / 10);
        world
    }
    /// Closes an execution's distance: a round newer than every request, the market at its price.
    fn executable(mut self, p: &Pool) -> Self {
        let price = self.shown(p);
        self.market_at(p, price);
        self
    }
    fn balance_of(&self, p: &Pool, user: &str) -> u64 { self.tokens(self.shares(p, user)) }
    fn reference(&self, p: &Pool) -> PoolValues {
        let mut after = After::new(self, p);
        after.fees();
        after.values()
    }
}
fn is_deposited(o: LpOutcome) -> bool { matches!(o, LpOutcome::Deposited { .. }) }
fn is_locked(o: LpOutcome) -> bool { matches!(o, LpOutcome::Redeemed { lock, .. } if lock > 0) }
fn is_paid(o: LpOutcome) -> bool { matches!(o, LpOutcome::Redeemed { lock: 0, .. }) }

impl Suite {
    /// Requests in `world`, a new round, execution; `shows` judges the outcome of the reference.
    fn deposit_ends(&mut self, world: &World, name: &str, proves: &str, q: Deposit, shows: fn(LpOutcome) -> bool) -> World {
        let (mut world, p) = (world.clone(), pool_a());
        let request = world.deposits(&p, &q);
        let mut world = world.executable(&p);
        let outcome = self.execution(&mut world, &p, request, name, proves);
        self.shows(outcome, shows);
        world
    }
    fn redemption_ends(&mut self, world: &World, name: &str, proves: &str, q: Redemption, shows: fn(LpOutcome) -> bool) -> World {
        let (mut world, p) = (world.clone(), pool_a());
        let request = world.redeems(&p, &q);
        let mut world = world.executable(&p);
        let outcome = self.execution(&mut world, &p, request, name, proves);
        self.shows(outcome, shows);
        world
    }
    fn shows(&mut self, outcome: LpOutcome, shows: fn(LpOutcome) -> bool) {
        self.rows.last_mut().unwrap().check(shows(outcome), &format!("the reference gives {outcome:?}"));
    }
}

fn execution_cases(s: &mut Suite) {
    deposit_math(s);
    redemption_math(s);
    delivery_cases(s);
    valuation_cases(s);
    inactive_cases(s);
    execution_order(s);
}

fn deposit_math(s: &mut Suite) {
    s.group = "LP-DEPOSIT-MATH";
    let p = pool_a();
    let flat = World::graduated();
    let amount = 123_456_789;
    s.deposit_ends(&flat, "a deposit into a flat pool", "Shares and cost are those of 11.2 and the remainder goes back", deposit("alice", amount), is_deposited);
    let LpOutcome::Deposited { minted, .. } = flat.reference(&p).deposit(amount, 0) else { panic!("the pool takes the deposit") };
    s.deposit_ends(&flat, "minOut of a deposit met exactly", "The minimum is a floor", Deposit { min_out: minted, ..deposit("alice", amount) }, is_deposited);
    s.deposit_ends(&flat, "minOut of a deposit missed by one share", "Below the minimum the whole deposit goes back", Deposit { min_out: minted + 1, ..deposit("alice", amount) }, |o| o == LpOutcome::Returned);

    let traded = World::with_largest_long();
    s.deposit_ends(&traded, "a deposit into a pool with a position", "The equity includes the locked margin; the reward of the trades is settled first", deposit("bob", 77_777_777), is_deposited);
    let profit = World::with_pending_profit();
    s.deposit_ends(&profit, "a deposit while the pool waits for a profit", "Pending profit below 5 % is part of the price of a share", deposit("bob", 77_777_777), is_deposited);

    // The limit of 5 % at its edge: R = E / 19 is exactly a twentieth of E + R.
    s.group = "LP-DEPOSIT-MATH (constructed)";
    let at = profit.position(&p, p.portfolio).unwrap().offset + 64;
    for (name, over, shows) in [("pending profit of exactly 5 %", 0, is_deposited as fn(LpOutcome) -> bool), ("pending profit one atom above 5 %", 1, |o| o == LpOutcome::Returned)] {
        let mut world = profit.clone();
        let request = world.deposits(&p, &deposit("bob", 50 * USDC));
        let mut world = world.executable(&p);
        world.must(&[world.ix_settle_fees(&p)], &[]);
        let e = world.reference(&p).e;
        // Capital is topped up to a multiple of 19 so that the edge is a whole number.
        world.patch_u64(p.portfolio, pfl::CAPITAL, world.u(p.portfolio, pfl::CAPITAL) + (19 - e % 19) % 19);
        world.patch_u64(p.portfolio, at, world.reference(&p).e / 19 + over);
        let outcome = s.execution(&mut world, &p, request, name, "A deposit is returned when the pending profit is above 5 % of the pool");
        s.shows(outcome, shows);
    }
    wide_deposits(s, &flat);
}

/// LP-DEPOSIT-WIDE: sizes that 64 bits do not hold send the deposit back.
fn wide_deposits(s: &mut Suite, flat: &World) {
    s.group = "LP-DEPOSIT-WIDE";
    let p = pool_a();
    let proves = "No size of a pool value fails an execution";
    let mut ready = flat.clone();
    let request = ready.deposits(&p, &deposit("alice", 100 * USDC));
    let ready = ready.executable(&p);
    let mint = ready.share_mint(&p);
    let returned = |o: LpOutcome| o == LpOutcome::Returned;
    for (name, supply, capital, shows) in [
        ("shares that do not fit 64 bits", MAX / 10, 1, returned as fn(LpOutcome) -> bool),
        ("shares that do not fit beside the others", MAX - 5, 500 * USDC, returned),
        ("equity at the end of 64 bits", 1_000_000, MAX - 100 * USDC, returned),
    ] {
        let mut world = ready.clone();
        world.patch_u64(mint, 36, supply);
        world.patch_u64(p.portfolio, pfl::CAPITAL, capital);
        let outcome = s.execution(&mut world, &p, request, name, proves);
        s.shows(outcome, shows);
    }
    // E + R beyond 64 bits: a leg without quantity carries the profit.
    let mut world = ready.clone();
    let mut leg = vec![0; 104];
    leg[0] = 1;
    put(&mut leg, 16, p.market.as_ref());
    put(&mut leg, 64, &(MAX - 10).to_le_bytes());
    world.patch(p.portfolio, |a| put(&mut a.data, pfl::LEGS, &leg));
    let outcome = s.execution(&mut world, &p, request, "equity and pending profit above 64 bits", proves);
    s.shows(outcome, returned);

    // The fees of a trade wait in the market and the pool has one atom: the shares fit once the fees are in.
    s.group = "LP-DEPOSIT-WIDE-FEE";
    let mut world = World::with_largest_long();
    let quantity = world.open_position(&p, portfolio_of("tess")).unwrap().raw;
    world.trade(&p, "tess", false, quantity);
    let request = world.deposits(&p, &deposit("alice", 100 * USDC));
    let mut world = world.executable(&p);
    world.patch_u64(mint, 36, MAX / 10_000_000);
    world.patch_u64(p.portfolio, pfl::CAPITAL, 1);
    let unsettled = After::new(&world, &p).values().deposit(100 * USDC, 0);
    let outcome = s.execution(&mut world, &p, request, "fees that make the shares fit", "The fees are settled before the deposit is priced");
    s.shows(outcome, is_deposited);
    s.rows.last_mut().unwrap().check(unsettled == LpOutcome::Returned, "without the fees the shares do not fit 64 bits");
}

fn redemption_math(s: &mut Suite) {
    s.group = "LP-REDEEM-MATH";
    let p = pool_a();
    let flat = World::graduated();
    let carol = flat.balance_of(&p, "carol");
    s.redemption_ends(&flat, "a redemption from a flat pool", "Everything is paid, nothing locked; the reserved lot closes to its owner", redemption("carol", carol / 3), is_paid);
    s.redemption_ends(&flat, "a redemption without a reserved lot", "Flag bit 2 needs no lot", Redemption { flags: NO_LOCK, ..redemption("carol", carol) }, is_paid);
    let LpOutcome::Redeemed { pay, .. } = flat.reference(&p).redeem(carol, 0, 0, 0) else { panic!("the pool pays") };
    s.redemption_ends(&flat, "minOut of a redemption met exactly", "The minimum is a floor", Redemption { min_out: pay, ..redemption("carol", carol) }, is_paid);
    s.redemption_ends(&flat, "minOut of a redemption missed by one atom", "Below the minimum all shares go back", Redemption { min_out: pay + 1, ..redemption("carol", carol) }, |o| o == LpOutcome::Returned);
    s.redemption_ends(&flat, "a payment of zero, accepted", "With flag bit 0 the shares burn for nothing", Redemption { flags: ACCEPT_ZERO, ..redemption("carol", 1) }, |o| matches!(o, LpOutcome::Redeemed { pay: 0, .. }));
    s.redemption_ends(&flat, "a payment of zero, not accepted", "Without flag bit 0 the shares go back", Redemption { flags: 0, ..redemption("carol", 1) }, |o| o == LpOutcome::Returned);

    let traded = World::with_largest_long();
    let all = traded.balance_of(&p, "carol");
    s.redemption_ends(&traded, "a redemption that is paid in part", "The rest is recorded in the reserved lot", redemption("carol", all), is_locked);
    s.redemption_ends(&traded, "a part would be locked and the owner refused that", "All shares go back", Redemption { flags: ACCEPT_ZERO | NO_LOCK, ..redemption("carol", all) }, |o| o == LpOutcome::Returned);

    s.group = "LP-FORFEIT";
    let profit = World::with_pending_profit();
    let q = redemption("carol", all / 2);
    let LpOutcome::Redeemed { forfeit, .. } = profit.reference(&p).redeem(q.shares, 0, MAX, ACCEPT_ZERO) else { panic!("the pool pays") };
    assert!(forfeit > 0);
    s.redemption_ends(&profit, "forfeited profit equal to maxForfeit", "The limit is inclusive", Redemption { max_forfeit: forfeit, ..q }, |o| matches!(o, LpOutcome::Redeemed { .. }));
    for (name, limit) in [("forfeited profit one atom above maxForfeit", forfeit - 1), ("maxForfeit zero", 0)] {
        s.redemption_ends(&profit, name, "The shares go back when more would be given up", Redemption { max_forfeit: limit, ..q }, |o| o == LpOutcome::Returned);
    }

    // A pool that lost everything pays zero for every share.
    s.group = "LP-REDEEM-MATH (constructed)";
    let mut world = flat.clone();
    let request = world.redeems(&p, &redemption("carol", carol));
    let mut world = world.executable(&p);
    world.patch_u64(p.portfolio, pfl::CAPITAL, 0);
    let outcome = s.execution(&mut world, &p, request, "a pool without equity", "All shares count as paid, with nothing");
    s.shows(outcome, |o| o == LpOutcome::Redeemed { pay: 0, lock: 0, forfeit: 0 });
}

/// LP-RECEIPT and LP-COLLECT: a destination that cannot take its part leaves a receipt.
fn delivery_cases(s: &mut Suite) {
    let p = pool_a();
    let ready = World::graduated();
    let shares = ready.shares(&p, "bob");
    let spare = named("another quote account of bob");
    let spare_shares = named("another share account of bob");
    type Spoil = fn(&mut World, Address, Address);
    let missing: Spoil = |world, k, to| world.close_tokens("bob", k, to);
    let frozen: Spoil = |world, k, _| world.freeze(k);
    let given: Spoil = |world, k, _| world.must(&[ix_give_away("bob", k)], &[&wallet("bob")]);
    let mut receipts = vec![];
    for (name, is_deposit, quote_spoiled, shares_spoiled, spoil) in [
        ("a deposit, the share account closed", true, false, true, missing), ("a deposit, the quote account closed", true, true, false, missing),
        ("a deposit, both accounts closed", true, true, true, missing), ("a deposit, the quote account frozen", true, true, false, frozen),
        ("a redemption, the quote account closed", false, true, false, missing), ("a redemption, the quote account frozen", false, true, false, frozen),
        ("a redemption, the quote account given away", false, true, false, given), ("a redemption, the share account closed", false, false, true, missing),
    ] {
        s.group = "LP-RECEIPT";
        let mut world = ready.clone();
        world.seed(spare, token_bytes(quote(), at("bob"), 0));
        world.seed(spare_shares, token_bytes(world.share_mint(&p), at("bob"), 0));
        let request = if is_deposit { world.deposits(&p, &deposit("bob", 77_777_777)) } else { world.redeems(&p, &redemption("bob", world.balance_of(&p, "bob") / 2)) };
        let mut world = world.executable(&p);
        if quote_spoiled { spoil(&mut world, quote_of("bob"), spare); }
        if shares_spoiled { spoil(&mut world, shares, spare_shares); }
        s.execution(&mut world, &p, request, name, "Each component is delivered on its own; what cannot be delivered stays in its escrow and is owed");
        receipts.push((name, world.clone(), request));
    }
    let returned = Deposit { min_out: MAX, ..deposit("bob", 9 * USDC) };
    let mut world = ready.clone();
    world.seed(spare, token_bytes(quote(), at("bob"), 0));
    let request = world.deposits(&p, &returned);
    let mut world = world.executable(&p);
    world.close_tokens("bob", quote_of("bob"), spare);
    s.execution(&mut world, &p, request, "a returned deposit, the quote account closed", "A return follows the same rule");
    collection_cases(s, &p, receipts, spare, spare_shares);
}

/// Token SetAuthority: the account goes to somebody else.
fn ix_give_away(user: &str, account: Address) -> Instruction {
    Instruction { program_id: TOKEN, accounts: vec![w(account), rs(at(user))], data: [&[6, 2, 1][..], at("carol").as_ref()].concat() }
}

fn collection_cases(s: &mut Suite, p: &Pool, receipts: Vec<(&str, World, Address)>, spare: Address, spare_shares: Address) {
    s.group = "LP-COLLECT-MINT";
    let bob = wallet("bob");
    for (name, world, request) in &receipts {
        let d = world.data(*request);
        if d.is_empty() { continue; }
        let owed = (u64_at(&d, req::OWED_QUOTE), u64_at(&d, req::OWED_SHARES));
        let mint = world.share_mint(p);
        let place = |owed: u64, account: Address, mint: Address| if owed > 0 { account } else { mint };
        let mut after = After::new(world, p);
        after.collected(*request, spare, spare_shares);
        let ix = world.ix_collect_request(p, at("bob"), *request, place(owed.0, spare, quote()), place(owed.1, spare_shares, mint));
        let mut done = world.clone();
        s.leaves(&mut done, &format!("collected: {name}"), "The owner names the accounts; a component of zero takes the mint in its place", &[ix.clone()], &[&bob], &after);
        s.code(&done, &format!("collected again: {name}"), ix.clone(), &[&bob], 1420, "the request is closed");
        let both = world.ix_collect_request(p, at("bob"), *request, spare, spare_shares);
        s.case(&mut world.clone(), &format!("collected with both accounts: {name}"), "A token account may stand at a component of zero as well", &[both], &[&bob], Expect::Ok, "");
    }
    // A deposit leaves a remainder only while a share is worth more than an atom. Here one is written
    // into the receipt, so that both components are owed at once.
    let (_, world, request) = &receipts[2];
    let mut world = world.clone();
    world.run(|world| step_donation(world, "carol", p.deposit_escrow, 1));
    world.patch_u64(*request, req::OWED_QUOTE, 1);
    world.patch_u64(p.key, pol::OWED_QUOTE, world.u(p.key, pol::OWED_QUOTE) + 1);
    let mint = world.share_mint(p);
    let ix = world.ix_collect_request(p, at("bob"), *request, spare, spare_shares);
    s.group = "LP-RECEIPT (constructed)";
    let owed = (world.u(*request, req::OWED_QUOTE), world.u(*request, req::OWED_SHARES));
    let mut after = After::new(&world, p);
    after.collected(*request, spare, spare_shares);
    let mut done = world.clone();
    let row = s.leaves(&mut done, "a receipt that owes quote and shares is collected", "Both components are paid, both counters fall, and the receipt closes to its owner", &[ix.clone()], &[&bob], &after);
    row.check(owed.0 == 1 && owed.1 > 0, &format!("{} atom of quote and {} shares were owed", owed.0, owed.1));
    let left = (done.u(p.key, pol::OWED_QUOTE), done.u(p.key, pol::OWED_SHARES));
    let before = (world.u(p.key, pol::OWED_QUOTE), world.u(p.key, pol::OWED_SHARES));
    s.rows.last_mut().unwrap().check((before.0 - left.0, before.1 - left.1) == owed, "each counter fell by its component");
    s.code(&done, "a receipt that owes quote and shares is collected again", ix.clone(), &[&bob], 1420, "the request is closed");
    let k = *request;
    let mut faults = prefix(&ix, 1, &[3, 4, 7, 8, 9]);
    // A mint may stand in for a token account only because the same mint has its own position.
    for f in &mut faults {
        match f.name.as_str() {
            "position 5 read-only" | "another account at position 7" => f.field = "quote-mint",
            "position 6 read-only" | "another account at position 8" => f.field = "share-mint",
            _ => {}
        }
    }
    faults.push(wrote(1420, "a request with another magic", k, 0, b"X".to_vec()));
    faults.push(wrote(1420, "a request that stores another pool", k, req::POOL, vec![1, 2]));
    faults.push(wrote(1420, "a stored deposit with a flag", k, req::FLAGS, vec![1]));
    faults.push(wrote(1420, "a stored negative time", k, req::TIME + 7, vec![0x80]));
    faults.push(wrote(1426, "a pending request", k, req::STATE, vec![0]));
    faults.push(fault(1427, "another signer", |_, ix| ix.accounts[0].pubkey = at("carol")));
    faults.push(fault(1459, "the quote mint although quote is owed", |_, ix| ix.accounts[5] = r(quote())).on("5 quote-mint"));
    faults.push(wrote(1428, "a frozen quote account", spare, 108, vec![2]).on("5"));
    faults.push(wrote(1428, "a quote account of somebody else", spare, 32, vec![1, 2]).on("5"));
    faults.push(fault(1459, "the share mint although shares are owed", move |_, ix| ix.accounts[6] = r(mint)).on("6 share-mint"));
    faults.push(wrote(1428, "a frozen share account", spare_shares, 108, vec![2]).on("6"));
    // Another signer signs too, so that only the owner check decides.
    s.order(&world, &ix, &[&bob, &wallet("carol")], faults);
}

/// LP-MATRIX, LP-MARK, LP-FRESH: the preconditions of section 11, and OBS-006.
fn valuation_cases(s: &mut Suite) {
    let p = pool_a();
    s.group = "LP-FRESH";
    let base = World::graduated();
    for (name, make) in [("a deposit", true), ("a redemption", false)] {
        for age in [9_000, 9_001] {
            let mut world = base.clone();
            let request = if make { world.deposits(&p, &deposit("bob", 9 * USDC)) } else { world.redeems(&p, &redemption("bob", 1_000_000)) };
            let last = world.u(p.market, mkt::LAST_ORACLE);
            let now = world.now().1;
            world.clock(last + age, now + 3_600);
            world.accept_round(&p, START);
            world.must(&[ix_publish(p.site.mint, p.unit)], &[]);
            let title = format!("{name} {age} slots after the last update of the market");
            if make && age > 9_000 { s.code(&world, &title, world.ix_execute(&p, keeper().pubkey(), request), &[], 1419, "anyone could start the wind-down now"); } else {
                s.execution(&mut world, &p, request, &title, "Core's own limit decides, for a deposit only");
            }
        }
    }
    s.group = "OBS-006";
    for (name, make) in [("a deposit", true), ("a redemption", false)] {
        let mut world = base.clone();
        let request = if make { world.deposits(&p, &deposit("bob", 9 * USDC)) } else { world.redeems(&p, &redemption("bob", 1_000_000)) };
        world.next_round(&p, START);
        let (slot, now) = world.now();
        world.clock(slot + 8_005, now + 3_202);
        s.code(&world, &format!("{name} 8,005 slots after its round"), world.ix_execute(&p, keeper().pubkey(), request), &[], 1433, "the evidence is older than both limits");
        world.next_round(&p, START);
        s.execution(&mut world, &p, request, &format!("{name} after a new round"), "A new round makes the waiting request executable again");
    }
    s.group = "LP-MARK";
    let mut world = World::with_largest_long();
    let request = world.redeems(&p, &redemption("bob", 1_000_000));
    // The price moves further than one step of the mark.
    world.next_round(&p, START + START / 50);
    world.crank(&p);
    world.refresh(&p, p.portfolio);
    s.code(&world, "the mark has not reached the price", world.ix_execute(&p, keeper().pubkey(), request), &[], 1418, "the pool is not priced off a mark on its way");
    world.market_at(&p, START + START / 50);
    s.execution(&mut world, &p, request, "the mark has reached the price", "Refreshed at the price, the pool is priced");

    // The transaction of section 11: publish, refresh of market and leg, execution.
    let mut world = World::with_largest_long();
    let request = world.redeems(&p, &redemption("bob", 1_000_000));
    world.pass(4);
    world.accept_round(&p, START);
    let ixs = [compute_limit(1_400_000), ix_publish(p.site.mint, p.unit), world.ix_crank(&p), world.ix_refresh(&p, p.portfolio), world.ix_execute(&p, keeper().pubkey(), request)];
    let without = [ixs[0].clone(), ixs[1].clone(), ixs[4].clone()];
    s.case(&mut world.clone(), "publish and execution without the refreshes", "The position is not current", &without, &[], Expect::Code("Wrapper", 1417), "the leg was refreshed in an earlier slot");
    let row = s.case(&mut world, "publish, both refreshes and execution in one transaction", "The final step belongs to the LP transaction", &ixs, &[], Expect::Ok, "");
    let bytes = row.out.bytes as u64;
    row.check(bytes <= 1_232, "at most 1,232 bytes");
}

/// LP-NOT-ACTIVE: in wind-down and after resolution every request gives its asset back.
fn inactive_cases(s: &mut Suite) {
    s.group = "LP-NOT-ACTIVE";
    let p = pool_a();
    let mut world = World::graduated();
    let requests = [("a deposit", world.deposits(&p, &deposit("alice", 9 * USDC))), ("a redemption with a lot", world.redeems(&p, &redemption("bob", 1_000_000))),
                    ("a redemption without a lot", world.redeems(&p, &Redemption { flags: NO_LOCK, nonce: 2, ..redemption("bob", 1_000_000) }))];
    world.wind_down(&p);
    for resolved in [false, true] {
        if resolved { world.resolve(&p, &[]); }
        let state = if resolved { "a resolved market" } else { "wind-down" };
        for (name, request) in requests {
            let mut copy = world.clone();
            s.execution(&mut copy, &p, request, &format!("{name} in {state}"), "Anyone returns the asset, without a price and without a round");
        }
        let mut copy = world.clone();
        copy.freeze(quote_of("alice"));
        s.execution(&mut copy, &p, requests[0].1, &format!("a deposit in {state}, the quote account frozen"), "The return leaves a receipt (OBS-013)");
        let ix = copy.ix_collect_request(&p, at("alice"), requests[0].1, quote_of("alice"), copy.share_mint(&p));
        s.code(&copy, &format!("collection into the frozen account in {state}"), ix.clone(), &[&wallet("alice")], 1428, "the owner names an account that can receive");
        copy.thaw(quote_of("alice"));
        s.case(&mut copy, &format!("collection after the thaw in {state}"), "A receipt is paid in every market state", &[ix], &[&wallet("alice")], Expect::Ok, "");
    }
}

fn execution_order(s: &mut Suite) {
    let p = pool_a();
    let payer = opener();
    let signers: &[&Keypair] = &[&payer];
    let request_faults = |k: Address, d: &[u8]| {
        let request = k;
        let flags = d[req::FLAGS];
        vec![
            fault(1420, "a request of another program", move |world, _| world.patch(request, |a| a.owner = third_party())),
            wrote(1420, "a request with another magic", k, 0, b"X".to_vec()), wrote(1420, "a request that stores another pool", k, req::POOL, vec![1, 2]),
            copied(1420, "a request at another address", 14), wrote(1420, "another nonce than its address has", k, req::NONCE, vec![9]).on("nonce"),
            wrote(1420, "a request of another kind", k, req::KIND, vec![2]), wrote(1420, "a stored negative time", k, req::TIME + 7, vec![0x80]).on("request time"),
            wrote(1425, "a request that is a receipt", k, req::STATE, vec![3]),
            fault(1411, "the wrong count for the request", move |_, ix| if flags & NO_LOCK == 0 && ix.accounts.len() == 21 { ix.accounts.pop(); } else { ix.accounts.push(w(named("a lot nobody asked for"))); }).on("lot removed"),
            copied(1420, "another owner", 15), copied(1420, "another quote account than recorded", 16), copied(1420, "another share account than recorded", 17),
        ]
    };
    let bound = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19];

    // A redemption with a lot, against a pool with a position.
    let mut world = World::with_largest_long();
    let request = world.redeems(&p, &redemption("bob", 1_000_000));
    let lot = world.reserved(&p, request).unwrap();
    let world = requested_long_ago(world.executable(&p), request);
    let ix = world.ix_execute(&p, payer.pubkey(), request);
    // The count is judged in two places; here the faults are those of the first one.
    let mut faults = prefix(&ix, 1, &bound);
    faults[1] = fault(1411, "two accounts more", |_, ix| for i in 0..2 { ix.accounts.push(r(named(&format!("extra account {i}")))); });
    let sorted = |mut list: Vec<Fault>| { list.sort_by_key(|f| match f.expect { Expect::Code(_, 1425) => 1, _ if f.name == "the wrong count for the request" => 2, _ if f.name.starts_with("another ") && f.name != "another nonce than its address has" => 3, _ => 0 }); list };
    // The wrong count takes the last account away.
    for f in &mut faults { if f.name == "position 20 read-only" { f.field = "removed"; } }
    faults.extend(sorted(request_faults(request, &world.data(request))));
    faults.extend(lot_faults(lot, 20).into_iter().map(|f| f.on("lot")));
    faults.push(clock_fault(1470));
    let shown = world.u(p.price(), 125);
    faults.push(wrote(1432, "a request of the slot of the round", request, req::SLOT, shown.to_le_bytes().to_vec()));
    faults.push(wrote(1432, "a request of the second of the round", request, req::TIME, world.u(p.price(), 93).to_le_bytes().to_vec()).on("time"));
    faults.iter_mut().filter(|f| f.name == "a stored negative time").for_each(|f| f.field = "time");
    faults.extend(evidence_faults(&world, &p, 1433));
    faults.extend(position_faults(&world, &p));
    faults.push(mark_fault(&world, &p));
    s.order(&world, &ix, signers, faults);

    // A deposit adds Core's freshness, and the fee accounts and counters of the settlement. It is
    // late enough that a market can be 9,001 slots old.
    let traded = World::with_largest_long();
    let mut world = traded.at_slot(traded.now().0 + 10_000);
    let request = world.deposits(&p, &deposit("bob", 9 * USDC));
    let world = requested_long_ago(world.executable(&p), request);
    let ix = world.ix_execute(&p, payer.pubkey(), request);
    let slot = world.now().0;
    let mut faults = vec![wrote(1420, "a stored deposit with a flag", request, req::FLAGS, vec![1]), wrote(1425, "a request that is a receipt", request, req::STATE, vec![3]), clock_fault(1470)];
    faults.extend(evidence_faults(&world, &p, 1433));
    faults.push(wrote(1419, "a market updated 9,001 slots ago", p.market, mkt::LAST_ORACLE, (slot - 9_001).to_le_bytes().to_vec()));
    faults.extend(fee_faults(&p));
    faults.push(wrote(1448, "a pending counter below the request", p.key, pol::PENDING_DEPOSIT, vec![0; 8]));
    s.order_of("Wrapper.ExecuteLpRequest of a deposit", &world, &ix, signers, faults);
}

/// The request is older than any evidence of the cases, so that old evidence still qualifies.
fn requested_long_ago(mut world: World, request: Address) -> World {
    let now = world.now().1;
    world.patch(request, |a| put(&mut a.data, req::TIME, &(now - 1_000).to_le_bytes()));
    world
}

fn lot_faults(lot: Address, position: usize) -> Vec<Fault> {
    vec![
        fault(1439, "a lot of another program", move |world, _| world.patch(lot, |a| a.owner = third_party())),
        wrote(1439, "a lot with another magic", lot, 0, b"X".to_vec()), wrote(1439, "a lot that records shares", lot, 96, vec![1]), wrote(1439, "a lot of another number", lot, 12, vec![9]),
        wrote(1439, "a lot of another nonce", lot, 88, vec![9]), wrote(1439, "a lot of another pool", lot, 24, vec![1, 2]),
        wrote(1439, "a lot of another holder", lot, 56, vec![1, 2]), copied(1439, "a lot at another address", position),
    ]
}
/// Step F2 and F6.
fn fee_faults(p: &Pool) -> Vec<Fault> {
    let key = p.key;
    vec![
        wrote(1445, "a market that pays its reward elsewhere", p.market, 312, vec![1, 2]),
        wrote(1445, "a fee escrow of another mint", p.fee_escrow, 0, vec![1, 2]), wrote(1445, "a fee escrow under another authority", p.fee_escrow, 32, vec![1, 2]),
        fault(1448, "the treasury's held amount at its end", move |world, _| world.patch_u64(key, pol::HELD, MAX)),
    ]
}
