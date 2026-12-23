// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// RefreshCapacity (section 12.3): a new Matcher context for a pool whose capital has changed.

impl World {
    /// `bob` adds 100 USDC to a flat pool, which moves the risk base by more than a tenth.
    fn with_more_capital(mut self, p: &Pool, nonce: u32) -> Self {
        let request = self.deposits(p, &Deposit { nonce, ..deposit("bob", 100 * USDC) });
        let mut world = self.executable(p);
        world.executes(p, request);
        world.next_round(p, START);
        world
    }
    /// What the capacity follows from now (section 12.2).
    fn terms(&self, p: &Pool) -> Terms {
        Terms { price: self.shown(p), depth: 2 * DEPTH, reserve: self.u(p.portfolio, pfl::CAPITAL), buffer: 0, slot: self.now().0, market_id: self.u(p.key, 464) }
    }
}

impl World {
    /// Verifier AssertOperatingV1 on the pool with a Matcher context (section 9.3).
    fn ix_operating(&self, p: &Pool, context: Address) -> Instruction {
        Instruction { program_id: verifier(), data: vec![2], accounts: [self.head(), p.market, p.portfolio, context, p.adapter, p.price(), p.reference(), p.key].map(r).to_vec() }
    }
    /// Register RecommendPool with the pool's present Matcher context.
    fn ix_recommend(&self, p: &Pool, context: Address) -> Instruction {
        let s = &p.site;
        Instruction { program_id: register(), data: vec![11], accounts: vec![rs(operator().pubkey()), r(config_key()), w(slot_key(s.mint)), r(s.record().0), r(verifier()), r(self.head()),
            r(p.market), r(p.portfolio), r(context), r(p.adapter), r(p.price()), r(p.reference()), r(p.key)] }
    }
}

fn capacity_cases(s: &mut Suite) {
    s.group = "CAP-REFRESH";
    let (p, payer) = (pool_a(), opener());
    let mut world = World::graduated().with_more_capital(&p, 1);
    for version in [1u32, 2] {
        let (t, context) = (world.terms(&p), p.context(version));
        let mut after = After::new(&world, &p);
        after.created(context, "matcher context", p.matcher_bytes(&t), payer.pubkey(), world.rent(1_856));
        put(after.of(p.portfolio, "pool portfolio"), 112, context.as_ref());
        put(after.of(p.key, "pool"), 176, context.as_ref());
        put(after.of(p.key, "pool"), pol::VERSION, &version.to_le_bytes());
        after.set(p.key, "pool", pol::RISK_BASE, t.capacity().risk_base);
        let ix = world.ix_refresh_capacity(&p);
        s.leaves(&mut world, &format!("context {version}"), "The new context holds the capacity of the present capital and is bound in Core", &[ix], &[&payer], &after);
        s.code(&world, &format!("the same capital again after context {version}"), world.ix_refresh_capacity(&p), &[&payer], 1450, "the risk base has not moved by a tenth");
        world = world.with_more_capital(&p, version + 1);
    }
    let named = key_at(&world.data(p.key), 176) == p.context(2) && key_at(&world.data(p.portfolio), 112) == p.context(2);
    let ix = world.ix_operating(&p, p.context(2));
    s.case(&mut world.clone(), "AssertOperatingV1 after a refresh", "Pool, portfolio and Matcher agree about the context", &[ix], &[], Expect::Ok, "").check(named, "the pool and the portfolio name the new context");
    let ix = world.ix_operating(&p, p.context(1));
    s.refused(&world, "AssertOperatingV1 with the context before", ix, &[], Expect::Code("Verifier", 1505), "the context is no longer the pool's");
    let ix = world.ix_recommend(&p, p.context(2));
    s.case(&mut world.clone(), "the Register recommends the market with its new context", "Pool, portfolio and Matcher agree about the context", &[ix], &[&operator()], Expect::Ok, "");
    let mut trading = world.clone();
    trading.trader("tess", 1_000 * USDC);
    trading.next_round(&p, START);
    trading.trade(&p, "tess", true, 1_000);
    s.code(&trading, "the pool holds a position", trading.ix_refresh_capacity(&p), &[&payer], 1452, "a context is replaced while nothing depends on it");
    let filled = trading.open_position(&p, portfolio_of("tess")).is_some_and(|l| l.raw == 1_000);
    s.rows.last_mut().unwrap().check(filled, "the trade before was filled from the new context");

    s.group = "CAP-REFRESH (constructed)";
    let base = world.terms(&p).capacity().risk_base;
    // The largest earlier base from which the present one is a tenth away.
    let far = (1..).map(|d| base - d).find(|last| base - last >= last / 10).unwrap();
    for (name, last, expect) in [("a change of exactly a tenth", far, Expect::Ok), ("a change just below a tenth", far + 1, Expect::Code(PROGRAM, 1450))] {
        let mut world = world.clone();
        world.patch_u64(p.key, pol::RISK_BASE, last);
        let ix = world.ix_refresh_capacity(&p);
        s.case(&mut world, name, "The threshold is inclusive", &[ix], &[&payer], expect, "the risk base moves by a tenth");
    }
    // No adapter of PerpUp has these settings; the Matcher still refuses to take a price from one (upstream #372, #375).
    for (name, offset, value, why) in [("an adapter that averages the price", 288, 2_000u64.to_le_bytes().to_vec(), "the adapter's mark can differ from the published price"),
        ("an adapter with an after-hours price", 7, vec![world.data(p.adapter)[7] | 8], "the adapter may carry a price after the feed has stopped")] {
        let mut world = world.clone();
        world.patch(p.adapter, |a| put(&mut a.data, offset, &value));
        let ix = world.ix_refresh_capacity(&p);
        s.case(&mut world, name, "The Matcher creates no context over such an adapter", &[ix], &[&payer], Expect::Code("Matcher", 302), why);
    }
    let mut last = world.clone();
    last.patch(p.key, |a| put(&mut a.data, pol::VERSION, &(u32::MAX - 1).to_le_bytes()));
    let ix = last.ix_refresh_capacity(&p);
    s.case(&mut last, "the last version", "Version 4,294,967,295 is the last one", &[ix], &[&payer], Expect::Ok, "");
    clamped_inventory(s, &p, &world);
    capacity_order(s, &p, &world);
}

/// The Matcher takes no inventory above 10^13 units (12.2). At one atom per unit the pool's capital gives more.
fn clamped_inventory(s: &mut Suite, p: &Pool, world: &World) {
    const UPSTREAM_MAX: u64 = 10_000_000_000_000;
    let base = world.terms(p).capacity().risk_base / 15 * 1_000_000;
    for (name, price) in [("an inventory below the Matcher's maximum", base / UPSTREAM_MAX + 1), ("an inventory above the Matcher's maximum", base / UPSTREAM_MAX)] {
        let mut world = world.clone();
        world.patch_u64(p.price(), 73, price);
        let (t, version) = (world.terms(p), u32_at(&world.data(p.key), pol::VERSION) + 1);
        let context = p.context(version);
        let calculated = t.capacity().inventory;
        let mut bytes = p.matcher_bytes(&t);
        put(&mut bytes, 392, &calculated.min(UPSTREAM_MAX).to_le_bytes());
        // The Matcher starts from the market's mark, which the evidence of this case does not move.
        put(&mut bytes, 520, &world.mark(p).to_le_bytes());
        let ix = world.ix_refresh_capacity(p);
        let row = s.case(&mut world, name, "The created context holds the calculated inventory, at most the Matcher's maximum", &[ix], &[&opener()], Expect::Ok, "");
        row.check((calculated > UPSTREAM_MAX) == name.contains("above"), &format!("the calculated inventory is {calculated}"));
        let stored = world.data(context);
        let first = stored.iter().zip(&bytes).position(|(a, b)| a != b);
        row.check(stored == bytes, &format!("the context is byte for byte as specified{}", first.map_or(String::new(), |at| format!(" (first difference at byte {at})"))));
    }
}

fn capacity_order(s: &mut Suite, p: &Pool, world: &World) {
    let ix = world.ix_refresh_capacity(p);
    let next = ix.accounts[7].pubkey;
    let (key, portfolio) = (p.key, p.portfolio);
    let mut leg = vec![1u8, 1];
    leg.extend([0; 14]);
    leg.extend(p.market.as_ref());
    leg.extend(5u64.to_le_bytes());
    let mut faults = prefix(&ix, 1, &[2, 3, 4, 5, 6, 8, 9, 10]);
    faults.push(wrote(1406, "a market in wind-down", p.market, mkt::STATUS, vec![1]));
    faults.push(wrote(1452, "a position", portfolio, pfl::LEGS, leg).on("legs"));
    // Core leaves no active leg with a quantity and no side.
    let mut sideless = vec![1u8, 0];
    sideless.extend([0; 46]);
    sideless.extend(5u64.to_le_bytes());
    faults.push(wrote(1452, "an active leg without a side that has a quantity", portfolio, pfl::LEGS + pfl::LEG, sideless).on("legs"));
    faults.push(clock_fault(1470));
    faults.extend(evidence_faults(world, p, 1453));
    faults.push(fault(1457, "no version left", move |world, _| world.patch(key, |a| put(&mut a.data, pol::VERSION, &[255; 4]))));
    faults.push(fault(1448, "equity above 64 bits", move |world, _| { world.patch_u64(portfolio, pfl::CAPITAL, MAX); world.patch_u64(portfolio, pfl::LOCKED, MAX); }).on("capital"));
    faults.push(fault(1458, "a capital that gives no capacity", move |world, _| { world.patch_u64(portfolio, pfl::CAPITAL, 1); world.patch_u64(portfolio, pfl::LOCKED, 0); }).on("capital"));
    let base = world.terms(p).capacity().risk_base;
    faults.push(fault(1450, "no change of the risk base", move |world, _| world.patch_u64(key, pol::RISK_BASE, base)).on("capital"));
    faults.push(copied(1454, "another address for the context", 7).on("context"));
    faults.push(fault(1454, "a context that exists", occupied(next)).on("context"));
    faults.push(fault(1416, "no lamports for the context", |_, ix| put(&mut ix.data, 1, &[0; 8])));
    s.order(world, &ix, &[&opener()], faults);
}
