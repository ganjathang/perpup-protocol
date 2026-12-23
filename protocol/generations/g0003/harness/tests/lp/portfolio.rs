// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// AssertPortfolio (section 11.7), the separation of two pools, and the size of every LP transaction.

#[derive(Clone, Copy)]
struct Claim { mask: u8, market: u64, side: u8, quantity: u64, profit: u64, capital: u64, backing: u64, effective: u64 }
impl Claim {
    fn ix(&self, p: &Pool, portfolio: Address) -> Instruction {
        let mut data = vec![17, self.mask];
        data.extend(self.market.to_le_bytes());
        data.push(self.side);
        for v in [self.quantity, self.profit, self.capital, self.backing, self.effective] { data.extend(v.to_le_bytes()); }
        wrapper_ix(data, vec![r(portfolio), r(p.market)])
    }
}
impl World {
    /// What section 11.7 says about `portfolio` now.
    fn claim_of(&self, p: &Pool, portfolio: Address) -> Claim {
        let (leg, free) = (self.position(p, portfolio), self.u(portfolio, pfl::CAPITAL));
        let side = leg.filter(|l| l.raw > 0).map_or(0, |l| if l.long { 1 } else { 2 });
        let raw = leg.map_or(0, |l| l.raw);
        let (oi, total) = match side { 1 => (self.u(p.market, 208), self.u(p.market, 224)), 2 => (self.u(p.market, 216), self.u(p.market, 232)), _ => (0, 0) };
        Claim { mask: 255, market: self.u(p.market, 8), side, quantity: raw, profit: leg.map_or(0, |l| l.profit), capital: free, backing: free + self.u(portfolio, pfl::LOCKED),
            effective: if total == 0 { 0 } else { floor(&[raw, oi], &[total]).small().unwrap() } }
    }
}

fn portfolio_cases(s: &mut Suite) {
    let p = pool_a();
    let mut world = World::with_pending_profit();
    world.trader("idle", USDC);
    s.group = "LP-PORTFOLIO";
    let tess = portfolio_of("tess");
    for (who, k) in [("the trader", tess), ("the pool", p.portfolio), ("a portfolio without a leg", portfolio_of("idle"))] {
        let c = world.claim_of(&p, k);
        // Bit 1 asks for a closeable quantity of zero, which an open position does not have.
        let holds = Claim { mask: if c.effective == 0 { 255 } else { 253 }, ..c };
        s.case(&mut world.clone(), &format!("{who}: every condition that holds"), "All selected conditions are read from Core's accounts", &[holds.ix(&p, k)], &[], Expect::Ok, "").wrote(&world, &[], &[]);
    }
    let (c, pool) = (world.claim_of(&p, tess), world.claim_of(&p, p.portfolio));
    assert!(pool.profit > 0 && c.effective > 0);
    #[rustfmt::skip]
    let wrong: [(&str, Address, Claim, u8, u32); 10] = [
        ("bit 0, another side", tess, Claim { side: 3 - c.side, ..c }, 0, 1460), ("bit 0, another quantity", tess, Claim { quantity: c.quantity + 1, ..c }, 0, 1460),
        ("bit 1, a quantity that can be closed", tess, c, 1, 1461), ("bit 2, one atom above the limit", p.portfolio, Claim { profit: pool.profit - 1, ..pool }, 2, 1462),
        ("bit 3, one atom below the minimum", tess, Claim { capital: c.capital + 1, ..c }, 3, 1463), ("bit 4, another profit", p.portfolio, Claim { profit: pool.profit + 1, ..pool }, 4, 1466),
        ("bit 5, another capital", tess, Claim { capital: c.capital - 1, ..c }, 5, 1467), ("bit 6, another backing", tess, Claim { backing: c.backing - 1, ..c }, 6, 1468),
        ("bit 7, another closeable quantity", tess, Claim { effective: c.effective - 1, ..c }, 7, 1469), ("bit 7, zero expected", tess, Claim { effective: 0, ..c }, 7, 1469),
    ];
    for (name, k, claim, bit, code) in wrong {
        s.code(&world, name, Claim { mask: 1 << bit, ..claim }.ix(&p, k), &[], code, "the selected condition does not hold");
        // Bits 2 and 4 read the same value, and so do bits 3 and 5.
        let same = match bit { 2 | 4 => 20, 3 | 5 => 40, _ => 1 << bit };
        s.case(&mut world.clone(), &format!("{name}, not selected"), "A condition that is not selected decides nothing", &[Claim { mask: 253 & !same, ..claim }.ix(&p, k)], &[], Expect::Ok, "");
    }
    // Every condition fails at once: the lowest selected bit decides.
    let bad = Claim { mask: 0, market: pool.market, side: 3, quantity: 1, profit: pool.profit - 1, capital: pool.capital + 1, backing: 0, effective: pool.effective + 1 };
    let codes = [1460, 1461, 1462, 1463, 1466, 1467, 1468, 1469];
    s.sequence("the lowest failing bit decides", "The bits are judged in rising order, for every selection", |steps| {
        let wrong: Vec<u8> = (1..=255u8).filter(|mask| {
            let out = send(&mut world.clone(), &[], &[Claim { mask: *mask, ..bad }.ix(&p, p.portfolio)]);
            steps.transactions += 1;
            !out.matches(&Expect::Code("Wrapper", codes[mask.trailing_zeros() as usize]))
        }).collect();
        steps.check(wrong.is_empty(), format!("all 255 selections give the code of their lowest bit {}", wrong.iter().map(u8::to_string).collect::<Vec<_>>().join(" ")).trim_end());
    });
    let ix = Claim { mask: 253, ..c }.ix(&p, tess);
    let market = p.market;
    let faults = vec![
        fault(1403, "one data byte more", |_, ix| ix.data.push(0)), fault(1411, "one account more", |_, ix| ix.accounts.push(r(named("one account more")))),
        fault(1464, "a portfolio of another program", move |world, _| world.patch(tess, |a| a.owner = third_party())).on("portfolio"),
        fault(1464, "no portfolio", |_, ix| ix.accounts[0].pubkey = named("no account")).on("portfolio"),
        fault(1465, "a market of another program", move |world, _| world.patch(market, |a| a.owner = third_party())), fault(1465, "another market id", |_, ix| ix.data[2] ^= 1),
        fault(1460, "another side", |_, ix| ix.data[10] ^= 3),
    ];
    s.order(&world, &ix, &[], faults);
}

/// LP-ISOLATED: what belongs to one pool is refused by the other.
fn isolation_cases(s: &mut Suite) {
    s.group = "LP-ISOLATED";
    let p = pool_a();
    let mut world = World::graduated().full_at(&site_b());
    let g = world.graduation_of(site_b());
    world.must(&g.ixs(), &[]);
    let (q, bob) = (g.pool, wallet("bob"));
    let requests = [("a deposit request", world.deposits(&p, &deposit("bob", 9 * USDC))), ("a redemption request", world.redeems(&p, &redemption("bob", 1_000_000)))];
    let mut world = world.executable(&p);
    let pairs = [(p.key, q.key), (p.market, q.market), (p.portfolio, q.portfolio), (p.price(), q.price()), (p.reward, q.reward), (p.fee_escrow, q.fee_escrow), (p.reference(), q.reference()),
        (p.deposit_escrow, q.deposit_escrow), (p.share_escrow, q.share_escrow), (world.share_mint(&p), world.share_mint(&q))];
    let moved = |mut ix: Instruction| {
        for a in &mut ix.accounts { if let Some((_, k)) = pairs.iter().find(|(k, _)| *k == a.pubkey) { a.pubkey = *k; } }
        ix
    };
    for (name, request) in requests {
        s.code(&world, &format!("{name} executed by the other pool"), moved(world.ix_execute(&p, keeper().pubkey(), request)), &[], 1420, "a request belongs to one pool");
        s.code(&world, &format!("{name} cancelled by the other pool"), moved(world.ix_cancel(&p, at("bob"), request, None)), &[&bob], 1420, "a request belongs to one pool");
        let ix = world.ix_collect_request(&p, at("bob"), request, quote_of("bob"), world.shares(&p, "bob"));
        s.code(&world, &format!("{name} collected from the other pool"), moved(ix), &[&bob], 1420, "the pool is judged before the state of the request");
    }
    let request = requests[0].1;
    for (name, position, k) in [("deposit escrow", 18, q.deposit_escrow), ("share escrow", 19, q.share_escrow), ("market", 3, q.market), ("portfolio", 4, q.portfolio), ("fee escrow", 7, q.fee_escrow)] {
        let ix = edited(&world.ix_execute(&p, keeper().pubkey(), request), |_, a| a[position].pubkey = k);
        s.code(&world, &format!("the {name} of the other pool"), ix, &[], 1405, "the pool binds its accounts");
    }
    let other = world.data(q.key);
    s.execution(&mut world, &p, request, "the request executes in its own pool", "Two pools of one DEX do not touch each other");
    let same = world.data(q.key) == other;
    s.rows.last_mut().unwrap().check(same, "the other pool is unchanged");
}

/// LP-PACKETS: every LP transaction with payer and signer distinct, with the lookup table of 10.3.
fn packet_cases(s: &mut Suite) {
    s.group = "LP-PACKETS";
    let p = pool_a();
    let mut world = World::with_free_cohort();
    let request = world.redeems(&p, &redemption("bob", 1_000));
    let world = world.executable(&p);
    let mut settled = world.clone();
    settled.settles(&p);
    let mut ended = World::graduated();
    ended.end_market(&p);
    let ownerless = World::graduated().executable(&p).ownerless(&p);
    let mut asked = World::graduated();
    let paid = asked.deposits(&p, &deposit("bob", USDC));
    let old = asked.aged(paid, RETURN_AFTER_SLOTS);
    let asked = asked.executable(&p);
    let without = |mut world: World, k: Address| { world.sim.set_constructed(k, Account::default()); world };
    // The minted shares cannot be delivered, and after the expiry the quote cannot.
    let missing = without(asked.clone(), asked.shares(&p, "bob"));
    let mut owed = without(asked.aged(paid, EXPIRY), quote_of("bob"));
    owed.executes(&p, paid);
    owed.seed(quote_of("bob"), token_bytes(quote(), at("bob"), 0));
    let mut earned = World::with_largest_long();
    earned.must(&[earned.ix_settle_fees(&p)], &[]);
    let more = World::graduated().with_more_capital(&p, 1);
    let publish = || vec![compute_limit(1_400_000), ix_publish(p.site.mint, p.unit)];
    let rows = [
        ("RequestDeposit", &world, vec![world.ix_request_deposit(&p, &deposit("bob", USDC))], wallet("bob")),
        ("RequestRedeem", &world, vec![world.ix_request_redeem(&p, &Redemption { nonce: 5, lot: 5, ..redemption("bob", 1_000) })], wallet("bob")),
        ("ExecuteLpRequest after Publish", &world, [publish(), vec![world.ix_execute(&p, opener().pubkey(), request)]].concat(), opener()),
        ("SettleLocked after Publish", &world, [publish(), vec![world.ix_settle_locked(&p)]].concat(), opener()),
        ("RecoverOrphan after Publish", &ownerless, [publish(), vec![ownerless.ix_recover_orphan(&p)]].concat(), opener()),
        ("ExecuteLpRequest after Publish, the destination missing", &missing, [publish(), vec![missing.ix_execute(&p, opener().pubkey(), paid)]].concat(), opener()),
        ("CancelLpRequest", &old, vec![old.ix_cancel(&p, at("bob"), paid, None)], wallet("bob")),
        ("CollectRequest", &owed, vec![owed.ix_collect_request(&p, at("bob"), paid, quote_of("bob"), owed.share_mint(&p))], wallet("bob")),
        ("SettleFees", &earned, vec![earned.ix_settle_fees(&p)], opener()),
        ("ClaimFees", &earned, vec![earned.ix_claim_fees(&p)], opener()),
        ("CollectLocked", &settled, vec![settled.ix_collect_locked(&p, "carol", 0, 7)], wallet("carol")),
        ("RedeemResolved", &ended, vec![ended.ix_redeem_resolved(&p, "bob", 1_000_000, 0, 1)], wallet("bob")),
        ("RefreshCapacity after Publish", &more, [publish(), vec![more.ix_refresh_capacity(&p)]].concat(), opener()),
    ];
    for (name, world, ixs, by) in rows {
        // The keeper pays the network fee, so the payer is never the owner of the request.
        let signed: Vec<&Keypair> = [&by].into_iter().filter(|k| ixs.iter().any(|ix| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey()))).collect();
        let row = s.case(&mut world.clone(), &format!("the packet of {name}"), "The transaction fits one packet", &ixs, &signed, Expect::Ok, "");
        let bytes = row.out.bytes;
        row.check(bytes <= 1_232, "at most 1,232 bytes");
    }
    complete_transactions(s, &p);
}

/// Sends each instruction in a transaction of its own and compares everything the combined one touched.
fn equals_the_separate_steps(row: &mut Row, before: &World, combined: &World, p: &Pool, ixs: &[Instruction], signers: &[&Keypair]) {
    let mut single = before.clone();
    let mut fees = 0;
    for ix in ixs {
        let by: Vec<&Keypair> = signers.iter().copied().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
        single.must(std::slice::from_ref(ix), &by);
        fees += transaction_fee(1 + by.len(), std::slice::from_ref(ix));
    }
    let mut keys: Vec<Address> = ixs.iter().flat_map(|ix| ix.accounts.iter().map(|a| a.pubkey)).collect();
    keys.sort();
    keys.dedup();
    let wrong = |same: &dyn Fn(Option<Account>, Option<Account>) -> bool| keys.iter().filter(|k| !same(combined.sim.get_account(k), single.sim.get_account(k))).map(|k| k.to_string()).collect::<Vec<_>>().join(" ");
    let bytes = wrong(&|a, b| a.as_ref().map(|a| (&a.owner, &a.data)) == b.as_ref().map(|b| (&b.owner, &b.data)));
    row.check(bytes.is_empty(), format!("owner and bytes of all {} accounts, balances included, are as after the separate steps {bytes}", keys.len()).trim_end());
    let lamports = wrong(&|a, b| a.map_or(0, |a| a.lamports) == b.map_or(0, |b| b.lamports));
    row.check(lamports.is_empty(), format!("their lamports are as after the separate steps {lamports}").trim_end());
    let payer = keeper().pubkey();
    row.check(!keys.contains(&payer) && before.lamports(payer) - single.lamports(payer) == fees, "the fee payer of the separate steps pays the network fees only");
    row.check(!row.out.changed.contains(&payer), "the fee payer of the combined transaction pays the network fee only");
    let owed = |world: &World| [pol::PENDING_DEPOSIT, pol::PENDING_REDEEM, pol::OWED_QUOTE, pol::OWED_SHARES, pol::LOCKED, pol::UNPAID, pol::HELD].map(|at| world.u(p.key, at));
    row.check(owed(combined) == owed(&single) && combined.invariants(p), "every liability of the pool is the same, and the escrows cover it");
}

/// The transaction of section 11 for a pool with a position: an accepted round is not published yet, and
/// neither the market nor the position was refreshed in this slot. All steps are in one transaction.
fn complete_transactions(s: &mut Suite, p: &Pool) {
    let waiting = |mut world: World| {
        let price = world.shown(p);
        world.pass(4);
        world.accept_round(p, price);
        world.pass(1);
        world
    };
    let base = World::with_largest_long();
    let ask = |is_deposit: bool| {
        let mut world = base.clone();
        let request = if is_deposit { world.deposits(p, &deposit("bob", 9 * USDC)) } else { world.redeems(p, &redemption("bob", 1_000_000)) };
        (waiting(world), request)
    };
    let ((deposited, paid_in), (redeemed, shares_in)) = (ask(true), ask(false));
    let mut missing = deposited.clone();
    missing.sim.set_constructed(deposited.shares(p, "bob"), Account::default());
    // A small position beside a small cohort, so that the pool can pay it.
    let mut cohort = World::with_free_cohort();
    cohort.trade(p, "tess", true, 20_000);
    cohort.patch_u64(p.key, pol::LOCKED, 10_000_000);
    let (cohort, ownerless) = (waiting(cohort), waiting(base.clone().ownerless(p)));
    let rows = [
        ("ExecuteLpRequest, a deposit", &deposited, deposited.ix_execute(p, opener().pubkey(), paid_in)), ("ExecuteLpRequest, a redemption with a lot", &redeemed, redeemed.ix_execute(p, opener().pubkey(), shares_in)),
        ("ExecuteLpRequest, the destination missing", &missing, missing.ix_execute(p, opener().pubkey(), paid_in)), ("SettleLocked", &cohort, cohort.ix_settle_locked(p)),
        ("RecoverOrphan", &ownerless, ownerless.ix_recover_orphan(p)),
    ];
    for (name, world, ix) in rows {
        let (code, why) = if name.starts_with("Execute") { (1432, "the price account shows a round older than the request") } else { (1433, "the price account does not show the current round") };
        let by = opener();
        let signed: Vec<&Keypair> = [&by].into_iter().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
        s.code(world, &format!("{name} without the steps before it"), ix.clone(), &signed, code, why);
        let steps = [compute_limit(1_400_000), compute_price(1_000), ix_publish(p.site.mint, p.unit), world.ix_crank(p), world.ix_refresh(p, p.portfolio), ix];
        let mut after = world.clone();
        let row = s.case(&mut after, &format!("the complete transaction of {name}"), "Publish, the refresh of the Adapter, Core's refresh of the pool and the instruction fit one packet", &steps, &signed, Expect::Ok, "");
        let (bytes, units) = (row.out.bytes, row.out.cu);
        row.check(bytes <= 1_232, "at most 1,232 bytes").check(units <= 1_400_000, "at most 1,400,000 units");
        equals_the_separate_steps(row, world, &after, p, &steps[2..], &signed);
        if name.contains("missing") { row.check(after.u(paid_in, req::OWED_SHARES) > 0, "the shares are owed in a receipt"); }
    }
}
