// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Rules that hold across the LP instructions: what a receipt conserves, the order of clock readings and
// slot ages, whose account a refund goes to, payments of zero, and the accounts of the fee settlement
// (sections 11, 11.2, 11.4 and 11.10).

/// Token's refusal to move tokens out of a frozen account.
const ESCROW_FROZEN: Expect = Expect::Code("Token", 17);

fn condition_cases(s: &mut Suite) {
    let p = pool_a();
    receipt_conservation(s, &p);
    clock_cases(s, &p);
    clockless_cases(s, &p);
    owner_cases(s, &p);
    zero_cases(s, &p);
    fee_account_cases(s, &p);
    matrix_cases(s, &p);
}

/// The cells of section 11 that ask for nothing: without a position neither evidence nor the mark is
/// read, and in wind-down no price is. The cells that ask for something are in LP-ORDER.
fn matrix_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-MATRIX (constructed)";
    let useless = |world: &mut World| world.patch(p.price(), |a| { a.data[287] ^= 1; a.data[73] ^= 1; });
    let ownerless = |world: &mut World| world.patch_u64(world.share_mint(p), 36, 0);
    let mut flat = World::with_free_cohort();
    useless(&mut flat);
    let v = flat.reference(p);
    let mut leg = vec![0; 104];
    leg[0] = 1;
    put(&mut leg, 16, p.market.as_ref());
    put(&mut leg, 64, &(ceil(&[v.total()], &[v.l]).small().unwrap() - 1).to_le_bytes());
    let mut profit = flat.clone();
    profit.patch(p.portfolio, |a| put(&mut a.data, pfl::LEGS, &leg));
    s.settlement(&mut flat, p, "SettleLocked, a flat pool, unusable evidence", "A flat pool is worth its capital at every price");
    s.settlement(&mut profit, p, "SettleLocked, a leg with profit only, unusable evidence", "A leg without quantity is not a position");

    let mut flat = World::graduated();
    ownerless(&mut flat);
    useless(&mut flat);
    let mut profit = flat.clone();
    profit.patch(p.portfolio, |a| put(&mut a.data, pfl::LEGS, &leg));
    let mut closing = World::with_largest_long();
    ownerless(&mut closing);
    closing.wind_down(p);
    s.code(&closing, "RecoverOrphan, wind-down, a position of an earlier slot", closing.ix_recover_orphan(p), &[], 1417, "the position is not current");
    closing.refresh(p, p.portfolio);
    for (name, mut world) in [("a flat pool, unusable evidence", flat), ("a leg with profit only, unusable evidence", profit), ("wind-down, a current position, a price of an hour ago", closing)] {
        let mut after = After::new(&world, p);
        after.recovered();
        let ix = world.ix_recover_orphan(p);
        s.leaves(&mut world, &format!("RecoverOrphan, {name}"), "Only a position in an Active market asks for a price", &[ix], &[], &after);
    }
}

/// Every way a request ends, each into accounts that cannot receive, then the collection.
fn receipt_conservation(s: &mut Suite, p: &Pool) {
    s.group = "LP-RECEIPT";
    let bob = wallet("bob");
    let (spare, spare_shares) = (named("another quote account of bob"), named("another share account of bob"));
    let mut base = World::graduated();
    base.next_round(p, START);
    base.seed(spare, token_bytes(quote(), at("bob"), 0));
    base.seed(spare_shares, token_bytes(base.share_mint(p), at("bob"), 0));
    for (what, is_deposit) in [("a deposit", true), ("a redemption with a lot", false)] {
        let ask = |min_out: u64| {
            let mut world = base.clone();
            let request = if is_deposit { world.deposits(p, &Deposit { min_out, ..deposit("bob", 77_777_777) }) } else { world.redeems(p, &Redemption { min_out, ..redemption("bob", 1_000_000) }) };
            let shares = world.shares(p, "bob");
            world.close_tokens("bob", quote_of("bob"), spare);
            world.close_tokens("bob", shares, spare_shares);
            (world, request)
        };
        for end in ["execution", "return", "expiry", "cancellation"] {
            let (mut world, request) = ask(if end == "return" { MAX } else { 0 });
            let lot = world.reserved(p, request);
            let name = format!("{what} ended by {end}, both accounts closed");
            let proves = "What cannot be delivered is owed; the lot closes to the owner although the receipt stays";
            match end {
                "execution" | "return" => { world = world.executable(p); s.execution(&mut world, p, request, &name, proves); }
                "expiry" => { world = world.aged(request, EXPIRY); s.execution(&mut world, p, request, &name, proves); }
                _ => {
                    world = world.aged(request, RETURN_AFTER_SLOTS);
                    s.cancelled(&world, p, &stranger(), request, None, &name, proves);
                    world.must(&[world.ix_cancel(p, stranger().pubkey(), request, None)], &[&stranger()]);
                }
            }
            let d = world.data(request);
            let kept = !d.is_empty() && d[req::STATE] == 3 && lot.is_none_or(|k| !world.exists(k));
            s.rows.last_mut().unwrap().check(kept, "a receipt is left and no reserved lot");
            if d.is_empty() { continue; }
            let owed = (u64_at(&d, req::OWED_QUOTE), u64_at(&d, req::OWED_SHARES));
            let mut after = After::new(&world, p);
            after.moves(p.deposit_escrow, spare, owed.0);
            after.moves(p.share_escrow, spare_shares, owed.1);
            after.pool(pol::OWED_QUOTE, -i128::from(owed.0));
            after.pool(pol::OWED_SHARES, -i128::from(owed.1));
            after.closed(request, "request", at("bob"));
            let ix = world.ix_collect_request(p, at("bob"), request, spare, spare_shares);
            s.leaves(&mut world, &format!("{what} ended by {end}, collected"), "The receipt pays exactly what it records and closes to the owner", &[ix.clone()], &[&bob], &after);
            let empty = [pol::PENDING_DEPOSIT, pol::PENDING_REDEEM, pol::OWED_QUOTE, pol::OWED_SHARES].iter().all(|at| world.u(p.key, *at) == 0) && world.tokens(p.deposit_escrow) == 0 && world.tokens(p.share_escrow) == 0;
            s.rows.last_mut().unwrap().check(empty, "no counter and no escrow keeps anything of the request");
            s.code(&world, &format!("{what} ended by {end}, collected twice"), ix, &[&bob], 1420, "the request is closed");
        }
    }
}

/// LP-CLOCK: both ends of every bound of the evidence, and stored slots ahead of the current one.
fn clock_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-CLOCK (constructed)";
    let bob = wallet("bob");
    let mut world = World::graduated();
    let request = world.redeems(p, &redemption("bob", 1_000_000));
    let world = world.executable(p);
    let (slot, now) = world.now();
    let with_evidence = |offset: i64, signed: u64| {
        let mut world = world.clone();
        for (k, at) in [(p.price(), 93), (p.reference(), 64)] { world.patch_u64(k, at, (now + offset) as u64); }
        world.patch_u64(p.price(), 208, signed);
        world.patch_u64(request, req::TIME, (now - 100) as u64);
        world
    };
    for (name, offset, signed, usable) in [
        ("evidence of 60 seconds ago", -60, slot, true), ("evidence of 61 seconds ago", -61, slot, false),
        ("evidence of 30 seconds ahead", 30, slot, true), ("evidence of 31 seconds ahead", 31, slot, false),
        ("evidence signed at the age limit", 0, slot - EVIDENCE_AGE_SLOTS, true), ("evidence signed one slot too long ago", 0, slot - EVIDENCE_AGE_SLOTS - 1, false), ("evidence signed one slot ahead", 0, slot + 1, false),
        ("evidence signed at the end of 64 bits", 0, MAX, false), ("evidence too old by both bounds", -61, slot - EVIDENCE_AGE_SLOTS - 1, false),
    ] {
        let mut world = with_evidence(offset, signed);
        if usable { s.execution(&mut world, p, request, name, "Both ends of the bounds are inclusive"); } else { s.not_executed(&world, p, request, name, 1433, "the evidence is not usable"); }
    }

    // A stored slot ahead of the current one counts as age zero.
    for (name, ahead) in [("one slot ahead", slot + 1), ("near the end of 64 bits", MAX - 1)] {
        let mut later = world.clone();
        later.patch_u64(request, req::SLOT, ahead);
        s.not_cancelled(&later, p, &bob, request, &format!("a request made {name}, cancelled"), 1434, "its age is zero");
        s.not_executed(&later, p, request, &format!("a request made {name}, executed"), 1432, "it has not expired, and no round is newer");
        for (field, at) in [("last round", 72), ("last candidate", 204)] {
            let mut world = world.at_slot(world.u(p.reference(), 72) + 5_000);
            world.patch(p.reference(), |a| { a.data[13] = 1; put(&mut a.data, 136, &0i64.to_le_bytes()); put(&mut a.data, 204, &1u64.to_le_bytes()); });
            s.cancelled(&world, p, &bob, request, None, &format!("an outage before its {field} is set {name}"), "The same state without the change is an outage");
            world.patch_u64(p.reference(), at, if ahead == MAX - 1 { ahead } else { world.now().0 + 1 });
            s.not_cancelled(&world, p, &bob, request, &format!("a {field} {name}"), 1435, "its age is zero, so publication counts as running");
        }
        let mut fresh = World::graduated();
        let deposited = fresh.deposits(p, &deposit("bob", 9 * USDC));
        let mut fresh = fresh.executable(p);
        fresh.patch_u64(p.market, mkt::LAST_ORACLE, if ahead == MAX - 1 { ahead } else { fresh.now().0 + 1 });
        s.execution(&mut fresh, p, deposited, &format!("a deposit into a market updated {name}"), "The age of the update is zero");
    }
    // Slot 1 is the first in which a program runs; no lookup table is active yet.
    let mut zero = World::graduated();
    let waiting = zero.redeems(p, &redemption("bob", 1_000_000));
    zero.sim.forget_lookup_tables();
    zero.clock(1, now);
    s.not_cancelled(&zero, p, &bob, waiting, "a cancellation in slot one", 1434, "a request of a later slot has the age zero");

    // Two failures of time at once.
    let mut both = with_evidence(-61, slot);
    both.patch_u64(request, req::TIME, (now - 50) as u64);
    s.not_executed(&both, p, request, "no newer round, and evidence of 61 seconds ago", 1432, "the round is judged before the evidence");
    let mut winding = World::graduated();
    winding.wind_down(p);
    winding.patch_u64(winding.share_mint(p), 36, 0);
    winding.clock(winding.now().0, -1);
    s.code(&winding, "RecoverOrphan in wind-down with a negative clock", winding.ix_recover_orphan(p), &[], 1470, "a pool in wind-down judges its positions by the slot");
}

/// LP-CLOCK: a branch that needs no clock does not read it, so a negative one changes nothing there.
fn clockless_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-CLOCK (constructed)";
    let (bob, carol) = (wallet("bob"), wallet("carol"));
    let before_1970 = |world: &World| { let mut world = world.clone(); let slot = world.now().0; world.clock(slot, -1); world };
    let proves = "This branch reads no clock";
    let mut world = World::with_free_cohort();
    let request = world.redeems(p, &redemption("bob", 1_000_000));
    let mut settled = world.clone().executable(p);
    settled.settles(p);
    let ix = settled.ix_collect_locked(p, "carol", 0, 7);
    s.case(&mut before_1970(&settled), "CollectLocked before 1970", proves, &[ix], &[&carol], Expect::Ok, "");
    let ix = settled.ix_settle_fees(p);
    s.case(&mut before_1970(&settled), "SettleFees before 1970", proves, &[ix], &[], Expect::Ok, "");
    world.wind_down(p);
    let mut early = before_1970(&world);
    s.not_settled(&early, p, "SettleLocked in wind-down", 1413, "the state of the market is judged without a clock");
    s.cancelled(&early, p, &bob, request, None, "CancelLpRequest in wind-down", proves);
    s.execution(&mut early, p, request, "ExecuteLpRequest in wind-down", proves);
    world.resolve(p, &[]);
    let mut resolved = before_1970(&world);
    s.execution(&mut resolved.clone(), p, request, "ExecuteLpRequest in a resolved market", proves);
    s.settlement(&mut resolved, p, "SettleLocked in a resolved market", proves);
    let ix = resolved.ix_redeem_resolved(p, "bob", 1_000_000, 0, 1);
    s.case(&mut resolved, "RedeemResolved before 1970", proves, &[ix], &[&bob], Expect::Ok, "");
    let mut orphan = World::graduated();
    orphan.end_market(p);
    orphan.patch_u64(orphan.share_mint(p), 36, 0);
    let mut orphan = before_1970(&orphan);
    let mut after = After::new(&orphan, p);
    after.recovered();
    let ix = orphan.ix_recover_orphan(p);
    s.leaves(&mut orphan, "RecoverOrphan in a resolved market", proves, &[ix], &[], &after);

    let mut receipt = World::graduated();
    let request = receipt.deposits(p, &deposit("bob", 9 * USDC));
    receipt.freeze(quote_of("bob"));
    let mut receipt = receipt.aged(request, RETURN_AFTER_SLOTS);
    receipt.must(&[receipt.ix_cancel(p, stranger().pubkey(), request, None)], &[&stranger()]);
    receipt.thaw(quote_of("bob"));
    let ix = receipt.ix_collect_request(p, at("bob"), request, quote_of("bob"), receipt.share_mint(p));
    s.case(&mut before_1970(&receipt), "CollectRequest", proves, &[ix], &[&bob], Expect::Ok, "");
}

/// LP-OWNER: refunds go to the owner a request records. Requests of another pool: LP-ISOLATED.
fn owner_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-OWNER";
    let bob = wallet("bob");
    let mut world = World::graduated();
    world.next_round(p, START);
    for (name, request) in [("a deposit", world.deposits(p, &deposit("bob", 9 * USDC))), ("a redemption with a lot", world.redeems(p, &redemption("bob", 1_000_000)))] {
        let world = world.aged(request, RETURN_AFTER_SLOTS);
        for (who, by) in [("the owner", &bob), ("a stranger", &stranger())] {
            let ix = edited(&world.ix_cancel(p, by.pubkey(), request, None), |_, a| a[6].pubkey = at("carol"));
            s.code(&world, &format!("{name} cancelled by {who}, refunds to somebody else"), ix, &[by], 1420, "account 6 is the owner the request records");
        }
        let ready = world.executable(p);
        let ix = edited(&ready.ix_execute(p, keeper().pubkey(), request), |_, a| a[15].pubkey = at("carol"));
        s.code(&ready, &format!("{name} executed, refunds to somebody else"), ix, &[], 1420, "account 15 is the owner the request records");
    }
}

impl Suite {
    /// The last case paid zero: nothing was withdrawn, and Core was not asked to.
    fn without_withdrawal(&mut self) {
        let row = self.rows.last_mut().unwrap();
        let calls = row.out.calls.join(" ");
        row.check(row.out.accepted && !calls.contains("Core"), format!("Core is not called {calls}").trim_end());
    }
}

/// LP-ZERO: with a payment of zero only the withdrawal and its transfer are left out.
fn zero_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-ZERO";
    let mut flat = World::graduated();
    let request = flat.redeems(p, &redemption("carol", 1));
    let mut flat = flat.executable(p);
    let outcome = s.execution(&mut flat, p, request, "a redemption of one share", "The share burns, the request and its lot close");
    s.shows(outcome, |o| matches!(o, LpOutcome::Redeemed { pay: 0, lock: 0, .. }));
    s.without_withdrawal();
    let mut ended = World::graduated();
    ended.end_market(p);
    ended.must(&[ended.ix_settle_fees(p)], &[]);
    let mut after = After::new(&ended, p);
    let pay = after.resolved_redemption("bob", 1);
    let ix = ended.ix_redeem_resolved(p, "bob", 1, 0, ACCEPT_ZERO);
    let mut frozen = ended.clone();
    frozen.freeze(quote_of("bob"));
    s.leaves(&mut ended, "RedeemResolved of one share", "The share burns", &[ix.clone()], &[&wallet("bob")], &after);
    s.rows.last_mut().unwrap().check(pay == 0, "the payment is zero");
    s.without_withdrawal();
    s.code(&frozen, "RedeemResolved of one share, a frozen destination", ix, &[&wallet("bob")], 1428, "the destination is judged for a payment of zero as well");

    s.group = "LP-ZERO (constructed)";
    let mut empty = World::with_free_cohort();
    empty.must(&[empty.ix_settle_fees(p)], &[]);
    for at in [pfl::LOCKED, pfl::CAPITAL] { empty.patch_u64(p.portfolio, at, 0); }
    let pay = s.settlement(&mut empty, p, "a settlement of zero", "The epoch ends and its record says zero");
    s.rows.last_mut().unwrap().check(pay == 0, "the payment is zero");
    s.without_withdrawal();
    let mut after = After::new(&empty, p);
    after.lot_collected("carol", 0, 7);
    let ix = empty.ix_collect_locked(p, "carol", 0, 7);
    s.leaves(&mut empty, "a lot of zero", "The lot closes to its holder", &[ix], &[&wallet("carol")], &after);
    let row = s.rows.last_mut().unwrap();
    let silent = row.out.calls.is_empty();
    row.check(silent, "no program is called");
}

/// FEE-ACCOUNTS: the recipient of the reward and the escrow it lands in.
fn fee_account_cases(s: &mut Suite, p: &Pool) {
    s.group = "FEE-ACCOUNTS";
    let mut idle = World::graduated();
    idle.freeze(p.fee_escrow);
    s.settles_fees(&mut idle, p, "a frozen fee escrow without a reward", "Nothing moves, so the freeze stops nothing");
    s.treasury_leaves(&idle, p, "a frozen fee escrow without a reward");
    let mut earned = World::with_largest_long();
    earned.trade(p, "tess", true, 1_000);
    let reward = earned.u(p.market, mkt::REWARD);
    earned.freeze(p.fee_escrow);
    let row = s.refused(&earned, "a frozen fee escrow with a reward", earned.ix_settle_fees(p), &[], ESCROW_FROZEN, "the transfer of the reward fails");
    row.check(reward > 0, "the market owes a reward");
    s.treasury_leaves(&earned, p, "a frozen fee escrow with a reward");
    s.group = "FEE-ACCOUNTS (constructed)";
    let mut elsewhere = World::graduated();
    elsewhere.patch(p.market, |a| put(&mut a.data, 312, at("carol").as_ref()));
    s.code(&elsewhere, "a market that pays its reward to somebody else", elsewhere.ix_settle_fees(p), &[], 1445, "the recipient is the pool's reward authority");
    s.treasury_leaves(&elsewhere, p, "a market that pays its reward to somebody else");
}
