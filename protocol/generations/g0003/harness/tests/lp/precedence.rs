// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP-PRECEDENCE: a counter that does not fit, or does not cover what it must discharge, is refused
// before any token moves (section 11.10). Beside it stands a token account whose transfer would fail.
// A fee settlement inside another instruction is a unit of its own: its counters come before its transfers,
// and the counters of the enclosing instruction between it and that instruction's own first transfer.
// LOT-INTERVAL: a lot outside its epoch, and the last epoch number.

/// One instruction with a frozen token account, alone and beside a counter at a bad value.
struct Contest { name: &'static str, world: World, ix: Instruction, signer: Option<Keypair>, frozen: Address, counter: usize, value: u64 }

fn precedence_cases(s: &mut Suite) {
    let p = pool_a();
    s.group = "LP-PRECEDENCE";
    for c in contests(&p) {
        let signers: Vec<&Keypair> = c.signer.iter().collect();
        s.case(&mut c.world.clone(), &format!("{}: as it is", c.name), "Without both faults the instruction succeeds", &[c.ix.clone()], &signers, Expect::Ok, "");
        let mut frozen = c.world.with_token_state(c.frozen, 2);
        s.refused(&frozen, &format!("{}: a frozen account", c.name), c.ix.clone(), &signers, ESCROW_FROZEN, "the transfer fails");
        frozen.patch_u64(p.key, c.counter, c.value);
        s.code(&frozen, &format!("{}: a frozen account and a bad counter", c.name), c.ix, &signers, 1448, "the counter is judged before a token moves").before_any_call();
    }
    enclosed_settlements(s, &p);
    order_of_reads(s, &p);
    lot_interval_cases(s, &p);
}

/// An instruction that first settles a reward and then finds a counter of its own at a bad value. `succeeds`
/// runs it with the counter as it was and compares every byte.
struct Enclosing { name: &'static str, world: World, counter: usize, value: u64, ix: Box<dyn Fn(&World) -> Instruction>, signer: Option<Keypair>, succeeds: Box<dyn Fn(&mut Suite, &mut World, &str)> }

fn enclosed_settlements(s: &mut Suite, p: &Pool) {
    s.group = "LP-PRECEDENCE";
    for c in enclosings(p) {
        let (name, signers) = (c.name, c.signer.iter().collect::<Vec<_>>());
        let reward = c.world.u(p.market, mkt::REWARD);
        let mut bad = c.world.clone();
        bad.patch_u64(p.key, c.counter, c.value);
        let row = s.code(&bad, &format!("{name}: a reward is settled, then a bad counter"), (c.ix)(&bad), &signers, 1448, "the counter is judged after the settlement and before the next transfer");
        let settled = row.out.calls.iter().any(|program| program == "Core");
        row.check(reward > 0 && settled, "the reward was claimed before the refusal, and the refusal undid it");
        let frozen = bad.with_token_state(p.fee_escrow, 2);
        s.refused(&frozen, &format!("{name}: a frozen fee escrow and a bad counter"), (c.ix)(&bad), &signers, ESCROW_FROZEN, "the transfer of the settlement comes before the counter");
        bad.patch_u64(p.key, c.counter, c.world.u(p.key, c.counter));
        (c.succeeds)(s, &mut bad, &format!("{name}: the counter is valid again"));
    }
}

fn enclosings(p: &Pool) -> Vec<Enclosing> {
    let mut all = vec![];
    let p = *p;
    let settles = |s: &mut Suite, world: &mut World, name: &str| { s.settlement(world, &pool_a(), name, "The same instruction settles the reward and the cohort"); };
    for (name, frozen, is_deposit, counter, value) in [
        ("ExecuteLpRequest, a deposit", false, true, pol::PENDING_DEPOSIT, 0), ("ExecuteLpRequest, a redemption", false, false, pol::PENDING_REDEEM, 0),
        ("ExecuteLpRequest, a payment that stays owed", true, false, pol::OWED_QUOTE, MAX),
    ] {
        let mut world = World::with_largest_long();
        let request = if is_deposit { world.deposits(&p, &deposit("bob", 9 * USDC)) } else { world.redeems(&p, &redemption("bob", 1_000_000)) };
        let mut world = world.executable(&p);
        if frozen { world.freeze(quote_of("bob")); }
        all.push(Enclosing {
            name, world, counter, value, signer: None, ix: Box::new(move |world| world.ix_execute(&p, keeper().pubkey(), request)),
            succeeds: Box::new(move |s, world, name| { s.execution(world, &p, request, name, "The same instruction settles the reward and ends the request"); }),
        });
    }
    let mut cohort = World::with_free_cohort();
    for buy in [true, false] { cohort.trade(&p, "tess", buy, 1_000); }
    let mut ended = cohort.clone();
    ended.end_market(&p);
    for (name, world, counter) in [
        ("SettleLocked", &cohort, pol::UNPAID), ("SettleLocked, the last epoch number", &cohort, pol::EPOCH), ("SettleLocked after the resolution", &ended, pol::UNPAID),
    ] {
        all.push(Enclosing { name, world: world.clone(), counter, value: MAX, signer: Some(opener()), ix: Box::new(move |world| world.ix_settle_locked(&p)), succeeds: Box::new(settles) });
    }
    let mut orphan = World::graduated();
    orphan.trader("tess", 1_000 * USDC);
    orphan.next_round(&p, START);
    for buy in [true, false] { orphan.trade(&p, "tess", buy, 1_000); }
    orphan.end_market(&p);
    let orphan = orphan.ownerless(&p);
    // The settlement takes the counter exactly to its end, and the recovered amount no longer fits.
    let mut after = After::new(&orphan, &p);
    after.fees();
    let part = u64_at(after.of(p.key, "pool"), pol::HELD) - orphan.u(p.key, pol::HELD);
    assert!(part > 0, "the treasury has a part of the reward");
    all.push(Enclosing {
        name: "RecoverOrphan", world: orphan, counter: pol::HELD, value: MAX - part, signer: None, ix: Box::new(move |world| world.ix_recover_orphan(&p)),
        succeeds: Box::new(move |s, world, name| {
            let mut after = After::new(world, &p);
            after.recovered();
            let ix = world.ix_recover_orphan(&p);
            s.leaves(world, name, "The same instruction settles the reward and recovers the rest", &[ix], &[], &after);
        }),
    });
    all
}

/// Three pairs of checks that share a code (row 73 of section 18). What an instruction reads leaves no trace
/// in the runner. Shown is where it stops: beside the first broken condition the second changes nothing, in
/// any form, down to the compute unit, and alone it stops the instruction later.
fn order_of_reads(s: &mut Suite, p: &Pool) {
    s.group = "LP-PRECEDENCE";
    let mut world = World::graduated();
    let request = world.deposits(p, &deposit("bob", 9 * USDC));
    let world = world.executable(p);
    let execute = world.ix_execute(p, keeper().pubkey(), request);
    let instead = |code, name: &str, position: usize, k: Address| fault(code, name, move |_, ix| ix.accounts[position].pubkey = k);
    let of_escrow = |name: &str, at: usize, bytes: Vec<u8>| wrote(1445, name, p.fee_escrow, at, bytes);
    let fee_escrow = p.fee_escrow;
    let pairs = [
        ("the market before the price account", execute.clone(), copied(1405, "another market", 3),
         vec![copied(1405, "a copy of the price account", 5), instead(1405, "no account as price account", 5, named("no price account")), instead(1405, "a wallet as price account", 5, at("carol"))]),
        ("the stored pool before the kind", execute, wrote(1420, "another stored pool", request, req::POOL, vec![1, 2]),
         [2, 3, 255].map(|kind| wrote(1420, &format!("the kind {kind}"), request, req::KIND, vec![kind])).into()),
        ("the reward's recipient before the fee escrow", world.ix_settle_fees(p), wrote(1445, "another recipient", p.market, 312, vec![1, 2]),
         vec![of_escrow("an escrow of another mint", 0, vec![1, 2]), of_escrow("an escrow under another authority", 32, vec![1, 2]), of_escrow("an escrow that is not initialised", 108, vec![0]),
              fault(1445, "an escrow of another program", move |world, _| world.patch(fee_escrow, |a| a.owner = third_party()))]),
    ];
    for (name, ix, first, seconds) in pairs {
        s.sequence(&format!("read order: {name}"), "Beside the first broken condition no form of the second changes anything; alone it stops the instruction later", |steps| {
            steps.constructed = vec!["conditions broken by direct writes".into()];
            let mut stop = |broken: &[&Fault]| {
                let (mut world, mut ix) = (world.clone(), ix.clone());
                for f in broken { (f.breaks)(&mut world, &mut ix); }
                steps.transactions += 1;
                let out = send(&mut world, &[], &[ix]);
                (out.matches(&first.expect), out.own_cu)
            };
            let (refused, units) = stop(&[&first]);
            let mut found = vec![(refused, format!("{} alone stops it after {units} units", first.name))];
            for second in &seconds {
                let (alone, both) = (stop(&[second]), stop(&[&first, second]));
                found.push((alone.0 && alone.1 > units, format!("{} alone stops it with the same code after {} units", second.name, alone.1)));
                found.push((both == (true, units), format!("with both it stops after {} units", both.1)));
            }
            for (ok, what) in found { steps.check(ok, &what); }
        });
    }
}

fn contests(p: &Pool) -> Vec<Contest> {
    let mut all = vec![];
    let base = World::graduated();
    let bob = || Some(wallet("bob"));
    let mut add = |name, world: &World, ix, signer, frozen, counter, value| all.push(Contest { name, world: world.clone(), ix, signer, frozen, counter, value });
    let shares = base.shares(p, "bob");
    add("RequestDeposit", &base, base.ix_request_deposit(p, &deposit("bob", 5)), bob(), quote_of("bob"), pol::PENDING_DEPOSIT, MAX);
    let without_lot = Redemption { flags: NO_LOCK, ..redemption("bob", 5) };
    add("RequestRedeem", &base, base.ix_request_redeem(p, &without_lot), bob(), shares, pol::PENDING_REDEEM, MAX);

    let mut asked = base.clone();
    let request = asked.deposits(p, &deposit("bob", 9 * USDC));
    let expired = asked.aged(request, EXPIRY);
    add("ExecuteLpRequest, a return", &expired, expired.ix_execute(p, keeper().pubkey(), request), None, p.deposit_escrow, pol::PENDING_DEPOSIT, 0);
    let priced = asked.clone().executable(p);
    add("ExecuteLpRequest, a deposit", &priced, priced.ix_execute(p, keeper().pubkey(), request), None, p.deposit_escrow, pol::PENDING_DEPOSIT, 0);
    let old = asked.aged(request, RETURN_AFTER_SLOTS);
    add("CancelLpRequest", &old, old.ix_cancel(p, at("bob"), request, None), bob(), p.deposit_escrow, pol::PENDING_DEPOSIT, 0);
    let mut receipt = expired;
    receipt.freeze(quote_of("bob"));
    receipt.executes(p, request);
    receipt.thaw(quote_of("bob"));
    add("CollectRequest", &receipt, receipt.ix_collect_request(p, at("bob"), request, quote_of("bob"), receipt.share_mint(p)), bob(), p.deposit_escrow, pol::OWED_QUOTE, 0);

    let mut cohort = World::with_free_cohort();
    // The reward of the trades is settled first, so that only the withdrawal moves tokens.
    cohort.must(&[cohort.ix_settle_fees(p)], &[]);
    add("SettleLocked", &cohort, cohort.ix_settle_locked(p), Some(opener()), p.release_escrow, pol::UNPAID, MAX);
    cohort.settles(p);
    add("CollectLocked", &cohort, cohort.ix_collect_locked(p, "carol", 0, 7), Some(wallet("carol")), p.release_escrow, pol::UNPAID, 0);

    let mut earned = World::with_largest_long();
    earned.trade(p, "tess", true, 1_000);
    add("SettleFees", &earned, earned.ix_settle_fees(p), None, p.fee_escrow, pol::HELD, MAX);
    let mut ended = World::with_free_cohort();
    ended.trade(p, "tess", true, 1_000);
    ended.trade(p, "tess", false, 1_000);
    ended.end_market(p);
    add("SettleLocked, its fee settlement", &ended, ended.ix_settle_locked(p), Some(opener()), p.fee_escrow, pol::HELD, MAX);
    let mut ended = base.clone();
    ended.trader("tess", 1_000 * USDC);
    ended.next_round(p, START);
    ended.trade(p, "tess", true, 1_000);
    ended.trade(p, "tess", false, 1_000);
    ended.end_market(p);
    add("RedeemResolved, its fee settlement", &ended, ended.ix_redeem_resolved(p, "bob", 1_000_000, 0, 0), bob(), p.fee_escrow, pol::HELD, MAX);
    let orphan = ended.ownerless(p);
    add("RecoverOrphan, its fee settlement", &orphan, orphan.ix_recover_orphan(p), None, p.fee_escrow, pol::HELD, MAX);
    let mut idle = orphan;
    idle.must(&[idle.ix_settle_fees(p)], &[]);
    add("RecoverOrphan, the recovered amount", &idle, idle.ix_recover_orphan(p), None, p.fee_escrow, pol::HELD, MAX);
    all
}

fn lot_interval_cases(s: &mut Suite, p: &Pool) {
    s.group = "LOT-INTERVAL";
    let carol = wallet("carol");
    let mut world = World::with_free_cohort();
    let mut last = world.clone();
    world.settles(p);
    let (lot, end) = (p.lot(at("carol"), 7).0, p.epoch_end(0));
    let (lock, total) = (world.u(lot, 96), world.u(end, 16));
    let ix = world.ix_collect_locked(p, "carol", 0, 7);
    for (name, start, lock, inside) in [("the last shares of its epoch", total - lock, lock, true), ("one share beyond its epoch", total - lock + 1, lock, false), ("a start at the end of 64 bits", MAX, lock, false),
                                        ("more shares than its epoch", 0, total + 1, false)] {
        let mut world = world.clone();
        world.patch_u64(lot, 88, start);
        world.patch_u64(lot, 96, lock);
        let expect = if inside { Expect::Ok } else { Expect::Code(PROGRAM, 1439) };
        s.case(&mut world, &format!("a lot with {name}"), "A lot lies inside the epoch that pays it", &[ix.clone()], &[&carol], expect, "start and shares lie inside the epoch");
    }
    last.patch_u64(p.key, pol::EPOCH, MAX);
    s.not_settled(&last, p, "the last epoch number", 1448, "the next epoch would have the number zero again");
    last.patch_u64(p.key, pol::EPOCH, MAX - 1);
    s.settlement(&mut last, p, "the last epoch number but one", "The next epoch still has a number of its own");
}
