// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Locked shares: settlement of the cohort, collection of its lots, and the reservation of a lot
// (sections 11.2 and 11.5).

impl After {
    /// 11.5 after the fees: the whole cohort leaves at `floor(L x E / T)`.
    fn settled(&mut self) -> u64 {
        self.fees();
        let (p, v) = (self.pool, self.values());
        let pay = v.settle_locked().expect("the cohort can be settled");
        let epoch = u64_at(self.of(p.key, "pool"), pol::EPOCH);
        self.capital(p.release_escrow, pay, false);
        self.pool(pol::UNPAID, pay.into());
        self.set(p.key, "pool", pol::LOCKED, 0);
        self.set(p.key, "pool", pol::EPOCH, epoch + 1);
        let mut end = vec![0; 32];
        put(&mut end, 0, b"PULEND01");
        words(&mut end, &[(8, epoch), (16, v.l), (24, pay)]);
        self.created(p.epoch_end(epoch), "epoch end", end, opener().pubkey(), self.before.rent(32));
        pay
    }
    fn lot_collected(&mut self, user: &str, epoch: u64, number: u32) -> u64 {
        let p = self.pool;
        let lot = p.lot(at(user), number).0;
        let (d, end) = (self.before.data(lot), self.before.data(p.epoch_end(epoch)));
        let part = lot_part(u64_at(&d, 88), u64_at(&d, 96), u64_at(&end, 16), u64_at(&end, 24));
        self.moves(p.release_escrow, quote_of(user), part);
        self.pool(pol::UNPAID, -i128::from(part));
        self.closed(lot, "lot", at(user));
        part
    }
}

/// Holders whose redemptions left locked shares, with the numbers of their lots.
const COHORT: [(&str, u32); 2] = [("carol", 7), ("alice", 0)];

impl World {
    /// Two lots of epoch 0 against a pool with a position; `bob` keeps ordinary shares.
    fn with_cohort() -> Self {
        let (mut world, p) = (Self::with_largest_long(), pool_a());
        for (user, lot) in COHORT {
            let shares = world.balance_of(&p, user);
            let request = world.redeems(&p, &Redemption { lot, ..redemption(user, shares) });
            world = world.executable(&p);
            world.executes(&p, request);
            assert!(world.u(p.lot(at(user), lot).0, 96) > 0, "{user} holds a lot");
        }
        world
    }
    /// The trader has closed, so every amount can be paid.
    fn with_free_cohort() -> Self {
        let (mut world, p) = (Self::with_cohort(), pool_a());
        let quantity = world.open_position(&p, portfolio_of("tess")).unwrap().raw;
        world.trade(&p, "tess", false, quantity);
        world
    }
    fn settles(&mut self, p: &Pool) { self.must(&[self.ix_settle_locked(p)], &[&opener()]); }
    /// `age` slots after the market's last update, with a new round that the market has not taken in.
    fn since_update(&self, p: &Pool, age: u64) -> Self {
        let mut world = self.at_slot(self.u(p.market, mkt::LAST_ORACLE) + age);
        world.accept_round(p, START);
        world.must(&[ix_publish(p.site.mint, p.unit)], &[]);
        world
    }
}

impl Suite {
    /// The settlement of the cohort by a caller who funds the epoch end; returns the payment.
    fn settlement(&mut self, world: &mut World, p: &Pool, name: &str, proves: &str) -> u64 {
        let mut after = After::new(world, p);
        let pay = after.settled();
        let ix = world.ix_settle_locked(p);
        self.leaves(world, name, proves, &[ix], &[&opener()], &after);
        pay
    }
    fn not_settled(&mut self, world: &World, p: &Pool, name: &str, code: u32, why: &str) {
        self.code(world, name, world.ix_settle_locked(p), &[&opener()], code, why);
    }
}

fn settlement_cases(s: &mut Suite) {
    let p = pool_a();
    let world = World::with_free_cohort();
    lock_cases(s, &p, &world);
    settlement_edges(s, &p, &world);
    settlement_states(s, &p, &world);
    reservation_cases(s, &p, &world);
    settlement_order(s, &p, &world);
}

fn lock_cases(s: &mut Suite, p: &Pool, world: &World) {
    s.group = "LP-LOCK-SETTLE";
    s.not_settled(&World::with_cohort(), p, "the pool cannot pay the cohort yet", 1443, "the payment exceeds what may leave the pool");
    s.not_settled(&World::graduated(), p, "no locked shares", 1441, "there is no cohort");
    let mut settled = world.clone();
    let pay = s.settlement(&mut settled, p, "two lots are settled", "The cohort leaves at the pool's value; epoch end, counters and escrow are exact");
    s.not_settled(&settled, p, "settled again", 1441, "the next epoch has no locked shares");
    collection_order(s, p, &settled);
    s.group = "LP-LOCK-SETTLE";
    let mut sum = 0;
    for (user, lot) in COHORT {
        let mut after = After::new(&settled, p);
        sum += after.lot_collected(user, 0, lot);
        let ix = settled.ix_collect_locked(p, user, 0, lot);
        s.leaves(&mut settled, &format!("{user} collects the lot"), "Each lot receives its part once; the lot closes to the holder", &[ix.clone()], &[&wallet(user)], &after);
        s.code(&settled, &format!("{user} collects again"), ix, &[&wallet(user)], 1439, "the lot is closed");
    }
    let unpaid = settled.u(p.key, pol::UNPAID);
    s.rows.last_mut().unwrap().check(sum == pay && unpaid == 0, "the lots add up to the settled payment, and nothing is owed");
}

/// The edges of 1442 and 1443, and a pool without equity, set on the pool's portfolio directly.
fn settlement_edges(s: &mut Suite, p: &Pool, world: &World) {
    s.group = "LP-LOCK-SETTLE (constructed)";
    let v = world.reference(p);
    let mut leg = vec![0; 104];
    leg[0] = 1;
    put(&mut leg, 16, p.market.as_ref());
    // The least R with floor(L x R / T) = 1.
    let edge = ceil(&[v.total()], &[v.l]).small().unwrap();
    let with_profit = |leg: &mut Vec<u8>, profit: u64| {
        put(leg, 64, &profit.to_le_bytes());
        let mut world = world.clone();
        world.patch(p.portfolio, |a| put(&mut a.data, pfl::LEGS, leg));
        world
    };
    s.settlement(&mut with_profit(&mut leg, edge - 1), p, "pending profit that rounds to zero", "The cohort gives up less than one atom");
    s.not_settled(&with_profit(&mut leg, edge), p, "pending profit of one atom for the cohort", 1442, "the cohort waits for its profit");
    let share = floor(&[v.l, v.e], &[v.total()]).small().unwrap();
    // Free capital moves into locked margin, so the equity stays. Fees are settled before.
    let with_free = |free: u64| {
        let mut world = world.clone();
        world.must(&[world.ix_settle_fees(p)], &[]);
        world.patch_u64(p.portfolio, pfl::LOCKED, v.e - free);
        world.patch_u64(p.portfolio, pfl::CAPITAL, free);
        world
    };
    s.settlement(&mut with_free(share), p, "exactly the payment is available", "The limit is inclusive");
    s.not_settled(&with_free(share - 1), p, "one atom less than the payment is available", 1443, "the payment exceeds what may leave the pool");
    let mut empty = with_free(0);
    empty.patch_u64(p.portfolio, pfl::LOCKED, 0);
    let pay = s.settlement(&mut empty, p, "a payment of zero", "The withdrawal is skipped and everything else happens");
    s.rows.last_mut().unwrap().check(pay == 0, "the payment is zero");
    let mut after = After::new(&empty, p);
    after.lot_collected("carol", 0, 7);
    let ix = empty.ix_collect_locked(p, "carol", 0, 7);
    s.leaves(&mut empty, "a lot of a cohort without equity", "No tokens move and the lot closes", &[ix], &[&wallet("carol")], &after);
}

/// SETTLE-FRESH, SETTLE-RESTORED and LP-SETTLE-STATE.
fn settlement_states(s: &mut Suite, p: &Pool, world: &World) {
    s.group = "SETTLE-FRESH";
    let mut last = world.since_update(p, SETTLE_AGE_SLOTS);
    s.settlement(&mut last, p, "at the age limit of the last update of the market", "The limit is inclusive");
    for age in [SETTLE_AGE_SLOTS + 1, WIND_DOWN_AFTER_SLOTS] {
        let old = world.since_update(p, age);
        s.not_settled(&old, p, &format!("{age} slots after the last update of the market"), 1471, "the market needs a refresh first");
        s.refreshed_settlement(&old, p, &format!("{age} slots after the last update, refreshed in the same transaction"));
    }
    // With a position in the pool the refresh takes the pool's leg along.
    let mut held = world.clone();
    held.trade(p, "tess", true, 20_000);
    held.patch_u64(p.key, pol::LOCKED, 1_000);
    let old = held.since_update(p, SETTLE_AGE_SLOTS + 1);
    s.not_settled(&old, p, "a pool with a position, one slot beyond the age limit", 1471, "the age is judged before the position");
    s.refreshed_settlement(&old, p, "a pool with a position, refreshed in the same transaction");
    documented_difference(s, last, p);
    exact_difference(s, p, world);
    s.group = "SETTLE-FRESH";
    let mut restored = world.since_update(p, STALE_SLOTS);
    s.not_settled(&restored, p, "9001 slots after the last update of the market", 1413, "anyone could start the wind-down now");

    s.group = "SETTLE-RESTORED";
    restored.market_at(p, START);
    let paid = s.settlement(&mut restored, p, "after a refresh of the overdue market", "A refreshed market is an ordinary Active market again");
    restored.end_market(p);
    let bob = restored.balance_of(p, "bob");
    let mut after = After::new(&restored, p);
    after.resolved_redemption("bob", bob);
    let ix = restored.ix_redeem_resolved(p, "bob", bob, 0, 0);
    s.leaves(&mut restored, "the ordinary shares after the resolution", "A buffer returned later belongs to the shares that still exist", &[ix], &[&wallet("bob")], &after);
    let unpaid = restored.u(p.key, pol::UNPAID);
    s.rows.last_mut().unwrap().check(unpaid == paid, "the settled cohort keeps exactly its payment");

    s.group = "LP-SETTLE-STATE";
    let mut ending = world.clone();
    ending.wind_down(p);
    s.not_settled(&ending, p, "in wind-down", 1413, "the cohort waits for the resolution");
    ending.resolve(p, &[]);
    s.code(&ending, "ordinary shares before the cohort", ending.ix_redeem_resolved(p, "bob", 1, 0, 1), &[&wallet("bob")], 1415, "the cohort is settled first");
    s.settlement(&mut ending, p, "after the resolution", "The cohort shares in the returned buffer");

    // The buffer is returned only when nobody has open profit: here the trader does.
    let (mut winning, tess) = (World::with_cohort(), portfolio_of("tess"));
    winning.market_at(p, START * 11 / 10);
    winning.wind_down(p);
    winning.resolve(p, &[tess, p.portfolio]);
    let open = winning.u(p.market, mkt::TOTAL_PROFIT);
    s.not_settled(&winning, p, "after the resolution, before the last claim", 1412, "the market still owes somebody a profit");
    s.rows.last_mut().unwrap().check(open > 0, "the trader's profit is open");
    winning.claim(p, tess);
    s.settlement(&mut winning, p, "after the last claim", "Anyone settles the cohort once the market is swept");
}

impl Suite {
    /// Market and pool are refreshed in front of the settlement, by anyone.
    fn refreshed_settlement(&mut self, world: &World, p: &Pool, name: &str) {
        let mut ixs = vec![compute_limit(1_400_000), world.ix_crank(p)];
        if world.position(p, p.portfolio).is_some() { ixs.push(world.ix_refresh(p, p.portfolio)); }
        ixs.push(world.ix_settle_locked(p));
        let mut world = world.clone();
        let row = self.case(&mut world, name, "The settler refreshes the market on the way", &ixs, &[&opener()], Expect::Ok, "");
        let locked = world.u(p.key, pol::LOCKED);
        row.check(locked == 0, "the cohort is settled");
    }
}

/// 11.5, the two sequences around the last permitted slot: a cohort settled at the age limit has no part in
/// the buffer returned later, one that waits for the resolution has.
fn documented_difference(s: &mut Suite, mut settled: World, p: &Pool) {
    s.group = "SETTLE-DIFFERENCE";
    let at_once = settled.u(p.key, pol::UNPAID);
    settled.end_market(p);
    settled.must(&[settled.ix_settle_fees(p)], &[]);
    let kept = settled.u(p.portfolio, pfl::CAPITAL);
    let mut waited = World::with_free_cohort().since_update(p, SETTLE_AGE_SLOTS);
    waited.end_market(p);
    let later = s.settlement(&mut waited, p, "the cohort waits for the resolution", "Settled after the resolution, the cohort has its part of the returned buffer");
    let left = waited.u(p.portfolio, pfl::CAPITAL);
    let row = s.rows.last_mut().unwrap();
    row.check(at_once < later && kept > left && at_once + kept == later + left, &format!("settled at the age limit the cohort has {at_once} and the other shares {kept}; settled after the resolution {later} and {left}"));
}

/// The same two sequences with the balances of 11.5: a pool of 500 USDC, an unused buffer of 4 USDC, and
/// as many ordinary as locked shares.
fn exact_difference(s: &mut Suite, p: &Pool, world: &World) {
    s.group = "SETTLE-DIFFERENCE (constructed)";
    let mut world = world.clone();
    world.must(&[world.ix_settle_fees(p)], &[]);
    let capital = world.u(p.portfolio, pfl::CAPITAL);
    for (k, at) in [(p.portfolio, pfl::CAPITAL), (dex(), dexf::CAPITAL), (dex(), dexf::VAULT), (vault(), 64)] {
        let v = world.u(k, at) - capital + 500 * USDC;
        world.patch_u64(k, at, v);
    }
    let ordinary = world.u(world.share_mint(p), 36);
    world.patch_u64(p.key, pol::LOCKED, ordinary);
    let world = world.since_update(p, SETTLE_AGE_SLOTS);
    let start = (world.reference(p).e, world.u(p.market, mkt::BUFFER), world.u(p.key, pol::BUFFER_SEED));

    let mut settled = world.clone();
    let first = s.settlement(&mut settled, p, "250 USDC at the age limit", "The cohort leaves with half of the pool, before the buffer comes back");
    s.rows.last_mut().unwrap().check(start == (500 * USDC, 4 * USDC, 4 * USDC) && first == 250 * USDC, "half of 500 USDC, beside a buffer of 4 USDC");
    settled.end_market(p);
    s.settles_fees(&mut settled, p, "254 USDC for the ordinary shares", "The returned buffer belongs to the shares that still exist");
    let kept = settled.u(p.portfolio, pfl::CAPITAL);
    s.rows.last_mut().unwrap().check(kept == 254 * USDC, "250 USDC and the whole buffer");
    let mut waited = world;
    waited.end_market(p);
    let later = s.settlement(&mut waited, p, "252 USDC after the resolution", "The cohort waited and has half of the returned buffer");
    let left = waited.u(p.portfolio, pfl::CAPITAL);
    s.rows.last_mut().unwrap().check((later, left) == (252 * USDC, 252 * USDC), "252 USDC each");
}

/// LP-RESERVE and LP-CLOSE: a reserved lot belongs to its request.
fn reservation_cases(s: &mut Suite, p: &Pool, world: &World) {
    let bob = wallet("bob");
    let world = world.clone();
    let half = world.balance_of(p, "bob") / 2;
    s.group = "LP-RESERVE";
    // A nonce of zero, and one that would pass for a share number.
    let [(request, world, end), _] = [(0, ""), (1, ", nonce one")].map(|(nonce, of)| {
        let mut asked = world.clone();
        let request = asked.redeems(p, &Redemption { nonce, lot: 3, ..redemption("bob", half) });
        let world = asked.clone().executable(p);
        s.code(&world, &format!("a reserved lot of the current epoch{of}"), world.ix_collect_locked(p, "bob", 0, 3), &[&bob], 1439, "the lot is judged before the epoch end");
        let mut end = world.clone();
        end.settles(p);
        s.code(&end, &format!("a reserved lot of a settled epoch{of}"), end.ix_collect_locked(p, "bob", 0, 3), &[&bob], 1439, "the lot records no shares yet");
        s.execution(&mut world.clone(), p, request, &format!("the request still executes after the attempts{of}"), "The reservation is untouched");
        let outcome = s.execution(&mut end.clone().executable(p), p, request, &format!("the request still executes after the epoch was settled{of}"), "The reservation is untouched");
        s.shows(outcome, is_paid);
        // An owner may cancel while no round qualifies, and in a market that is not Active.
        let old = asked.aged(request, RETURN_AFTER_SLOTS);
        s.code(&old, &format!("a reserved lot of a request that may be cancelled{of}"), old.ix_collect_locked(p, "bob", 0, 3), &[&bob], 1439, "the lot is judged before the epoch end");
        s.cancelled(&old, p, &bob, request, None, &format!("the request still cancels after the attempt{of}"), "Shares and the lamports of request and lot go back");
        let mut winding = end.clone();
        winding.wind_down(p);
        s.cancelled(&winding, p, &bob, request, None, &format!("the request still cancels after the epoch was settled{of}"), "Shares and the lamports of request and lot go back");
        (request, world, end)
    });

    // Two holders reserve lots of the same number for requests of the same nonce.
    let mut two = World::graduated();
    let [own, other] = ["bob", "carol"].map(|user| two.redeems(p, &redemption(user, 1_000_000)));
    let two = two.executable(p);
    let foreign = two.reserved(p, other).unwrap();
    let mut execute = two.ix_execute(p, keeper().pubkey(), own);
    execute.accounts[20].pubkey = foreign;
    s.code(&two, "an execution with the reserved lot of another holder", execute, &[], 1439, "a lot serves the request it was reserved for");
    let mut ended = two.clone();
    ended.wind_down(p);
    let mut cancel = ended.ix_cancel(p, at("bob"), own, None);
    cancel.accounts[11].pubkey = foreign;
    s.code(&ended, "a cancellation with the reserved lot of another holder", cancel, &[&bob], 1439, "a lot serves the request it was reserved for");

    s.group = "LP-CLOSE";
    let mut closing = world.clone();
    let lot = closing.reserved(p, request).unwrap();
    let ixs = [closing.ix_execute(p, keeper().pubkey(), request), ix_lamports(request, 5_000_000), ix_lamports(lot, 5_000_000)];
    let row = s.case(&mut closing, "lamports sent to a closed request and lot in the same transaction", "A closed record does not come back to life", &ixs, &[&opener()], Expect::Ok, "");
    let gone = [request, lot].iter().all(|k| closing.data(*k).is_empty() && closing.sim.get_account(k).is_none_or(|a| a.owner == SYSTEM));
    row.check(gone, "both addresses hold lamports only and belong to the System program");
}

fn settlement_order(s: &mut Suite, p: &Pool, free: &World) {
    // Evidence, positions and mark need a pool with a position that can still pay: a small one.
    // Late enough that a market can be 9,001 slots old; the cohort is worth more than the fees of the trade.
    let mut world = free.at_slot(free.now().0 + 10_000);
    world.market_at(p, START);
    world.trade(p, "tess", true, 20_000);
    world.patch_u64(p.key, pol::LOCKED, 10_000_000);
    let ix = world.ix_settle_locked(p);
    let (pool, portfolio, end) = (p.key, p.portfolio, p.epoch_end(0));
    let mut faults = prefix(&ix, 1, &[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16]);
    faults.push(copied(1449, "another address for the epoch end", 15).on("end"));
    faults.push(fault(1449, "an epoch end that exists", occupied(end)).on("end"));
    faults.push(fault(1441, "nothing locked", move |world, _| world.patch_u64(pool, pol::LOCKED, 0)));
    // The rows after the state of the market are written for an Active one.
    faults.push(clock_fault(1470));
    let slot = world.now().0;
    faults.push(wrote(1413, "a market updated 9,001 slots ago", p.market, mkt::LAST_ORACLE, (slot - STALE_SLOTS).to_le_bytes().to_vec()).on("update"));
    faults.push(wrote(1471, "a market updated one slot too long ago", p.market, mkt::LAST_ORACLE, (slot - SETTLE_AGE_SLOTS - 1).to_le_bytes().to_vec()).on("update"));
    faults.extend(evidence_faults(&world, p, 1433));
    faults.extend(position_faults(&world, p));
    faults.push(mark_fault(&world, p));
    faults.extend(fee_faults(p));
    let at_profit = world.position(p, p.portfolio).unwrap().offset + 64;
    faults.push(wrote(1442, "pending profit for the cohort", portfolio, at_profit, 1_000_000_000_000u64.to_le_bytes().to_vec()));
    faults.push(fault(1443, "nothing may leave the pool", move |world, _| {
        let all = world.u(portfolio, pfl::CAPITAL);
        world.patch_u64(portfolio, pfl::CAPITAL, 0);
        world.patch_u64(portfolio, pfl::LOCKED, world.u(portfolio, pfl::LOCKED) + all);
    }));
    faults.push(fault(1448, "the unpaid counter at its end", move |world, _| world.patch_u64(pool, pol::UNPAID, MAX)));
    faults.push(fault(1416, "no lamports for the epoch end", |_, ix| put(&mut ix.data, 1, &[0; 8])));
    s.order(&world, &ix, &[&opener()], faults);
}

fn collection_order(s: &mut Suite, p: &Pool, settled: &World) {
    let ix = settled.ix_collect_locked(p, "carol", 0, 7);
    let (lot, end) = (ix.accounts[2].pubkey, ix.accounts[3].pubkey);
    let mut faults = prefix(&ix, 1, &[4, 6, 7]);
    faults.push(fault(1439, "a lot of another program", move |world, _| world.patch(lot, |a| a.owner = third_party())));
    faults.push(wrote(1439, "a lot with another magic", lot, 0, b"X".to_vec()));
    faults.push(wrote(1439, "a reserved lot", lot, 96, vec![0; 8]));
    faults.push(wrote(1439, "a lot of another pool", lot, 24, vec![1, 2]));
    faults.push(wrote(1439, "a lot of another holder", lot, 56, vec![1, 2]));
    faults.push(wrote(1439, "a lot of another number", lot, 12, vec![9]));
    faults.push(copied(1439, "a lot at another address", 2));
    faults.push(wrote(1440, "a used lot", lot, 9, vec![1]));
    faults.push(wrote(1428, "a frozen destination", quote_of("carol"), 108, vec![2]));
    faults.push(copied(1449, "another address for the epoch end", 3).on("end"));
    faults.push(wrote(1449, "an epoch end of another epoch", end, 8, vec![9]).on("end"));
    faults.push(wrote(1449, "an epoch end with another magic", end, 0, b"X".to_vec()).on("end"));
    faults.push(fault(1439, "a lot beyond the end of its epoch", move |world, _| world.patch_u64(lot, 88, world.u(end, 16))));
    faults.push(wrote(1448, "an unpaid counter below the lot", p.key, pol::UNPAID, vec![0; 8]));
    s.order(settled, &ix, &[&wallet("carol")], faults);
}
