// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A settlement and a pending redemption (sections 11.2 and 11.5): settling a cohort, by anyone and as
// often as they like, returns no pending redemption. The locked part joins the cohort that is open when
// the request is executed. The checks read words and balances and use no outcome of the reference.

/// Words of LotV1.
const LOT_EPOCH: usize = 16;
const LOT_START: usize = 88;
const LOT_LOCK: usize = 96;

/// Lock epoch, start and locked shares of a lot; zeros when there is no account.
fn lot_words(world: &World, lot: Address) -> [u64; 3] {
    if world.data(lot).len() != 104 { return [0; 3]; }
    [LOT_EPOCH, LOT_START, LOT_LOCK].map(|at| world.u(lot, at))
}

impl World {
    /// Shares worth `amount` of the pool now.
    fn shares_worth(&self, p: &Pool, amount: u64) -> u64 {
        let v = self.reference(p);
        floor(&[amount, v.total()], &[v.e]).small().unwrap()
    }
    /// A request of `user` with lot `number`, and the address of the lot it reserved.
    fn asks(&mut self, p: &Pool, user: &'static str, shares: u64, number: u32, nonce: u32) -> (Address, Address) {
        let request = self.redeems(p, &Redemption { lot: number, nonce, ..redemption(user, shares) });
        (request, self.reserved(p, request).expect("a reserved lot"))
    }
    /// The request is executed at a newer round; returns the address of its lot.
    fn locked_by(&mut self, p: &Pool, user: &'static str, shares: u64, number: u32, nonce: u32) -> Address {
        let (request, lot) = self.asks(p, user, shares, number, nonce);
        *self = self.clone().executable(p);
        self.executes(p, request);
        assert!(lot_words(self, lot)[2] > 0, "{user} holds a lot");
        lot
    }
}

/// `carol`'s redemption is executed by `ixs` and pays him; the rest is locked in `epoch` from `start`.
#[allow(clippy::too_many_arguments)]
fn paid_and_locked(s: &mut Suite, world: &mut World, request: Address, lot: Address, epoch: u64, ixs: &[Instruction], name: &str, proves: &str) {
    let (before, asked) = (world.tokens(quote_of("carol")), world.u(request, req::AMOUNT));
    // The settler signs; an execution alone needs no signer besides the fee payer.
    let opener = opener();
    let settles = ixs.iter().any(|ix| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == opener.pubkey()));
    let signers: &[&Keypair] = if settles { &[&opener] } else { &[] };
    let row = s.case(world, name, proves, ixs, signers, Expect::Ok, "");
    let paid = world.tokens(quote_of("carol")) - before;
    let [at, start, lock] = lot_words(world, lot);
    row.check(paid > 0, &format!("the holder is paid {paid}"));
    row.check(lock >= 1 && lock < asked, &format!("{lock} of {asked} shares are locked"));
    row.check(at == epoch && start == 0, &format!("the lot records epoch {at} and start {start}"));
    row.check(world.data(request).is_empty(), "the request is closed");
}

fn returned_cases(s: &mut Suite) {
    let p = pool_a();
    grief_cases(s, &p);
    same_slot_cases(s, &p);
    cohort_cases(s, &p);
    cohort_collection(s, &p);
    number_cases(s, &p);
    lot_state_cases(s, &p);
}

/// LP-EPOCH-GRIEF: a dust position, one locked share, and a settlement in front of every execution.
fn grief_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-EPOCH-GRIEF";
    let mut world = World::with_long(20_000);
    world.locked_by(p, "alice", 1, 1, 101);
    let half = world.shares_worth(p, 50 * USDC);
    let (request, lot) = world.asks(p, "carol", half, 7, 1);
    world.settles(p);
    let mut once = world.clone().executable(p);
    let ix = once.ix_execute(p, keeper().pubkey(), request);
    paid_and_locked(s, &mut once, request, lot, 1, &[ix], "one dust share is settled while a redemption waits", "The redemption is paid and its locked part joins the next cohort");
    // Three more dust cohorts of the same attacker.
    for number in 2..=4 {
        world.locked_by(p, "alice", 1, number, 100 + number);
        world.settles(p);
    }
    let mut world = world.executable(p);
    let ix = world.ix_execute(p, keeper().pubkey(), request);
    paid_and_locked(s, &mut world, request, lot, 4, &[ix], "four dust cohorts are settled while a redemption waits",
        "Repeated settlements change nothing for a pending request");
}

/// The settlement in the slot of the request, and in the slot of the execution before it.
fn same_slot_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-EPOCH-GRIEF";
    let mut world = World::with_long(20_000);
    world.locked_by(p, "alice", 1, 1, 101);
    let half = world.shares_worth(p, 50 * USDC);
    let ixs = [world.ix_request_redeem(p, &redemption("carol", half)), world.ix_settle_locked(p)];
    let carol = wallet("carol");
    s.case(&mut world, "a request and a settlement in one transaction", "Both succeed", &ixs, &[&carol, &opener()], Expect::Ok, "");
    let request = p.request(at("carol"), 1).0;
    let lot = world.reserved(p, request).expect("a reserved lot");
    let mut world = world.executable(p);
    let ix = world.ix_execute(p, keeper().pubkey(), request);
    paid_and_locked(s, &mut world, request, lot, 1, &[ix], "the execution after a settlement in the slot of its request", "The locked part joins the next cohort");

    let mut world = World::with_long(20_000);
    world.locked_by(p, "alice", 1, 1, 101);
    let half = world.shares_worth(p, 50 * USDC);
    let (request, lot) = world.asks(p, "carol", half, 7, 1);
    let mut world = world.executable(p);
    let ixs = [compute_limit(1_400_000), world.ix_settle_locked(p), world.ix_execute(p, keeper().pubkey(), request)];
    paid_and_locked(s, &mut world, request, lot, 1, &ixs, "a settlement in front of the execution in one transaction", "The order inside a transaction returns nothing");
}

/// Ranges of cohorts: an honest settlement and two executions in one slot.
fn cohort_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-EPOCH-COHORT";
    let mut world = World::with_long(20_000);
    let bob = world.balance_of(p, "bob") / 4;
    let bobs = world.locked_by(p, "bob", bob, 3, 103);
    let half = world.shares_worth(p, 50 * USDC);
    let (request, lot) = world.asks(p, "carol", half, 7, 1);
    let cohort = lot_words(&world, bobs)[2];
    world.settles(p);
    let end = world.data(p.epoch_end(0));
    let mut after = world.executable(p);
    let ix = after.ix_execute(p, keeper().pubkey(), request);
    paid_and_locked(s, &mut after, request, lot, 1, &[ix], "a keeper settles a cohort between a request and its execution", "The new lot starts the next cohort at zero");
    let kept = after.data(p.epoch_end(0)) == end && u64_at(&end, 16) == cohort;
    s.rows.last_mut().unwrap().check(kept, "the settled cohort keeps its shares and its payment");

    // Two executions in one slot, without and with a settlement between them.
    let mut world = World::with_long(20_000);
    let quarter = world.balance_of(p, "bob") / 4;
    let (first, firsts) = world.asks(p, "bob", quarter, 3, 103);
    let half = world.shares_worth(p, 50 * USDC);
    let (second, seconds) = world.asks(p, "carol", half, 7, 1);
    let mut world = world.executable(p);
    let [a, b] = [first, second].map(|request| world.ix_execute(p, keeper().pubkey(), request));
    let mut both = world.clone();
    let ixs = [compute_limit(1_400_000), a.clone(), b.clone()];
    let row = s.case(&mut both, "two executions in one transaction", "Their ranges follow each other", &ixs, &[], Expect::Ok, "");
    let (x, y) = (lot_words(&both, firsts), lot_words(&both, seconds));
    row.check(x[1] == 0 && y[1] == x[2] && x[2] > 0 && y[2] > 0 && both.u(p.key, pol::LOCKED) == x[2] + y[2], "the second range starts where the first ends");
    let ixs = [compute_limit(1_400_000), a, world.ix_settle_locked(p), b];
    paid_and_locked(s, &mut world, second, seconds, 1, &ixs, "a settlement between two executions in one transaction", "The second range starts the next cohort");
    let stayed = lot_words(&world, firsts)[..2] == [0, 0];
    s.rows.last_mut().unwrap().check(stayed, "the first lot stays in the settled cohort");
}

/// Three lots of one cohort, one of them worth nothing, collected in reverse order.
fn cohort_collection(s: &mut Suite, p: &Pool) {
    s.group = "LP-EPOCH-COHORT";
    let mut world = World::with_long(20_000);
    let lots = [("alice", 1, 101, 1), ("bob", 3, 103, world.balance_of(p, "bob") / 4 + 1), ("carol", 7, 1, world.balance_of(p, "carol") / 4 + 1)];
    for (user, number, nonce, shares) in lots {
        world.locked_by(p, user, shares, number, nonce);
    }
    world.settles(p);
    let payment = u64_at(&world.data(p.epoch_end(0)), 24);
    let mut parts = vec![];
    for (user, number, _, _) in lots.into_iter().rev() {
        let before = world.tokens(quote_of(user));
        let ix = world.ix_collect_locked(p, user, 0, number);
        let name = format!("{user} collects in reverse order");
        s.case(&mut world, &name, "Each lot is paid its range", &[ix], &[&wallet(user)], Expect::Ok, "");
        parts.push(world.tokens(quote_of(user)) - before);
    }
    let unpaid = world.u(p.key, pol::UNPAID);
    let complete = parts.iter().sum::<u64>() == payment && unpaid == 0 && parts[2] == 0;
    s.rows.last_mut().unwrap().check(complete, &format!("the parts {parts:?} add up to {payment}, one of them is zero"));
}

/// A lot number is in use as long as its lot exists, in every epoch.
fn number_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-EPOCH-NUMBER";
    let carol = wallet("carol");
    let mut world = World::with_long(20_000);
    let shares = world.balance_of(p, "carol") / 8;
    let first = world.locked_by(p, "carol", shares, 1, 11);
    world.settles(p);
    let mut world = world.executable(p);
    let ix = world.ix_request_redeem(p, &Redemption { lot: 1, nonce: 12, ..redemption("carol", shares) });
    s.code(&world, "the number of an uncollected lot in a later epoch", ix, &[&carol], 1436, "the lot exists");
    let second = world.locked_by(p, "carol", shares, 2, 12);
    let epochs = [first, second].map(|lot| lot_words(&world, lot)[0]);
    s.code(&world, "the number of the second lot", world.ix_request_redeem(p, &Redemption { lot: 2, nonce: 14, ..redemption("carol", shares) }), &[&carol], 1436, "the lot exists");
    s.rows.last_mut().unwrap().check(epochs == [0, 1], "one holder has lots of two epochs");
    world.settles(p);

    let mut stale = world.ix_collect_locked(p, "carol", 0, 1);
    stale.accounts[3].pubkey = p.epoch_end(1);
    s.code(&world, "a lot against the end of a later epoch", stale, &[&carol], 1449, "the lot names its epoch");
    let mut stale = world.ix_collect_locked(p, "carol", 1, 2);
    stale.accounts[3].pubkey = p.epoch_end(0);
    s.code(&world, "a lot against the end of an earlier epoch", stale, &[&carol], 1449, "the lot names its epoch");

    let ix = world.ix_collect_locked(p, "carol", 0, 1);
    s.case(&mut world, "the lot of the first epoch is collected", "Each lot is paid from its own epoch end", &[ix.clone()], &[&carol], Expect::Ok, "");
    s.code(&world, "the lot of the first epoch is collected again", ix, &[&carol], 1439, "the lot is closed");
    let mut reuse = world.clone().executable(p);
    let (_, again) = reuse.asks(p, "carol", shares, 1, 13);
    let ix = reuse.ix_collect_locked(p, "carol", 0, 1);
    s.code(&reuse, "a reservation at the address of a collected lot", ix, &[&carol], 1439, "a reservation records no shares");
    s.rows.last_mut().unwrap().check(again == first, "the same number gives the same address again");
    let ix = world.ix_collect_locked(p, "carol", 1, 2);
    s.case(&mut world, "the lot of the second epoch is collected", "Each lot is paid from its own epoch end", &[ix], &[&carol], Expect::Ok, "");
    let unpaid = world.u(p.key, pol::UNPAID);
    s.rows.last_mut().unwrap().check(unpaid == 0, "nothing is owed");
}

/// What else can happen to a lot around a settlement.
fn lot_state_cases(s: &mut Suite, p: &Pool) {
    s.group = "LP-EPOCH-LOT";
    let carol = wallet("carol");
    let mut world = World::with_long(20_000);
    world.locked_by(p, "alice", 1, 1, 101);
    let half = world.balance_of(p, "carol") / 2;
    let (request, _) = world.asks(p, "carol", half, 7, 1);
    let mut settled = world.clone();
    settled.settles(p);
    let cancel = settled.aged(request, RETURN_AFTER_SLOTS);
    s.cancelled(&cancel, p, &carol, request, None, "the owner cancels after a settlement", "All shares come back and the lot closes to the owner");

    let mut ended = world.clone();
    ended.wind_down(p);
    ended.resolve(p, &[portfolio_of("tess"), p.portfolio]);
    ended.settles(p);
    s.execution(&mut ended, p, request, "a pending redemption after the resolution and the cohort", "The shares come back and the reserved lot closes");
    let ix = ended.ix_collect_locked(p, "alice", 0, 1);
    s.case(&mut ended, "the settled lot after the resolution", "The cohort is collected", &[ix], &[&wallet("alice")], Expect::Ok, "");

    // The destination cannot take the payment: the request stays as a receipt and the lot holds its shares.
    let mut frozen = world.clone().executable(p);
    frozen.patch(quote_of("carol"), |a| a.data[108] = 2);
    let lot = frozen.reserved(p, request).expect("a reserved lot");
    let ix = frozen.ix_execute(p, keeper().pubkey(), request);
    let row = s.case(&mut frozen, "a receipt beside a locked part", "The payment is owed and the rest is locked", &[ix], &[], Expect::Ok, "");
    let owed = frozen.u(request, req::OWED_QUOTE);
    let lock = lot_words(&frozen, lot)[2];
    row.check(owed > 0 && lock > 0, &format!("{owed} is owed and {lock} shares are locked"));

    // The last lock epoch: a redemption still executes, and its cohort is never settled.
    let mut last = world.clone();
    last.patch_u64(p.key, pol::EPOCH, MAX - 1);
    last.settles(p);
    let lot = last.reserved(p, request);
    let mut last = last.executable(p);
    let ix = last.ix_execute(p, keeper().pubkey(), request);
    paid_and_locked(s, &mut last, request, lot.unwrap_or_default(), MAX, &[ix], "a redemption in the last lock epoch", "The last epoch takes locked shares");
    let ix = last.ix_settle_locked(p);
    s.code(&last, "the cohort of the last lock epoch", ix, &[&opener()], 1448, "there is no next epoch");
}
