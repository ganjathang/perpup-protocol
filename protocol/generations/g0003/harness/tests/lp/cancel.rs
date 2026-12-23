// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// CancelLpRequest: the table of section 11.3 with the outage and the expiry, both tests for a
// qualifying round, and the destination of the asset.

/// Outside any movement allowance from `START`, and still inside the reference band of 3.1.
const HIGH: u64 = START * 19 / 10;

impl World {
    /// The same world at `slot`, at 400 ms per slot, without any new round.
    fn at_slot(&self, slot: u64) -> Self {
        let mut world = self.clone();
        let (from, now) = world.now();
        world.clock(slot, now + seconds_of(slot - from) as i64);
        world
    }
    /// `age` slots after the request, without any new round.
    fn aged(&self, request: Address, age: u64) -> Self { self.at_slot(self.u(request, req::SLOT) + age) }
    /// `age` slots after the request, with a round ten slots before.
    fn kept(&self, p: &Pool, request: Address, age: u64) -> Self {
        let mut world = self.aged(request, age - 10);
        world.accept_round(p, START);
        world.must(&[ix_publish(p.site.mint, p.unit)], &[]);
        world.aged(request, age)
    }
    /// A round at nearly twice the price arrives; it is held back and arms the movement limit.
    fn arm(&mut self, p: &Pool) {
        let round = Round { unit: p.unit, ..self.round(p.site.mint, p.unit, HIGH) };
        self.deliver(&round);
        assert_eq!(self.data(p.reference())[13], 1, "the limit is armed");
    }
}

impl Suite {
    /// A cancellation that succeeds; the owner names `to`, anyone else the recorded account.
    fn cancelled(&mut self, world: &World, p: &Pool, caller: &Keypair, request: Address, to: Option<Address>, name: &str, proves: &str) {
        let mut world = world.clone();
        let mut after = After::new(&world, p);
        after.returned(request, to);
        let ix = world.ix_cancel(p, caller.pubkey(), request, to);
        let (row, code) = world.cancel_row(p, caller, request);
        self.leaves(&mut world, name, proves, &[ix], &[caller], &after);
        self.landed(&row, code == 0);
    }
    fn not_cancelled(&mut self, world: &World, p: &Pool, caller: &Keypair, request: Address, name: &str, code: u32, why: &str) {
        let (row, by_table) = world.cancel_row(p, caller, request);
        self.code(world, name, world.ix_cancel(p, caller.pubkey(), request, None), &[caller], code, why);
        // An unusable destination is judged after the table has let the cancellation pass.
        self.landed(&row, by_table == if code == 1428 { 0 } else { code });
    }
    fn not_executed(&mut self, world: &World, p: &Pool, request: Address, name: &str, code: u32, why: &str) {
        let (row, result) = world.execute_row(p, request);
        self.code(world, name, world.ix_execute(p, keeper().pubkey(), request), &[], code, why);
        self.landed(&row, result == code.to_string());
    }
}

fn cancellation_cases(s: &mut Suite) {
    let p = pool_a();
    let mut world = World::graduated();
    world.next_round(&p, START);
    let requests = [("a deposit", world.deposits(&p, &deposit("bob", 9 * USDC))), ("a redemption", world.redeems(&p, &redemption("bob", 1_000_000))),
                    ("a redemption without a lot", world.redeems(&p, &Redemption { flags: NO_LOCK, nonce: 2, ..redemption("bob", 500_000) }))];
    let request = requests[0].1;
    window_cases(s, &p, &world, &requests);
    armed_cases(s, &p, &world, request);
    let mut newer = world.clone();
    newer.next_round(&p, START);
    qualified_cases(s, &p, &newer, &requests);
    outage_cases(s, &p, &newer, &requests);
    expiry_cases(s, &p, &newer, &world, &requests);
    reference_cases(s, &p, &world, request);
    destination_cases(s, &p, &world, request, requests[1].1);
    cancellation_order(s, &p, &world, requests[1].1);
    inactive_execution(s, &p, &world, request);
    s.every_row_is_reached("C", 7);
    s.every_row_is_reached("E", 5);
}

/// Row E1 beside the others; LP-NOT-ACTIVE has the rest.
fn inactive_execution(s: &mut Suite, p: &Pool, world: &World, request: Address) {
    s.group = "LP-TABLE";
    let mut ended = world.clone();
    ended.wind_down(p);
    s.returns(&ended, p, request, "an execution in wind-down");
}

type Requests = [(&'static str, Address); 3];

fn window_cases(s: &mut Suite, p: &Pool, world: &World, requests: &Requests) {
    s.group = "LP-CANCEL-WINDOWS";
    let (bob, other) = (wallet("bob"), stranger());
    for (name, request) in *requests {
        for age in [0, CANCEL_AFTER_SLOTS - 1] {
            for (who, by) in [("the owner", &bob), ("a stranger", &other)] {
                s.not_cancelled(&world.aged(request, age), p, by, request, &format!("{name}: {who} at age {age}"), 1434, "a request stands for at least the minimum time");
            }
        }
        for age in [CANCEL_AFTER_SLOTS, RETURN_AFTER_SLOTS - 1] {
            let world = world.aged(request, age);
            s.cancelled(&world, p, &bob, request, None, &format!("{name}: the owner at age {age}"), "Without a newer price the owner may take the asset back");
            s.not_cancelled(&world, p, &other, request, &format!("{name}: a stranger at age {age}"), 1437, "only the owner may cancel this early");
        }
        for age in [RETURN_AFTER_SLOTS, EXPIRY] {
            for (who, by) in [("the owner", &bob), ("a stranger", &other)] {
                s.cancelled(&world.aged(request, age), p, by, request, None, &format!("{name}: {who} at age {age}"), "From the return limit on anyone returns the asset to its owner");
            }
        }
    }
}

fn armed_cases(s: &mut Suite, p: &Pool, world: &World, request: Address) {
    s.group = "LP-CANCEL-ARMED";
    let (bob, other) = (wallet("bob"), stranger());
    let mut armed = world.clone();
    armed.pass(4);
    armed.arm(p);
    for age in [CANCEL_AFTER_SLOTS, RETURN_AFTER_SLOTS - 1] {
        s.not_cancelled(&armed.aged(request, age), p, &bob, request, &format!("the owner at age {age} while the limit is armed"), 1438, "a large move is being reported");
    }
    for (who, by) in [("the owner", &bob), ("a stranger", &other)] {
        s.cancelled(&armed.aged(request, RETURN_AFTER_SLOTS), p, by, request, None, &format!("{who} at the return limit while the limit is armed"), "The armed limit does not hold a request for longer");
    }
    // The flag stays set after 1,200 seconds; the reader's notion of armed does not.
    let armed_at = armed.u(p.reference(), 136) as i64;
    let mut late = armed.clone();
    late.clock(world.u(request, req::SLOT) + 1_000, armed_at + 1_199);
    s.not_cancelled(&late, p, &bob, request, "one second before the arming lapses", 1438, "an arming holds for 1,200 seconds");
    late.clock(world.u(request, req::SLOT) + 1_000, armed_at + 1_200);
    s.cancelled(&late, p, &bob, request, None, "the arming has lapsed", "A flag that has run out no longer blocks the owner");
}

/// While rounds continue a request with a qualifying round ends by execution or with the market.
fn qualified_cases(s: &mut Suite, p: &Pool, newer: &World, requests: &Requests) {
    s.group = "LP-CANCEL-QUALIFIED";
    let (bob, other, request) = (wallet("bob"), stranger(), requests[0].1);
    for age in [CANCEL_AFTER_SLOTS, OUTAGE_AFTER_SLOTS, 9_000, EXPIRY - 1] {
        let world = newer.kept(p, request, age);
        for (who, by) in [("the owner", &bob), ("a stranger", &other)] {
            s.not_cancelled(&world, p, by, request, &format!("{who} at age {age} while rounds continue"), 1435, "a request that could be executed cannot be taken back");
        }
    }
    let mut ended = newer.kept(p, request, 9_000);
    ended.wind_down(p);
    for (name, request) in *requests {
        s.cancelled(&ended, p, &bob, request, None, &format!("{name}: the owner in wind-down"), "A market that is not Active ends the wait at once");
        s.not_cancelled(&ended, p, &other, request, &format!("{name}: a stranger in wind-down"), 1437, "anyone executes instead, which returns the asset");
    }
    ended.resolve(p, &[]);
    s.cancelled(&ended, p, &bob, requests[1].1, None, "the owner after resolution", "The same holds in a resolved market");
    s.not_cancelled(&ended.aged(requests[1].1, EXPIRY), p, &other, requests[1].1, "a stranger after resolution at the expiry", 1437, "the expiry changes nothing in a resolved market");
}

/// LP-OUTAGE: conditions 2, 3 and 4 at their boundaries, and what ends an outage or is none.
fn outage_cases(s: &mut Suite, p: &Pool, newer: &World, requests: &Requests) {
    s.group = "LP-OUTAGE";
    let (bob, other, request) = (wallet("bob"), stranger(), requests[0].1);
    let last = newer.u(p.reference(), 72);
    for (who, by) in [("the owner", &bob), ("a stranger", &other)] {
        s.not_cancelled(&newer.at_slot(last + OUTAGE_AFTER_SLOTS - 1), p, by, request, &format!("{who} one slot before an outage"), 1435, "publication counts as running");
    }
    let quiet = newer.at_slot(last + OUTAGE_AFTER_SLOTS);
    for (name, request) in *requests {
        s.cancelled(&quiet, p, &bob, request, None, &format!("{name}: the owner in an outage"), "In an outage the owner takes the asset back although a newer price exists");
        s.not_cancelled(&quiet, p, &other, request, &format!("{name}: a stranger in an outage"), 1437, "the outage opens the way for the owner alone");
        s.not_executed(&quiet, p, request, &format!("{name}: an execution in an outage"), 1433, "execution and cancellation are never open together");
    }

    // The earliest cancellation of a qualified request: accepted one slot after it, silent since.
    let mut early = World::graduated();
    early.next_round(p, START);
    let first = early.deposits(p, &deposit("bob", 9 * USDC));
    let (slot, now) = early.now();
    early.clock(slot + 1, now + 1);
    early.accept_round(p, START);
    s.not_cancelled(&early.aged(first, OUTAGE_AFTER_SLOTS), p, &bob, first, "the first round one slot after the request, age at the outage limit", 1435, "the reference is one slot too young");
    s.cancelled(&early.aged(first, OUTAGE_AFTER_SLOTS + 1), p, &bob, first, None, "the first round one slot after the request, age one slot beyond it", "The earliest slot in which a qualified request can end in an outage");

    // The same slot, in both orders around Aggregate.
    let same_slot = |what: &str, price: u64, s: &mut Suite| {
        let mut world = quiet.clone();
        let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, price) };
        world.observe(&round);
        let cancel = world.ix_cancel(p, bob.pubkey(), request, None);
        s.case(&mut world.clone(), &format!("{what} in this slot, before the cancellation"), "A round ends the outage at once", &[ix_aggregate(&round), cancel.clone()], &[&bob], Expect::Code(PROGRAM, 1435), "publication has resumed");
        s.case(&mut world, &format!("{what} in this slot, after the cancellation"), "The order inside the transaction decides", &[cancel, ix_aggregate(&round)], &[&bob], Expect::Ok, "");
    };
    same_slot("a round accepted", START, s);
    same_slot("a round taken in as candidate", HIGH, s);

    // The reference stands still while candidates are taken in.
    let mut moving = newer.at_slot(last + 1_000);
    moving.arm(p);
    let taken = moving.u(p.reference(), 204);
    s.not_cancelled(&moving.at_slot(last + OUTAGE_AFTER_SLOTS), p, &bob, request, "an outage of rounds with a candidate since then", 1435, "a large move is being reported");
    s.not_cancelled(&moving.at_slot(taken + OUTAGE_AFTER_SLOTS - 1), p, &bob, request, "one slot before an outage counted from the last candidate", 1435, "a large move was reported a moment ago");
    s.cancelled(&moving.at_slot(taken + OUTAGE_AFTER_SLOTS), p, &bob, request, None, "an outage counted from the last candidate", "Neither a round nor a candidate arrived");

    // Signed before the publisher stopped, delivered by somebody else while the records are valid.
    let mut signed = newer.at_slot(last + OUTAGE_AFTER_SLOTS - 100);
    let round = Round { unit: p.unit, ..signed.round(p.site.mint, p.unit, START) };
    signed.observe(&round);
    let mut late = signed.at_slot(last + OUTAGE_AFTER_SLOTS - 1);
    late.must(&[ix_aggregate(&round)], &[]);
    s.not_cancelled(&late.at_slot(last + OUTAGE_AFTER_SLOTS), p, &bob, request, "a round signed earlier, accepted one slot before the outage", 1435, "the outage counts from the last accepted round");
    s.not_cancelled(&late.at_slot(last + 2 * (OUTAGE_AFTER_SLOTS - 1)), p, &bob, request, "one slot before an outage counted from its acceptance", 1435, "the outage counts from the last accepted round");
    s.cancelled(&late.at_slot(last + 2 * OUTAGE_AFTER_SLOTS - 1), p, &bob, request, None, "an outage counted from its acceptance", "Signing and delivering are different hands");

    // States that are no outage.
    let mut frozen = newer.kept(p, request, OUTAGE_AFTER_SLOTS);
    frozen.freeze(quote_of("bob"));
    s.not_cancelled(&frozen, p, &bob, request, "an unusable destination while rounds continue", 1435, "an unusable destination is no outage");
    let mut behind = newer.aged(request, OUTAGE_AFTER_SLOTS);
    behind.accept_round(p, START);
    s.not_cancelled(&behind, p, &bob, request, "a price account behind the reference", 1435, "anyone can publish the round");

    // Condition 2 can fail alone only when a request is younger than the round that qualifies it.
    s.group = "LP-OUTAGE (constructed)";
    let mut young = newer.at_slot(last + 5_000);
    let late = young.deposits(p, &Deposit { nonce: 9, ..deposit("bob", USDC) });
    let (asked, asked_at) = (young.u(late, req::SLOT), young.u(late, req::TIME));
    young.patch_u64(p.price(), 125, asked + 1);
    young.patch_u64(p.price(), 93, asked_at + 1);
    s.not_cancelled(&young.aged(late, OUTAGE_AFTER_SLOTS - 1), p, &bob, late, "a request one slot too young in an outage", 1435, "the request itself has to be as old as the outage limit");
    s.cancelled(&young.aged(late, OUTAGE_AFTER_SLOTS), p, &bob, late, None, "a request just old enough in an outage", "Both ages count");
    let mut blank = quiet.clone();
    blank.patch(p.reference(), |a| a.data[9] = 0);
    s.not_cancelled(&blank, p, &bob, request, "a reference without history", 1435, "an outage is judged on a reference with history");
}

/// Counters of the shared delivery step, for a destination that cannot take its part.
fn delivery_faults(p: &Pool, owed: usize, pending: usize) -> Vec<Fault> {
    let k = p.key;
    vec![fault(1448, "the owed counter at its end", move |world, _| world.patch_u64(k, owed, MAX)), wrote(1448, "a pending counter below the request", k, pending, vec![0; 8])]
}

/// LP-EXPIRY: one slot before the expiry and at it, with and without a qualifying round and usable evidence.
fn expiry_cases(s: &mut Suite, p: &Pool, newer: &World, without: &World, requests: &Requests) {
    s.group = "LP-EXPIRY";
    let (bob, other, request) = (wallet("bob"), stranger(), requests[0].1);
    for (name, request) in *requests {
        let mut before = newer.kept(p, request, EXPIRY - 1);
        // A deposit needs a market that Core counts as fresh.
        before.crank(p);
        let outcome = s.execution(&mut before, p, request, &format!("{name}: executed one slot before the expiry"), "One slot before its expiry the request is still executed");
        s.shows(outcome, |o| o != LpOutcome::Returned);
        let expired = newer.kept(p, request, EXPIRY);
        s.returns(&expired, p, request, &format!("{name}: executed at the expiry with usable evidence"));
        s.returns(&newer.aged(request, EXPIRY), p, request, &format!("{name}: executed at the expiry with old evidence"));
        s.returns(&newer.kept(p, request, EXPIRY + 1), p, request, &format!("{name}: executed one slot after the expiry"));
        s.cancelled(&without.aged(request, EXPIRY + 1), p, &other, request, None, &format!("{name}: cancelled by a stranger one slot after the expiry without a newer round"), "Without a newer round anyone cancels, expired or not");
        s.not_executed(&without.aged(request, EXPIRY - 1), p, request, &format!("{name}: executed one slot before the expiry without a newer round"), 1432, "nothing can price the request");
        s.returns(&without.aged(request, EXPIRY), p, request, &format!("{name}: executed at the expiry without a newer round"));
        s.cancelled(&expired, p, &bob, request, None, &format!("{name}: cancelled by the owner at the expiry"), "The owner may name the destination instead");
        s.not_cancelled(&expired, p, &other, request, &format!("{name}: cancelled by a stranger at the expiry"), 1437, "a stranger executes, which returns the asset");
    }
    s.not_executed(&newer.aged(request, EXPIRY - 1), p, request, "executed one slot before the expiry with old evidence", 1433, "the request still waits for a price");
    let mut frozen = newer.kept(p, request, EXPIRY);
    frozen.freeze(quote_of("bob"));
    s.returns(&frozen, p, request, "an expired deposit, the quote account frozen");
    // The issuer can freeze the escrow itself: then nothing moves and nothing is recorded.
    let mut held = newer.kept(p, request, EXPIRY);
    held.freeze(p.deposit_escrow);
    let ix = held.ix_execute(p, keeper().pubkey(), request);
    s.refused(&held, "an expired deposit, the escrow frozen", ix, &[], ESCROW_FROZEN, "a failed transfer commits no counter, receipt or closure");
    let mut positioned = World::with_largest_long();
    let waiting = positioned.redeems(p, &redemption("bob", 1_000_000));
    s.returns(&positioned.kept(p, waiting, EXPIRY), p, waiting, "an expired redemption, the pool's position not current");

    s.group = "LP-EXPIRY (constructed)";
    let mut blank = newer.kept(p, request, EXPIRY);
    for k in [p.price(), p.reference()] { blank.patch(k, |a| a.data.fill(0xff)); }
    s.returns(&blank, p, request, "a price account and a reference without meaning");
}

impl Suite {
    /// An execution that only gives the asset back: no price, no pool value, no call to Core.
    fn returns(&mut self, world: &World, p: &Pool, request: Address, name: &str) {
        let outcome = self.execution(&mut world.clone(), p, request, name, "Whoever sends it, the asset goes back unchanged; no price is read and Core is not called");
        let row = self.rows.last_mut().unwrap();
        let quiet = row.out.calls.iter().all(|c| c == "Token");
        row.check(outcome == LpOutcome::Returned && quiet, "the asset is returned and only the Token program is called");
    }
}

fn reference_cases(s: &mut Suite, p: &Pool, world: &World, request: Address) {
    s.group = "LP-QUALREF";
    let bob = wallet("bob");
    let mut unpublished = world.clone();
    unpublished.pass(4);
    let round = Round { unit: p.unit, ..unpublished.round(p.site.mint, p.unit, START) };
    unpublished.observe(&round);
    s.cancelled(&unpublished.aged(request, CANCEL_AFTER_SLOTS), p, &bob, request, None, "the round is observed and not accepted", "An observation is not a price yet");
    unpublished.must(&[ix_aggregate(&round)], &[]);
    s.not_cancelled(&unpublished.aged(request, CANCEL_AFTER_SLOTS), p, &bob, request, "the round is accepted and not published", 1435, "the reference holds a price anyone could publish");
    s.not_executed(&unpublished.aged(request, CANCEL_AFTER_SLOTS), p, request, "executed while the round is accepted and not published", 1432, "an execution prices at the price account alone");
    let quiet = unpublished.at_slot(unpublished.u(p.reference(), 72) + OUTAGE_AFTER_SLOTS);
    s.not_executed(&quiet, p, request, "executed in an outage, the newer round never published", 1432, "the price account has no newer round");
    s.cancelled(&quiet, p, &bob, request, None, "cancelled in an outage, the newer round never published", "The reference alone qualifies the request");
    let mut published = unpublished.clone();
    published.must(&[ix_publish(p.site.mint, p.unit)], &[]);
    s.not_cancelled(&published.aged(request, CANCEL_AFTER_SLOTS), p, &bob, request, "the round is published", 1435, "the price account holds the price");
    // A round once published stays in the price account when the reference moves on.
    let mut replaced = published.clone();
    replaced.pass(4);
    replaced.accept_round(p, START);
    let moved_on = replaced.u(p.reference(), 72) > replaced.u(p.price(), 125);
    s.not_cancelled(&replaced.aged(request, CANCEL_AFTER_SLOTS), p, &bob, request, "the round is published and the reference has a newer one", 1435, "the price account still holds a newer price");
    s.rows.last_mut().unwrap().check(moved_on, "the reference is ahead of the price account");
    s.group = "LP-QUALREF (constructed)";
    let coarser = |world: &World| {
        let mut world = world.clone();
        world.patch(p.reference(), |a| a.data[10] = (p.unit + 1) as u8);
        world.aged(request, CANCEL_AFTER_SLOTS)
    };
    s.cancelled(&coarser(&unpublished), p, &bob, request, None, "a round the pool's unit cannot show", "A price that cannot be published does not count");
    s.not_cancelled(&coarser(&published), p, &bob, request, "published, then replaced by a round the pool's unit cannot show", 1435, "what was published still counts");
    s.not_cancelled(&coarser(&replaced), p, &bob, request, "published, then replaced twice, the last round not showable", 1435, "what was published still counts");
}

fn destination_cases(s: &mut Suite, p: &Pool, world: &World, request: Address, redeem: Address) {
    s.group = "LP-CANCEL-DESTINATION";
    let (bob, other) = (wallet("bob"), stranger());
    let old = world.aged(request, RETURN_AFTER_SLOTS);
    let spare = named("another quote account of bob");
    let mut two = old.clone();
    two.seed(spare, token_bytes(quote(), at("bob"), 0));
    s.cancelled(&two, p, &bob, request, Some(spare), "the owner names another account", "The owner chooses any own account that can receive");
    s.code(&two, "a stranger names another account of the owner", two.ix_cancel(p, other.pubkey(), request, Some(spare)), &[&other], 1420, "a stranger can only use the recorded account");
    let mut frozen = old.clone();
    frozen.freeze(quote_of("bob"));
    s.not_cancelled(&frozen, p, &bob, request, "the owner names a frozen account", 1428, "the owner has to name an account that can receive");
    s.cancelled(&frozen, p, &other, request, None, "a stranger, the recorded account frozen", "The amount stays in the escrow as a receipt");
    s.cancelled(&old, p, &keeper(), redeem, None, "a stranger who also pays the fee", "The caller needs no lamports in the instruction");
}

fn cancellation_order(s: &mut Suite, p: &Pool, world: &World, request: Address) {
    let world = world.aged(request, CANCEL_AFTER_SLOTS);
    let bob = wallet("bob");
    let lot = world.reserved(p, request).unwrap();
    let ix = world.ix_cancel(p, at("bob"), request, None);
    let (slot, now) = world.now();
    let (asked, asked_at) = (world.u(request, req::SLOT), world.u(request, req::TIME));
    let mut faults = prefix(&ix, 1, &[2, 3, 4, 10]);
    // The count is exact only after the request has been read, so one account more is judged there.
    faults[1] = fault(1411, "two accounts more", |_, ix| for i in 0..2 { ix.accounts.push(r(named(&format!("extra account {i}")))); }).on("count");
    faults.push(wrote(1420, "a request with another magic", request, 0, b"X".to_vec()));
    faults.push(wrote(1420, "a request that stores another pool", request, req::POOL, vec![1, 2]));
    faults.push(wrote(1425, "a request that is a receipt", request, req::STATE, vec![3]));
    faults.push(fault(1411, "no account for the lot", |_, ix| { ix.accounts.truncate(11); }).on("lot count removed"));
    faults.iter_mut().filter(|f| f.name == "position 11 read-only").for_each(|f| f.field = "removed");
    faults.push(copied(1420, "another owner", 6));
    faults.push(copied(1405, "another escrow", 7));
    faults.push(copied(1405, "another mint", 9));
    faults.extend(lot_faults(lot, 11).into_iter().map(|f| f.on("lot")));
    faults.push(clock_fault(1470));
    faults.push(wrote(1405, "a price account of another kind", p.price(), 0, b"X".to_vec()));
    faults.push(wrote(1405, "a mint reference of another kind", p.reference(), 0, b"X".to_vec()));
    faults.push(wrote(1405, "a mint reference that stores another mint", p.reference(), 16, vec![1, 2]));
    let price = p.price();
    faults.push(fault(1435, "a newer price", move |world, _| { world.patch_u64(price, 125, asked + 1); world.patch_u64(price, 93, asked_at + 1); }));
    faults.push(fault(1434, "one slot too early", move |world, _| { let now = world.now().1; world.clock(slot - 1, now); }).on("time"));
    faults.push(fault(1437, "another caller", |_, ix| ix.accounts[0].pubkey = stranger().pubkey()));
    let reference = p.reference();
    faults.push(fault(1438, "the limit armed", move |world, _| world.patch(reference, |a| { a.data[13] = 1; put(&mut a.data, 136, &now.to_le_bytes()); })));
    faults.push(wrote(1428, "a frozen destination", world.shares(p, "bob"), 108, vec![2]));
    faults.push(wrote(1448, "a pending counter below the request", p.key, pol::PENDING_REDEEM, vec![0; 8]));
    s.order(&world, &ix, &[&bob, &stranger()], faults);

    // The new liability is judged before the one that ends, for any caller but the owner.
    let mut frozen = world.aged(request, RETURN_AFTER_SLOTS);
    frozen.patch(world.shares(p, "bob"), |a| a.data[108] = 2);
    let ix = frozen.ix_cancel(p, stranger().pubkey(), request, None);
    s.order_of("Wrapper.CancelLpRequest into a receipt", &frozen, &ix, &[&stranger()], delivery_faults(p, pol::OWED_SHARES, pol::PENDING_REDEEM));
}
