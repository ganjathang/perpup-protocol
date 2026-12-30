// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A redemption in full or nothing: while not all of it is free, the request stays for everybody but its holder.

const ERR_NOT_FREE: u32 = 1473;

impl World {
    /// Alice holds every share; Tom trades against the pool.
    fn one_holder() -> (Self, Pool) {
        let (mut world, p) = World::graduated();
        for user in ["bob", "carol"] {
            let ix = ix_token_transfer(user, world.shares(&p, user), world.shares(&p, "alice"), world.held(&p, user));
            world.must(&[ix], &[&wallet(user)]);
        }
        world.trader("tom", 1_000 * USDC);
        (world, p)
    }
    /// What a request leaves behind when nothing has happened.
    fn left_behind(&self, p: &Pool, request: Address) -> (Vec<u8>, u64, u64, u64) {
        (self.data(request), self.tokens(p.share_escrow), self.tokens(quote_of("alice")), self.held(p, "alice"))
    }
}

/// Tom opens, executes Alice's request and closes again, in one transaction, for requests of every size.
#[test]
fn a_position_opened_around_an_execution_does_not_end_a_request_in_full() {
    let (world, p) = World::one_holder();
    let held = world.held(&p, "alice");
    let (mut refused, mut paid) = (0, 0);
    for percent in [30, 50, 55, 60, 70, 80, 90, 100] {
        let mut world = world.clone();
        let request = world.requests_redemption(&p, &Redemption { flags: 0, ..redemption("alice", held / 100 * percent) });
        world.priced_round(&p);
        let before = world.left_behind(&p, request);
        let largest = world.capacity(&p);
        for (opens, part_of) in [(1, 50), (1, 10), (1, 1), (2, 1)] {
            let mut pool = world.clone();
            let quantity = largest / part_of;
            // The openings add to the pool, so the check of their mark goes ahead of them.
            let mut ixs = vec![compute_limit(1_400_000), pool.ix_check(&p)];
            for _ in 0..opens { ixs.push(pool.ix_trade(&p, "tom", true, false, quantity)); }
            ixs.push(pool.ix_execute(&p, request));
            for _ in 0..opens { ixs.push(pool.ix_trade(&p, "tom", false, true, quantity)); }
            let out = send(&mut pool, &[&wallet("tom")], &ixs);
            if out.accepted {
                assert!(pool.tokens(quote_of("alice")) > before.2 && !pool.exists(request), "{percent}: taken only as a payment in full");
                paid += 1;
            } else if out.matches(&Expect::Code("Wrapper", ERR_NOT_FREE)) {
                assert_eq!(pool.left_behind(&p, request), before);
                refused += 1;
            } else {
                assert_eq!(pool.left_behind(&p, request), before, "{percent}: {} {}", out.error, out.program);
            }
        }
        // Without the position it is paid.
        world.executes(&p, request);
        assert!(world.tokens(quote_of("alice")) > before.2 && !world.exists(request), "{percent}");
    }
    println!("[coverage] executions between an opening and a close: {refused} refused as not free, {paid} paid in full");
    assert!(refused > 0 && paid > 0, "{refused} {paid}");
}

/// The smallest position that Core opens, five times in a row.
#[test]
fn the_smallest_position_does_not_end_a_request_for_all_shares() {
    let (mut world, p) = World::one_holder();
    let held = world.held(&p, "alice");
    let request = world.requests_redemption(&p, &Redemption { flags: 0, ..redemption("alice", held) });
    world.priced_round(&p);
    let before = world.left_behind(&p, request);
    for _ in 0..5 {
        let mut pool = world.clone();
        // The check itself goes ahead of the opening, in the same transaction.
        let ixs = [compute_limit(1_400_000), pool.ix_check(&p), pool.ix_trade(&p, "tom", true, false, 1), pool.ix_execute(&p, request), pool.ix_trade(&p, "tom", false, true, 1)];
        let out = send(&mut pool, &[&wallet("tom")], &ixs);
        assert!(out.matches(&Expect::Code("Wrapper", ERR_NOT_FREE)), "{} {}", out.error, out.program);
        assert_eq!(pool.left_behind(&p, request), before);
    }
    world.executes(&p, request);
    println!("[balances] after five attempts: Alice is paid {}", world.tokens(quote_of("alice")) - before.2);
    assert!(world.held(&p, "alice") == 0 && !world.exists(request));
}

/// While money is short, or while a limit that all shares miss: only the holder's own execution returns the shares.
/// Anybody else's is refused until the pricing window ends, from where anyone returns it.
#[test]
fn a_request_in_full_ends_by_payment_by_its_holder_or_after_the_window() {
    let (mut world, p) = World::one_holder();
    world.priced_round(&p);
    world.trade(&p, "tom", true, false, world.capacity(&p));
    let held = world.held(&p, "alice");
    let asks = |world: &mut World, min_out| {
        let request = world.requests_redemption(&p, &Redemption { flags: 0, min_out, ..redemption("alice", held) });
        world.priced_round(&p);
        request
    };
    let (mut missed, mut owns, mut waits) = (world.clone(), world.clone(), world.clone());

    let request = asks(&mut missed, MAX);
    missed.refused("a missed limit, by the keeper", missed.ix_execute(&p, request), &[], "Wrapper", ERR_NOT_FREE);
    missed.ok("ExecuteLpRequest", missed.ix_execute_by(&p, "alice", request), &[&wallet("alice")]);
    assert_eq!((missed.held(&p, "alice"), missed.exists(request)), (held, false));

    let request = asks(&mut owns, 0);
    owns.refused("by the keeper", owns.ix_execute(&p, request), &[], "Wrapper", ERR_NOT_FREE);
    let cash = owns.tokens(quote_of("alice"));
    owns.ok("ExecuteLpRequest", owns.ix_execute_by(&p, "alice", request), &[&wallet("alice")]);
    assert_eq!((owns.held(&p, "alice"), owns.tokens(quote_of("alice")), owns.exists(request)), (held, cash, false));

    let request = asks(&mut waits, 0);
    let made = u64_at(&waits.data(request), 160);
    let (slot, now) = waits.now();
    // A round takes some seconds of slots, and its evidence is young for less than 286 of them.
    waits.clock(made + 1_300, now + generation_4_harness::seconds_of(made + 1_300 - slot));
    let mark = waits.mark(&p);
    waits.next_round(&p, mark);
    waits.crank(&p);
    let (slot, now) = waits.now();
    assert!(slot <= made + 1_499, "{slot}");
    waits.clock(made + 1_499, now);
    waits.looks_again(&p);
    waits.refused("at slot 1,499", waits.ix_execute(&p, request), &[], "Wrapper", ERR_NOT_FREE);
    waits.clock(made + 1_500, now);
    waits.executes(&p, request);
    assert_eq!((waits.held(&p, "alice"), waits.exists(request)), (held, false));
}
