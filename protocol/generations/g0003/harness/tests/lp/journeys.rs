// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LPJ-001 and LPJ-002: whole journeys of LPs from the deposit to the last share. Every execution is
// compared with the reference; the journeys add what must hold over all of them.

const HOLDERS: [&str; 3] = ["alice", "bob", "carol"];

fn journey_cases(s: &mut Suite) {
    let p = pool_a();
    in_and_out(s, &p);
    through_trades(s, &p);
}

impl Suite {
    /// The holder redeems every share at the next round; returns the quote received.
    fn leaves_the_pool(&mut self, world: &mut World, p: &Pool, user: &'static str, name: &str) -> u64 {
        let before = world.tokens(quote_of(user));
        let request = world.redeems(p, &redemption(user, world.balance_of(p, user)));
        *world = world.clone().executable(p);
        let outcome = self.execution(world, p, request, name, "The holder takes the whole part");
        self.shows(outcome, is_paid);
        world.tokens(quote_of(user)) - before
    }
}

fn in_and_out(s: &mut Suite, p: &Pool) {
    s.group = "LPJ-001";
    let mut world = World::graduated();
    let amount = 123_456_789;
    let held = world.balance_of(p, "bob");
    let request = world.deposits(p, &deposit("bob", amount));
    world = world.executable(p);
    let outcome = s.execution(&mut world, p, request, "a new holder deposits into a flat pool", "The deposit becomes shares");
    s.shows(outcome, is_deposited);
    let before = world.tokens(quote_of("bob"));
    let bought = world.balance_of(p, "bob") - held;
    let request = world.redeems(p, &redemption("bob", bought));
    world = world.executable(p);
    let outcome = s.execution(&mut world, p, request, "the same shares redeemed", "Without a trade in between the pool gives back what it took");
    s.shows(outcome, is_paid);
    let back = world.tokens(quote_of("bob")) - before;
    s.rows.last_mut().unwrap().check(back <= amount && amount - back <= 1, "the holder has the deposit back, less at most one atom of rounding");
}

fn through_trades(s: &mut Suite, p: &Pool) {
    s.group = "LPJ-002";
    let mut world = World::graduated();
    let request = world.deposits(p, &deposit("bob", 200 * USDC));
    world = world.executable(p);
    s.execution(&mut world, p, request, "one of three holders adds to the pool", "The journey starts with three holders");
    world.trader("tess", 1_000 * USDC);
    let mut worth = vec![];
    // The pool is short while `tess` is long: it loses when the price rises and gains when it falls.
    for price in [START * 103 / 100, START * 95 / 100] {
        world.trade(p, "tess", true, 200_000);
        world.market_at(p, price);
        world.refresh(p, portfolio_of("tess"));
        world.trade(p, "tess", false, 200_000);
        let v = world.reference(p);
        worth.push(v.e + v.r);
    }
    s.rows.last_mut().unwrap().check(worth[0] < worth[1], "the pool lost with the first trade and gained with the second");
    let v = world.reference(p);
    let total: u64 = HOLDERS.iter().map(|user| s.leaves_the_pool(&mut world, p, user, &format!("{user} redeems every share"))).sum();
    let last = world.reference(p);
    let row = s.rows.last_mut().unwrap();
    row.check(world.u(world.share_mint(p), 36) == 0, "no share is left");
    row.check(total + last.e == v.e, "the holders and the empty pool share the equity without a missing atom");
    row.check(last.e < HOLDERS.len() as u64, "rounding leaves less than one atom per holder in the pool");
}
