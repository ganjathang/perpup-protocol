// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How much can be traded once a pool has grown, and which limit is reached first. A pool that opened with
// 500 USDC grows by one deposit; another one opens with the whole amount.

/// Spot depth per venue: 20,000 USDC and 1,000,000 USDC.
const SHALLOW: u64 = 20_000 * USDC;

impl Life {
    fn opened_with(target: u64, depth: u64) -> Self { Self::opened_at(START, target, depth) }
    /// `price` is the one in the selected unit, one digit finer than the reference.
    fn opened_at(price: u64, target: u64, depth: u64) -> Self {
        let mut world = World::with_target(&[], target).full_with(&site_a(), price / 10, depth);
        let g = world.graduation();
        world.must(&g.ixs(), &[]);
        let opening = Opening { target, spends: vec![("carol", 2 * target)], price, depth: 2 * depth, ..Opening::usual(pool_a(), &world) };
        let mut life = Self::over(world, vec![opening]);
        life.depth = depth;
        life.trader(TESS, 100_000 * USDC);
        life
    }
    fn context(&self) -> Address { key_at(&self.world.data(self.m[0].portfolio), 112) }
    /// A purchase of `tess`, tried on a copy with every position settled. `None` when it is filled in full,
    /// otherwise what stops it: the Matcher cuts an order above its largest fill and refuses the others.
    fn stops(&self, quantity: u64) -> Option<String> {
        let mut other = self.clone();
        let (p, own) = (other.m[0], portfolio_of(TESS));
        let ixs = [other.world.ix_refresh(&p, own), other.world.ix_fill(&p, TESS, own, true, quantity, other.mark(0) * 6 / 5)];
        let first = usize::from(other.world.position(&p, own).is_none());
        let out = other.try_send(&[TESS], &ixs[first..]);
        if !out.accepted { return Some(format!("{} {}", out.program, out.error.rsplit("Custom(").next().unwrap().trim_end_matches(')'))); }
        let filled = other.world.u(other.context(), 24);
        (filled < quantity).then(|| "the largest fill of the Matcher".into())
    }
    /// The largest quantity of one fill, and what refuses one unit more.
    fn largest(&self) -> (u64, String) {
        let (mut low, mut high) = (0, 100_000 * 1_000_000);
        while high - low > 1 {
            let mid = low + (high - low) / 2;
            if self.stops(mid).is_none() { low = mid } else { high = mid }
        }
        (low, self.stops(high).expect("some quantity is too large"))
    }
    fn in_quote(&self, quantity: u64) -> u64 { notional(quantity, self.mark(0)) as u64 }
}

fn growth_cases(s: &mut Suite) {
    s.group = "GROWTH";
    for equity in [10_000u64, 25_000, 50_000, 100_000] {
        for (name, opened, now) in [("shallow", SHALLOW, SHALLOW), ("deep", DEPTH, DEPTH), ("shallow when it opened, deep now", SHALLOW, DEPTH)] {
            for grown in [true, false] {
                if !grown && opened != now { continue; }
                let mut start = Life::opened_with(if grown { 500 * USDC } else { equity * USDC }, opened);
                start.depth = now;
                let how = if grown { "grown from 500 USDC" } else { "opened with it" };
                s.journey(&format!("{equity} USDC of equity, {how}, spot depth {name}"), "Largest fill, largest position and the limit that is reached first", &start, |l| {
                    let (p, pool) = (l.m[0], l.m[0].portfolio);
                    l.round(0);
                    if grown {
                        let request = l.asks_in(0, &deposit("carol", (equity - 500) * USDC));
                        l.round(0);
                        let outcome = l.executes(0, "carol", request);
                        l.note(is_deposited(outcome), "the deposit is executed");
                        let old = l.largest().0;
                        l.value("largest fill before the update of the capacity, in USDC", l.in_quote(old));
                        let executed = l.world.now().0;
                        let ix = edited(&l.world.ix_refresh_capacity(&p), |_, a| a[0].pubkey = l.by().pubkey());
                        l.step("RefreshCapacity", &[], &[ix]);
                        l.value("slots from the deposit to the new capacity of a flat pool", l.world.now().0 - executed);
                    }
                    let (inventory, fill) = (l.world.u(l.context(), 392), l.world.largest_fill(&p));
                    let risk = (equity * USDC).min(2 * now * 15 / 100);
                    let v = l.pool(0);
                    let (most, limit) = l.largest();
                    l.value("equity", v.e);
                    let ceiling = l.market_u(0, mkt::MAX_OI);
                    l.note(most == fill.min(ceiling), format!("one fill takes {most} units, the first limit is {limit}"));
                    let within = |part: u64, of: u64| part <= of && of - part <= of / 1_000;
                    l.note(within(l.in_quote(fill), risk / 90) && within(l.in_quote(inventory), risk / 15), format!("capacity follows the smaller of equity and 15 % of the depth, {risk}"));
                    l.value("largest fill, in USDC", l.in_quote(most));
                    let mut held = 0;
                    let mut fills = 0;
                    let limit = loop {
                        l.round(0);
                        l.refresh(0, portfolio_of(TESS));
                        let (most, limit) = l.largest();
                        if most == 0 { break limit; }
                        l.trade(0, TESS, true, most);
                        held += most;
                        fills += 1;
                    };
                    l.note(held == inventory.min(ceiling), format!("the largest position is {held} units; inventory {inventory}, open interest at most {ceiling}; the limit is {limit}"));
                    l.value("largest position, in USDC", l.in_quote(held));
                    l.value("fills for it", fills);
                    l.value("open interest ceiling, in USDC", l.in_quote(ceiling));
                    // A pool that grows while somebody trades keeps the old capacity until it is flat.
                    let ix = edited(&l.world.ix_refresh_capacity(&p), |_, a| a[0].pubkey = l.by().pubkey());
                    l.refuse("an update of the capacity while the pool holds a position", "Wrapper", 1452, &[], &[ix]);
                    l.close(0, TESS);
                    l.withdraw(TESS);
                    l.leaves(0, "carol", 1);
                    l.gone(&[TESS, "carol"]);
                    let left = l.equity(pool);
                    l.note(left <= 2 || l.pool(0).a > 0, format!("{left} left in the pool"));
                });
            }
        }
    }

    smallest_market(s);

    // How long the new capacity takes when the pool is not flat.
    let mut held = Life::opened_with(500 * USDC, DEPTH);
    for user in [UMA, VERA] { held.trader(user, 20 * USDC); }
    held.round(0);
    held.trade(0, TESS, true, 100_000);
    s.journey("a pool that grows while it has an open position", "The old capacity stays until the pool is flat, without a limit in time; closing and updating fit into one transaction", &held, |l| {
        let p = l.m[0];
        let request = l.asks_in(0, &deposit("carol", 9_500 * USDC));
        l.round(0);
        let outcome = l.executes(0, "carol", request);
        l.note(is_deposited(outcome), "the deposit is executed");
        let (from, old) = (l.world.now().0, l.world.largest_fill(&p));
        let update = edited(&l.world.ix_refresh_capacity(&p), |_, a| a[0].pubkey = l.by().pubkey());
        for _ in 0..24 {
            l.quiet(8_900);
            l.round(0);
            let out = l.tries(&[], std::slice::from_ref(&update));
            assert!(out.matches(&Expect::Code("Wrapper", 1452)), "{} from {}", out.error, out.program);
        }
        l.note(l.world.largest_fill(&p) == old, "24 updates of the capacity failed with 1452");
        l.value("slots without the new capacity", l.world.now().0 - from);
        let mut together = l.branch();
        together.refresh(0, portfolio_of(TESS));
        let quantity = together.closeable(0, portfolio_of(TESS));
        let close = together.world.ix_fill(&p, TESS, portfolio_of(TESS), false, quantity, 40 * USDC);
        let out = together.try_send(&[TESS], &[close, update.clone()]);
        assert!(out.accepted, "closing and updating: {} from {}", out.error, out.program);
        together.audit("closing and updating");
        let new = together.world.largest_fill(&p);
        together.note(new > 10 * old, format!("one transaction of {} bytes", out.bytes));
        for k in [portfolio_of(TESS), p.portfolio] { together.refresh(0, k); }
        together.withdraw(TESS);
        together.leaves(0, "carol", 1);
        together.gone(&[TESS, "carol"]);
        l.also("closing and updating in one transaction", together);
        l.close(0, TESS);
        l.round(0);
        // Traders who hold positions against each other do not delay it: the pool is flat.
        l.trade_direct(0, UMA, VERA, 0, 50_000);
        l.step("RefreshCapacity", &[], &[update]);
        l.value("largest fill before, in USDC", l.in_quote(old));
        l.value("largest fill after, in USDC", l.in_quote(l.world.largest_fill(&p)));
        l.trade_direct(0, UMA, VERA, 1, 50_000);
        for user in [TESS, UMA, VERA] { l.withdraw(user); }
        l.leaves(0, "carol", 1);
        l.gone(&[TESS, UMA, VERA, "carol"]);
    });
}

/// The policy's `QUALIFICATION_FILL_DIVISOR` (INTERFACE.md section 12.1).
const QUALIFICATION_FILL_DIVISOR: u64 = 10;

/// The smallest target at the depth and price that leave a largest fill of one unit, a millionth of a lot.
fn smallest_market(s: &mut Suite) {
    let start = Life::opened_at(100 * USDC, USDC, 30_000);
    s.journey("the smallest market: a largest fill of one unit", "The qualification quantity is one unit there, and the pool fills it in both directions", &start, |l| {
        let own = portfolio_of(TESS);
        l.round(0);
        let limits = (l.world.u(l.context(), 392), l.world.largest_fill(&l.m[0]), l.market_u(0, mkt::MAX_OI));
        l.note(limits == (6, 1, 8), format!("inventory, largest fill and open-interest ceiling: {limits:?}"));
        let quantity = (limits.1 / QUALIFICATION_FILL_DIVISOR).max(1);
        l.same("qualification quantity", quantity, 1u64);
        for (buy, name) in [(true, "a purchase"), (false, "a sale")] {
            let mut way = l.branch();
            way.trade(0, TESS, buy, quantity);
            let (trader, pool) = (way.leg(0, own), way.leg(0, way.m[0].portfolio));
            way.note(trader.is_some_and(|p| p.long == buy && p.raw == 1) && pool.is_some_and(|p| p.long != buy && p.raw == 1), "one unit is open on both sides");
            way.close(0, TESS);
            way.withdraw(TESS);
            way.leaves(0, "carol", 1);
            way.gone(&[TESS, "carol"]);
            l.also(name, way);
        }
        let (most, limit) = l.largest();
        l.note(most == 1, format!("two units are not filled at once: {limit}"));
    });
}
