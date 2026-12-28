// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Fees that nobody settles for a while, or not before the end. They wait in the market, where four fifths of them are the
// pool's already; until then its money, and with it what it can take over, is without them.

/// Core's counter of the long side; the short side's follows.
const K_LONG: usize = 304;
/// Counter units of one contract and one price tick.
const K_ONE: u128 = 1_000_000 * 10_000;

/// When the fees of a run are settled.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Settles { Always, Late, AtTheEnd }

impl World {
    /// The money of a portfolio at the mark, read from the accounts: free and locked money, the gain that is owed, and what
    /// the price did since its position was last settled. Below zero, the position owes more than it holds.
    fn marked(&self, p: &Pool, k: Address) -> i128 {
        let money = i128::from(self.u(k, pfl::CAPITAL)) + i128::from(self.u(k, pfl::LOCKED));
        let Some(l) = self.position(p, k) else { return money };
        if l.side == 0 { return money + i128::from(l.profit); }
        let entry = self.u(k, pfl::LEGS + usize::from(l.place) * pfl::LEG + 56);
        let now = self.u(p.market, K_LONG + 8 * usize::from(l.side - 1));
        let moved = u128::from(l.raw) * u128::from(now.abs_diff(entry));
        let moved = if now >= entry { (moved / K_ONE) as i128 } else { -(moved.div_ceil(K_ONE) as i128) };
        money + i128::from(l.profit) + moved
    }
    /// The pool's part of the fees that wait, and the treasury's.
    fn waiting(&self, p: &Pool) -> (u64, u64) {
        let reward = self.u(p.market, mkt::REWARD);
        let pools = (reward * 8_000 + self.u(p.key, pol::FEE_CARRY)) / 10_000;
        (pools, reward - pools)
    }
    /// The contracts that a position stands for: its side may have been cut.
    fn contracts(&self, p: &Pool, k: Address) -> u64 {
        let Some(l) = self.position(p, k).filter(|l| l.side != 0) else { return 0 };
        let other = 8 * usize::from(l.side - 1);
        let (open, units) = (self.u(p.market, OI_LONG + other), self.u(p.market, OI_LONG + 16 + other));
        if units <= open { l.raw } else { part(l.raw, open, units) }
    }
    fn pool_equity(&self, p: &Pool) -> u64 { self.u(p.portfolio, pfl::CAPITAL) + self.u(p.portfolio, pfl::LOCKED) }
    fn line(&self, p: &Pool) -> PriceLine { PriceLine::read(&self.data(p.matcher)) }
    fn settles(&mut self, p: &Pool) { self.must(&[self.ix_settle_fees(p)], &[]); }
}

/// Whatever is settled when, a trade moves the distance from the mark to the pool and each fee into the market. The fees
/// are the same, and all together are split as one sum, so nothing of them depends on the time of the settlement. The
/// distance can: it follows the money that the pool has at the trade, and that is less while fees wait.
#[test]
fn the_time_of_the_settlement_changes_no_fee_and_can_change_the_distance() {
    for fee in FEES {
        let mut ways = vec![];
        for when in [Settles::Always, Settles::Late, Settles::AtTheEnd] {
            let (mut world, p) = World::graduated_at(fee, 0);
            for user in ["tom", "uma"] { world.trader(user, 1_000 * USDC); }
            world.mark_to(&p, 49_999_990);
            let quantity = world.capacity(&p) / 3 - 1_111;
            let steps = [("tom", true, false), ("uma", false, false), ("tom", false, true), ("tom", true, false), ("tom", false, true), ("uma", true, true),
                ("uma", true, false), ("uma", false, true)];
            let (mut all, mut distances, mut paid) = (0, 0, 0);
            let start = world.marked(&p, p.portfolio);
            let mut moved: Vec<(u64, u64)> = vec![];
            for (i, (user, buys, closes)) in steps.into_iter().enumerate() {
                let (mark, money, held) = (world.mark(&p), world.pool_equity(&p), world.contracts(&p, p.portfolio));
                let pools_side = world.position(&p, p.portfolio).map_or(0, |l| l.side);
                let reduces = held > 0 && (pools_side == 1) == buys;
                let line = world.line(&p);
                let distance = if reduces { (mark * line.half_spread).div_ceil(10_000) } else { line.distance(mark, line.knee(money, mark), held, quantity) };
                let cost = model::difference(quantity, mark + distance, mark);
                // The pool pays a fee for what it adds, the trader for what they open.
                let one = model::fee(quantity, mark, fee.into());
                let (pools, takers) = (if reduces { 0 } else { one }, if closes { 0 } else { one });
                let before = (world.marked(&p, p.portfolio), world.marked(&p, portfolio_of(user)), world.u(p.market, mkt::REWARD));
                world.trade(&p, user, buys, closes, quantity);
                assert_eq!(world.marked(&p, p.portfolio) - before.0, i128::from(cost) - i128::from(pools), "{fee} {when:?} {i}: the pool");
                assert_eq!(before.1 - world.marked(&p, portfolio_of(user)), i128::from(cost + takers), "{fee} {when:?} {i}: the trader");
                assert_eq!(world.u(p.market, mkt::REWARD) - before.2, pools + takers, "{fee} {when:?} {i}: the fees");
                moved.push((pools + takers, cost));
                (all, distances, paid) = (all + pools + takers, distances + cost, paid + pools);
                if when == Settles::Always || (when == Settles::Late && i == 4) { world.settles(&p); }
            }
            world.settles(&p);
            assert!(all > 0 && world.contracts(&p, p.portfolio) == 0);
            assert_eq!((world.u(p.key, pol::HELD), world.u(p.key, pol::FEE_CARRY)), (all - all * 8_000 / 10_000, all * 8_000 % 10_000), "{fee} {when:?}");
            assert_eq!(world.marked(&p, p.portfolio) - start, i128::from(distances + all * 8_000 / 10_000) - i128::from(paid), "{fee} {when:?}");
            assert!(world.sim.conserves(quote()));
            println!("[measure] {fee} basis points, {when:?}: fee and distance of each trade {moved:?}");
            ways.push(moved.into_iter().unzip::<u64, u64, Vec<_>, Vec<_>>());
        }
        let [always, late, end] = ways.try_into().unwrap();
        assert!(always.0 == late.0 && always.0 == end.0, "{fee}: the fees");
        assert!((0..always.1.len()).all(|i| always.1[i] <= late.1[i] && late.1[i] <= end.1[i]), "{fee}: money that waits brings nobody closer to the mark");
        // The third trade, in atoms.
        let expected = if fee == 1_000 { [22_662, 22_663, 22_663] } else { [22_662; 3] };
        assert_eq!([always.1[2], late.1[2], end.1[2]], expected, "{fee}: the distance");
        assert_eq!(always.1 == end.1, fee == 10, "{fee}: all distances");
    }
}

/// The room of the pool follows the money that it has: while fees wait it can be less than after they are settled, never
/// more, and it is what the matcher's rule gives for that money.
#[test]
fn waiting_fees_are_not_yet_room_for_positions() {
    for fee in FEES {
        let (mut waits, p) = World::graduated_at(fee, 0);
        for user in ["tom", "uma"] { waits.trader(user, 10_000 * USDC); }
        waits.trade(&p, "tom", true, false, waits.capacity(&p));
        let mut settled = waits.clone();
        settled.settles(&p);
        assert_eq!(settled.pool_equity(&p), waits.pool_equity(&p) + waits.waiting(&p).0);
        let fills = [&mut waits, &mut settled].map(|world| {
            let (mark, money, held) = (world.mark(&p), world.pool_equity(&p), world.contracts(&p, p.portfolio));
            let room = world.line(&p).limit(money, mark) - held;
            world.trade(&p, "uma", true, false, 10 * world.capacity(&p));
            assert_eq!(world.contracts(&p, portfolio_of("uma")), room, "{fee}");
            // The money that the pool has carries the position: its margins are met, without the fees that wait.
            world.refresh(&p, p.portfolio);
            assert!(world.pool_equity(&p) > world.u(p.portfolio, pfl::IM) * 4, "{fee}");
            room
        });
        println!("[measure] {fee} basis points: room {} while the fees wait, {} after", fills[0], fills[1]);
        if fee == 1_000 { assert!(fills[0] < fills[1]); } else { assert_eq!(fills[0], fills[1]); }
    }
}

/// A redemption and the settlement of locked shares count the fees that wait: they settle them before they value the
/// pool, so that both orders pay the same.
#[test]
fn shares_are_paid_with_the_fees_that_wait() {
    for fee in FEES {
        for open in [false, true] {
            let (mut world, p) = World::graduated_at(fee, 0);
            world.trader("tom", 1_000 * USDC);
            let quantity = world.capacity(&p);
            world.trade(&p, "tom", true, false, quantity);
            if !open { world.trade(&p, "tom", false, true, quantity); }
            let shares = world.held(&p, "bob");
            let request = world.requests_redemption(&p, &redemption("bob", shares));
            world.priced_round(&p);
            world.refresh(&p, p.portfolio);
            let ((pools, treasurys), without) = (world.waiting(&p), world.redeems_for(&p, shares));
            assert!(pools > 0);
            let outcome = |settle_first: bool| {
                let mut world = world.clone();
                if settle_first { world.settles(&p); }
                let valued = Money { free: world.money(&p).free + world.waiting(&p).0, ..world.money(&p) };
                let expected = redeemed(valued, world.total(&p), world.pool_supply(&p), shares);
                let cash = world.tokens(quote_of("bob"));
                world.executes(&p, request);
                let paid = world.tokens(quote_of("bob")) - cash;
                assert_eq!((paid, world.u(p.key, pol::LOCKED)), expected, "{fee} {open} {settle_first}");
                assert_eq!((world.u(p.market, mkt::REWARD), world.u(p.key, pol::HELD)), (0, treasurys));
                if !open { return (world, paid, 0); }
                // The locked shares, with the fees of the close waiting or settled.
                world.trade(&p, "tom", false, true, quantity);
                world.trade(&p, "tom", true, false, quantity / 2);
                world.trade(&p, "tom", false, true, quantity / 2);
                assert!(world.waiting(&p).0 > 0);
                if settle_first { world.settles(&p); }
                world.priced_round(&p);
                world.ok("SettleLocked", world.ix_settle_locked(&p), &[&opener()]);
                let lot = world.tokens(p.release_escrow);
                (world, paid, lot)
            };
            let (first, paid, lot) = outcome(false);
            let (second, paid_after, lot_after) = outcome(true);
            assert_eq!((paid, lot), (paid_after, lot_after), "{fee} {open}");
            assert_eq!((first.money(&p), first.total(&p), first.u(p.key, pol::HELD)), (second.money(&p), second.total(&p), second.u(p.key, pol::HELD)));
            assert_eq!(open, lot > 0);
            assert!(paid > without.0, "the fees that wait are part of the payment");
        }
    }
}

/// Fees that nobody settles before the market has ended are paid out with the shares, as if they had been settled.
#[test]
fn fees_that_nobody_settles_are_paid_at_the_end() {
    for fee in FEES {
        let (mut world, p) = World::graduated_at(fee, 0);
        for user in ["tom", "uma"] { world.trader(user, 1_000 * USDC); }
        let quantity = world.capacity(&p) / 2;
        for (user, buys, closes) in [("tom", true, false), ("uma", false, false), ("tom", false, true)] { world.trade(&p, user, buys, closes, quantity); }
        world.mark_to(&p, 47_000_000);
        let ends = |settle_first: bool| {
            let mut world = world.clone();
            if settle_first { world.settles(&p); }
            world.wind_down(&p);
            world.resolve(&p, &["tom", "uma"]);
            for k in [p.portfolio, portfolio_of("uma")] { world.claim(&p, k); }
            assert_eq!(world.waiting(&p).0 > 0, !settle_first);
            let paid = ["bob", "carol", "alice"].map(|user| {
                let cash = world.tokens(quote_of(user));
                let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
                world.ok("RedeemResolved", ix, &[&wallet(user)]);
                world.tokens(quote_of(user)) - cash
            });
            assert_eq!((world.total(&p), world.capital(&p), world.u(p.market, mkt::REWARD), world.u(p.market, mkt::BUFFER)), (0, 0, 0, 0));
            (paid, world.u(p.key, pol::HELD), ["tom", "uma"].map(|u| world.marked(&p, portfolio_of(u))))
        };
        assert_eq!(ends(false), ends(true), "{fee}");
    }
}

/// A liquidation takes nothing of the fees that wait and does not need them: the trader, the buffer and both sides end as
/// with settled fees, and the pool's money differs by its part of them and by nothing else, at every price on the way.
#[test]
fn a_liquidation_leaves_the_fees_that_wait() {
    for fee in FEES {
        let (mut waits, p) = World::graduated_at(fee, 0);
        let quantity = waits.capacity(&p);
        // Tom has little more than his margin.
        waits.trader("tom", 12 * USDC + model::fee(quantity, waits.mark(&p), fee.into()));
        waits.trader("uma", 100 * USDC);
        waits.trade(&p, "tom", true, false, quantity);
        waits.trade(&p, "uma", false, false, quantity / 4);
        let mut settled = waits.clone();
        settled.settles(&p);
        let ((pools, _), reward) = (waits.waiting(&p), waits.u(p.market, mkt::REWARD));
        assert!(pools > 0);
        let liquidation = core_ix(vec![12], vec![r(dex()), w(portfolio_of("tom")), w(p.market)]);
        let same = |waits: &World, settled: &World| {
            assert_eq!(settled.marked(&p, p.portfolio) - waits.marked(&p, p.portfolio), pools.into(), "{fee}");
            for user in ["tom", "uma"] { assert_eq!(settled.marked(&p, portfolio_of(user)), waits.marked(&p, portfolio_of(user)), "{fee} {user}"); }
            assert_eq!(settled.contracts(&p, p.portfolio), waits.contracts(&p, p.portfolio), "{fee}");
            assert_eq!((settled.u(p.market, mkt::BUFFER), waits.u(p.market, mkt::REWARD)), (waits.u(p.market, mkt::BUFFER), reward), "{fee}");
        };
        let mut price = waits.mark(&p);
        loop {
            price -= 2_500_000;
            for world in [&mut waits, &mut settled] {
                world.mark_to(&p, price);
                world.refresh(&p, p.portfolio);
            }
            same(&waits, &settled);
            let broke = waits.marked(&p, portfolio_of("tom")) < 0;
            for world in [&mut waits, &mut settled] {
                let out = send(world, &[], &[compute_limit(1_400_000), liquidation.clone()]);
                assert_eq!(out.accepted, broke, "{fee} at {price}: {}", out.error);
            }
            if broke { break; }
        }
        same(&waits, &settled);
        assert_eq!((waits.contracts(&p, portfolio_of("tom")), waits.marked(&p, portfolio_of("tom"))), (0, 0));
        println!("[measure] {fee} basis points: liquidated at {price}, {pools} of the pool wait, buffer {}", waits.u(p.market, mkt::BUFFER));
        // The settlement afterwards brings both together.
        waits.settles(&p);
        for world in [&mut waits, &mut settled] { world.refresh(&p, p.portfolio); }
        assert_eq!(waits.money(&p), settled.money(&p));
        assert!(waits.sim.conserves(quote()));
    }
}
