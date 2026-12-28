// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A pool at both ends of the trading fee, and with more capital than the curve's reserve: who pays the fee and who gets
// it, the least money for a position, and everybody out at the end.

const FEES: [u16; 2] = [10, 1_000];
/// Core: the portfolio has not enough money; the position has all the margin it must keep.
const NO_MONEY: u32 = 107;
const HEALTHY: u32 = 116;

impl World {
    /// A pool whose market takes `fee` basis points, with `extra` from the fee escrow in its capital.
    fn graduated_at(fee: u16, extra: u64) -> (Self, Pool) {
        let site = Site::with(named("mint A"), Offer { trading_fee: fee, ..OFFER }, 0);
        let mut world = Self::reserved_with_capital(&site, &[], extra, extra);
        let g = world.graduation_of(site, 7);
        world.must(&g.ixs(), &[]);
        (world, g.pool)
    }
    /// The money of a portfolio after its refresh, unpaid gain included.
    fn worth_of(&mut self, p: &Pool, k: Address) -> u64 {
        self.refresh(p, k);
        self.u(k, pfl::CAPITAL) + self.u(k, pfl::LOCKED) + self.position(p, k).map_or(0, |l| l.profit)
    }
    /// The pool's money with its part of the fees.
    fn pool_worth(&mut self, p: &Pool) -> u64 {
        self.must(&[self.ix_settle_fees(p)], &[]);
        self.worth_of(p, p.portfolio)
    }
    /// Core Takeover (15) of all that may be taken of `loser`'s position.
    fn ix_take(&self, p: &Pool, loser: &str, taker: &str) -> Vec<Instruction> {
        let [from, to] = [portfolio_of(loser), portfolio_of(taker)];
        let fresh = [from, to].into_iter().filter(|k| self.position(p, *k).is_some()).map(|k| self.ix_refresh(p, k));
        let take = core_ix([&[15][..], &MAX.to_le_bytes()].concat(), vec![r(dex()), w(from), w(to), rs(at(taker)), w(p.market)]);
        fresh.chain([take]).collect()
    }
}

/// Core's fee on contracts that are opened, both roundings up.
fn fee_on(quantity: u64, mark: u64, bps: u16) -> u64 {
    u64::try_from((u128::from(quantity) * u128::from(mark)).div_ceil(1_000_000)).unwrap().checked_mul(bps.into()).unwrap().div_ceil(10_000)
}

#[test]
fn a_pool_with_more_capital_lives_and_everybody_gets_out() {
    for fee in FEES {
        for extra in [0, 40_000_001, 3 * TARGET] {
            let (mut world, p) = World::graduated_at(fee, extra);
            assert_eq!(world.capital(&p), TARGET + extra);
            // A deposit is priced at the whole capital.
            let (before, supply) = (world.money(&p), world.total(&p));
            let request = world.requests_deposit(&p, &deposit("alice", 50 * USDC));
            world.priced_round(&p);
            let held = world.held(&p, "alice");
            world.executes(&p, request);
            let (minted, cost) = (world.held(&p, "alice") - held, world.capital(&p) - before.free);
            let base = before.free + before.buffer;
            assert!(minted > 0 && cost <= 50 * USDC);
            assert_eq!(cost, (u128::from(minted) * u128::from(base)).div_ceil(u128::from(supply)) as u64);

            world.trader("tom", 1_000 * USDC);
            world.trade(&p, "tom", true, false, world.capacity(&p));
            world.must(&[world.ix_settle_fees(&p)], &[]);
            // Bob redeems while the pool has the position; what its margin holds back waits for the close.
            let shares = world.held(&p, "bob") / 2;
            let request = world.requests_redemption(&p, &redemption("bob", shares));
            world.priced_round(&p);
            let (paid, locked) = world.redeems_for(&p, shares);
            let cash = world.tokens(quote_of("bob"));
            world.executes(&p, request);
            assert_eq!((world.tokens(quote_of("bob")) - cash, world.u(p.key, pol::LOCKED)), (paid, locked));
            assert!(paid > 0 && locked > 0);
            world.closes(&p);
            world.priced_round(&p);
            for (label, ix, signer) in [("SettleLocked", world.ix_settle_locked(&p), opener()),
                ("CollectLocked", world.ix_collect_locked(&p, "bob", 0, 7), wallet("bob"))] {
                world.ok(label, ix, &[&signer]);
            }
            assert_eq!((world.u(p.key, pol::LOCKED), world.tokens(p.release_escrow)), (0, 0));

            world.wind_down(&p);
            world.resolve(&p, &["tom"]);
            world.claim(&p, portfolio_of("tom"));
            for user in ["carol", "alice", "bob"] {
                let mine = world.held(&p, user);
                let ix = world.ix_redeem_resolved(&p, user, mine);
                world.ok("RedeemResolved", ix, &[&wallet(user)]);
            }
            assert_eq!((world.total(&p), world.capital(&p), world.u(p.market, mkt::BUFFER)), (0, 0, 0));
            assert!(world.sim.conserves(quote()));
        }
    }
}

/// Whoever opens pays the fee, also the pool when it takes over what somebody closes. The pool gets four fifths of every
/// fee. No order of these trades leaves it with less than before, and the traders together with more.
#[test]
fn no_round_of_trades_takes_the_fee_out_of_the_pool() {
    for fee in FEES {
        let (mut world, p) = World::graduated_at(fee, 0);
        for user in ["tom", "uma"] { world.trader(user, 1_000 * USDC); }
        let quantity = world.capacity(&p) / 2;
        let one = fee_on(quantity, world.mark(&p), fee);
        let start = world.pool_worth(&p);
        let traders = |world: &mut World| ["tom", "uma"].map(|u| world.worth_of(&p, portfolio_of(u))).iter().sum::<u64>();
        let theirs = traders(&mut world);
        // Who trades, whether they buy, whether they close, and the fees that the pool and the trader pay.
        let rounds: [&[(&str, bool, bool, u64, u64)]; 3] = [
            &[("tom", true, false, 1, 1), ("tom", false, true, 0, 0)],
            &[("tom", true, false, 1, 1), ("uma", false, false, 0, 1), ("tom", false, true, 1, 0), ("uma", true, true, 0, 0)],
            &[("tom", true, false, 1, 1), ("uma", false, false, 0, 1), ("uma", true, true, 1, 0), ("uma", false, false, 0, 1),
              ("tom", false, true, 1, 0), ("uma", true, true, 0, 0)],
        ];
        for round in rounds {
            let before = world.pool_worth(&p);
            for (user, buys, closes, pools, takers) in round {
                let (pool, taker) = (world.pool_worth(&p), world.worth_of(&p, portfolio_of(user)));
                world.trade(&p, user, *buys, *closes, quantity);
                let (left, pays) = (world.pool_worth(&p), taker - world.worth_of(&p, portfolio_of(user)));
                // The matcher's distance from the mark is the pool's on top.
                let fees = (pools + takers) * one;
                assert!(left + pools * one + 3 >= pool + fees * 4 / 5, "{user} at {fee}: {pool} to {left}");
                assert!(pays + 3 >= takers * one, "{user} at {fee} pays {pays}");
                println!("[measure] {fee} basis points, {user} {}: the pool {:+}, the trader {:+}, one fee {one}",
                    if *closes { "closes" } else { "opens" }, left as i128 - pool as i128, -(pays as i128));
            }
            assert_eq!(world.position(&p, p.portfolio).map_or(0, |l| l.raw), 0);
            assert!(world.pool_worth(&p) > before, "a round at {fee} costs the pool");
        }
        assert!(world.pool_worth(&p) > start && traders(&mut world) < theirs);
    }
}

/// The least money for a position is its margin, the matcher's distance and the fee. The margin is what is left after the
/// fee, so a position at the highest fee begins with the same margin as at the lowest: it closes without a
/// fee, and it can be taken over at the same price, without a trading fee as well.
#[test]
fn the_fee_is_paid_on_top_of_the_margin() {
    let mut taken_at = vec![];
    for fee in FEES {
        let (mut world, p) = World::graduated_at(fee, 0);
        let (quantity, mark) = (world.capacity(&p), world.mark(&p));
        let opens = |world: &World, money: u64| {
            let mut world = world.clone();
            world.trader("tom", money);
            let ix = world.ix_trade(&p, "tom", true, false, quantity);
            let out = send(&mut world, &[&wallet("tom")], &[compute_limit(1_400_000), ix]);
            (out, world)
        };
        let (mut low, mut high) = (0, 1_000 * USDC);
        while high - low > 1 { let mid = low + (high - low) / 2; if opens(&world, mid).0.accepted { high = mid; } else { low = mid; } }
        assert!(opens(&world, low).0.matches(&Expect::Code("Core", NO_MONEY)));
        let one = fee_on(quantity, mark, fee);
        let value = part(quantity, mark, 1_000_000);
        let margin = part(value, 3_334, 10_000);
        println!("[measure] {fee} basis points: the least money for a value of {value} is {high}, margin {margin}, fee {one}");
        world = opens(&world, high).1;
        let tom = portfolio_of("tom");
        // Core locks the maintenance margin and asks for the initial one.
        assert!(world.u(tom, pfl::LOCKED).abs_diff(part(value, 1_667, 10_000)) <= 3);
        assert!((world.u(tom, pfl::CAPITAL) + world.u(tom, pfl::LOCKED)).abs_diff(margin) <= 3, "the margin is whole");
        assert!((high - one - margin) * 1_000 < value * 5, "the rest is the matcher's distance");

        // It closes at once, without a fee.
        let mut closed = world.clone();
        let rest = closed.worth_of(&p, tom);
        closed.trade(&p, "tom", false, true, quantity);
        assert_eq!(closed.position(&p, tom).map_or(0, |l| l.raw), 0);
        assert!((rest - closed.worth_of(&p, tom)) * 1_000 < value * 5);

        // Nobody can take it before its margin is below the smallest one, and then without a trading fee.
        world.trader("sue", 1_000 * USDC);
        let sue = portfolio_of("sue");
        let first = send(&mut world.clone(), &[&wallet("sue")], &[&[compute_limit(1_400_000)][..], &world.ix_take(&p, "tom", "sue")].concat());
        assert!(first.matches(&Expect::Code("Core", HEALTHY)), "{} from {}", first.error, first.program);
        let mut price = mark;
        loop {
            price -= mark / 200;
            world.mark_to(&p, price);
            world.refresh(&p, tom);
            let ixs = [&[compute_limit(1_400_000)][..], &world.ix_take(&p, "tom", "sue")].concat();
            if !send(&mut world.clone(), &[&wallet("sue")], &ixs).accepted { continue; }
            let (reward, before) = (world.u(p.market, mkt::REWARD), world.worth_of(&p, sue));
            world.must(&ixs, &[&wallet("sue")]);
            assert_eq!(world.u(p.market, mkt::REWARD), reward, "no trading fee");
            assert!(world.worth_of(&p, sue) >= before, "whoever takes over is paid out of the margin");
            break;
        }
        taken_at.push(price);
        assert!(world.sim.conserves(quote()));
    }
    println!("[measure] taken over at {taken_at:?}");
    assert_eq!(taken_at[0], taken_at[1]);
}
