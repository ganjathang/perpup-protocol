// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool's market is one instance. Core closes a market that holds and owes nothing, and anyone can
// then reserve a market of the same pool and number at the same address. For the pool that is gone, as
// a closed account is.

impl World {
    /// Core CloseMarket (26): anyone closes a resolved market that holds and owes nothing.
    fn close_market(&mut self, p: &Pool) {
        let receiver = key_at(&self.data(p.market), 176);
        self.must(&[core_ix(vec![26], vec![w(p.market), w(receiver)])], &[]);
        assert!(!self.exists(p.market));
    }
    /// The market of the pool's reservation once more, at the same address.
    fn reserve_again(&mut self, p: &Pool) {
        let before = self.u(p.key, pol::MARKET_ID);
        self.pass(1);
        let ix = self.ix_reserve(&site_a(), 7);
        self.must(&[ix], &[]);
        assert_ne!(self.u(p.market, mkt::ID), before);
        assert_eq!(self.status(p), 0);
    }
}

#[test]
fn another_market_at_the_pools_address_counts_as_gone() {
    let (mut world, p) = World::positioned(DOWN);
    // Holders have shares, one of them a part that stayed after a redemption, when the address is taken again.
    for (user, keep) in [("alice", 10), ("bob", u64::MAX)] {
        let ix = ix_token_transfer(user, world.shares(&p, user), world.shares(&p, "carol"), world.held(&p, user) - world.held(&p, user) / keep);
        world.must(&[ix], &[&wallet(user)]);
    }
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    assert!(world.held(&p, "carol") > 0, "a part stayed");

    let release = world.head();
    let resolved = ix_mark_resolved(&p.site, release, p.market, p.key);
    world.wind_down(&p);
    world.resolve(&p, &["tom"]);
    world.claim(&p, portfolio_of("tom"));
    world.claim(&p, p.portfolio);
    world.must(&[world.ix_settle_fees(&p)], &[]);
    world.close_market(&p);
    world.reserve_again(&p);

    let leave = redemption("alice", world.held(&p, "alice"));
    world.refused("no request for a market that ended", world.ix_request_redeem(&p, &leave), &[&wallet("alice")], "Wrapper", 1406);
    let new_market = world.data(p.market);
    let held = world.held(&p, "alice");
    assert_eq!(world.redemption_agrees(&p, "another market", held, 0, ACCEPT_ZERO), 0);
    world.ok("RedeemResolved", world.ix_redeem_resolved(&p, "alice", held), &[&wallet("alice")]);
    world.ok("MarkResolved", resolved, &[]);
    assert_eq!(world.data(p.market), new_market, "the pool leaves the new market alone");
}

/// The same money is still reachable when Core has closed the market before anyone recovered it.
#[test]
fn what_nobody_owns_is_recovered_after_the_market_was_closed() {
    let (mut world, p) = World::graduated();
    world.wind_down(&p);
    world.resolve(&p, &[]);
    for user in ["alice", "bob", "carol"] {
        let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
        world.ok("RedeemResolved", ix, &[&wallet(user)]);
    }
    world.trader("dana", 50 * USDC);
    world.donate(&p, "dana", false, 2 * USDC);
    world.must(&[world.ix_settle_fees(&p)], &[]);
    let left = world.capital(&p);
    assert_ne!(left, 0);
    world.close_market(&p);
    let ix = world.ix_recover_orphan(&p);
    world.ok("RecoverOrphan", ix, &[]);
    assert_eq!(world.capital(&p), 0);
    assert_eq!(world.u(p.key, pol::HELD), left);
}

/// Where a portfolio of Core names its DEX.
const PFL_DEX: usize = 8;

/// Each attribute of a portfolio that the Wrapper asks of the pool's account, changed: the owner, the length, the
/// marker and the DEX.
fn other_accounts(world: &World, p: &Pool) -> [(&'static str, Account); 4] {
    let real = world.sim.get_account(&p.portfolio).expect("the pool's portfolio");
    let changed = |change: fn(&mut Account)| {
        let mut account = real.clone();
        change(&mut account);
        account
    };
    [("owner", changed(|a| a.owner = SYSTEM)), ("length", changed(|a| a.data.push(0))),
     ("marker", changed(|a| a.data[0] ^= 1)), ("DEX", changed(|a| a.data[PFL_DEX] ^= 1))]
}

/// While the pool's market is not gone, every way out that reads the pool's account asks for a portfolio there: the
/// fees, an execution, a redemption after the end and the recovery of what nobody owns. Each is taken with the
/// account as Core made it. Once the market is gone the fees do not ask for it.
#[test]
fn a_pool_portfolio_is_asked_for_while_the_market_stands() {
    let built: &[(&str, &str)] = &[];
    let faulty = changed_build("pool_portfolio");
    let replaced = [("WRAPPER", faulty.as_str())];
    for (wrapper, holds) in [(built, true), (&replaced[..], false)] {
        let (mut world, p) = World::graduated_with(wrapper);
        let paths = |world: &World, label: &str, ix: Instruction, signers: &[&Keypair]| {
            for (what, account) in other_accounts(world, &p) {
                let mut other = world.clone();
                other.sim.set_constructed(p.portfolio, account);
                if holds {
                    other.refused(&format!("{label}, another {what}"), ix.clone(), signers, "Wrapper", 1472);
                }
            }
        };
        // Active: the fees and an execution
        paths(&world, "SettleFees", world.ix_settle_fees(&p), &[]);
        let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
        world.priced_round(&p);
        paths(&world, "ExecuteLpRequest", world.ix_execute(&p, request), &[]);
        if !holds {
            // the changed build takes the fees with an account that is no portfolio by its marker
            let mut other = world.clone();
            let marker = other_accounts(&world, &p)[2].1.clone();
            other.sim.set_constructed(p.portfolio, marker);
            let ix = other.ix_settle_fees(&p);
            let out = send(&mut other, &[], &[compute_limit(1_400_000), ix]);
            assert!(out.accepted, "pool_portfolio: {} from {}", out.error, out.program);
            caught("pool_portfolio");
            continue;
        }
        world.executes(&p, request);
        // wind-down and resolved: the fees, a redemption and, with no share left, the recovery
        world.wind_down(&p);
        paths(&world, "SettleFees, winding down", world.ix_settle_fees(&p), &[]);
        world.ok("SettleFees", world.ix_settle_fees(&p), &[]);
        world.resolve(&p, &[]);
        for user in ["alice", "bob", "carol"] {
            if world.held(&p, user) == 0 {
                continue;
            }
            let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
            paths(&world, "RedeemResolved", ix.clone(), &[&wallet(user)]);
            world.ok("RedeemResolved", ix, &[&wallet(user)]);
        }
        world.trader("dana", 50 * USDC);
        world.donate(&p, "dana", false, 2 * USDC);
        let ix = world.ix_recover_orphan(&p);
        paths(&world, "RecoverOrphan", ix.clone(), &[]);
        world.ok("RecoverOrphan", ix, &[]);
        // gone: the fees without the question
        world.close_market(&p);
        let marker = other_accounts(&world, &p)[2].1.clone();
        world.sim.set_constructed(p.portfolio, marker);
        world.ok("SettleFees, the market gone", world.ix_settle_fees(&p), &[]);
    }
}

/// The two ways out that value the pool's account ask for a portfolio after the market is gone as well: each is refused
/// with another account there and pays with the one that Core made.
#[test]
fn a_valuation_after_the_market_is_gone_asks_for_the_portfolio() {
    let built: &[(&str, &str)] = &[];
    let faulty = changed_build("closed_portfolio");
    let replaced = [("WRAPPER", faulty.as_str())];
    for (wrapper, holds) in [(built, true), (&replaced[..], false)] {
        let (mut world, p) = World::graduated_with(wrapper);
        world.wind_down(&p);
        world.resolve(&p, &[]);
        world.must(&[world.ix_settle_fees(&p)], &[]);
        world.close_market(&p);
        let paths = |world: &World, label: &str, ix: Instruction, signers: &[&Keypair]| {
            for (what, account) in other_accounts(world, &p) {
                let mut other = world.clone();
                other.sim.set_constructed(p.portfolio, account);
                other.refused(&format!("{label}, another {what}"), ix.clone(), signers, "Wrapper", 1472);
            }
        };
        if !holds {
            // The changed build takes shares against an account that is no portfolio by its marker: one that holds
            // nothing, so nothing is paid and Core is not asked.
            let mut empty = other_accounts(&world, &p)[2].1.clone();
            for at in [pfl::CAPITAL, pfl::LOCKED] {
                empty.data[at..at + 8].fill(0);
            }
            world.sim.set_constructed(p.portfolio, empty);
            let ix = world.ix_redeem_resolved(&p, "alice", world.held(&p, "alice"));
            let out = send(&mut world, &[&wallet("alice")], &[compute_limit(1_400_000), ix]);
            assert!(out.accepted, "closed_portfolio: {} from {}", out.error, out.program);
            caught("closed_portfolio");
            continue;
        }
        for user in ["alice", "bob", "carol"] {
            if world.held(&p, user) == 0 {
                continue;
            }
            let ix = world.ix_redeem_resolved(&p, user, world.held(&p, user));
            paths(&world, "RedeemResolved, the market gone", ix.clone(), &[&wallet(user)]);
            world.ok("RedeemResolved, the market gone", ix, &[&wallet(user)]);
        }
        // what comes to the pool's account once no share exists is nobody's
        world.trader("dana", 50 * USDC);
        world.donate(&p, "dana", false, 2 * USDC);
        let ix = world.ix_recover_orphan(&p);
        paths(&world, "RecoverOrphan, the market gone", ix.clone(), &[]);
        world.ok("RecoverOrphan, the market gone", ix, &[]);
        assert_eq!(world.capital(&p), 0);
    }
}

/// An execution after the market is gone gives the asset back, with the pool's account as Core made it and with one
/// that is no portfolio by its marker.
#[test]
fn a_request_goes_back_after_the_market_is_gone() {
    for altered in [false, true] {
        let (mut world, p) = World::graduated();
        let held = world.held(&p, "carol");
        let cash = world.tokens(quote_of("alice"));
        let join = world.requests_deposit(&p, &deposit("alice", 25 * USDC));
        let leave = world.requests_redemption(&p, &redemption("carol", held));
        world.wind_down(&p);
        world.resolve(&p, &[]);
        // Core closes a market that owes no reward
        world.must(&[world.ix_settle_fees(&p)], &[]);
        world.close_market(&p);
        if altered {
            let marker = other_accounts(&world, &p)[2].1.clone();
            world.sim.set_constructed(p.portfolio, marker);
        }
        for request in [join, leave] {
            world.ok("ExecuteLpRequest, the market gone", world.ix_execute(&p, request), &[]);
        }
        assert_eq!((world.tokens(quote_of("alice")), world.held(&p, "carol")), (cash, held));
    }
}
