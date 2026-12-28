// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A market trades at the fee of its curve and starts with the capital that the handover paid. The ends of the range, and
// what is refused.

/// Where the market keeps its trading fee and the Verifier's data name the capital and the curve's fee.
const MARKET_FEE: usize = 232;
const NAMED_CAPITAL: usize = 1;
const NAMED_FEE: usize = 123;
const MARKET_PARAMETERS: u32 = 1386;
const PORTFOLIO_CAPITAL: u32 = 1317;
const BASE_CAPACITY: u32 = 1581;
const RECEIVED: u32 = 1401;

/// Mint A's curve with this trading fee.
fn site_at(trading_fee: u16) -> Site { Site::with(named("mint A"), Offer { trading_fee, ..OFFER }, 0) }

/// Core's fee on contracts that are opened, both roundings up.
fn trading_fee(quantity: u64, mark: u64, bps: u64) -> u64 {
    let value = (u128::from(quantity) * u128::from(mark)).div_ceil(1_000_000);
    u64::try_from((value * u128::from(bps)).div_ceil(10_000)).unwrap()
}

#[test]
fn a_market_starts_and_trades_at_the_fee_of_its_curve() {
    for fee in [10, 11, 500, 999, 1_000] {
        let site = site_at(fee);
        let mut world = World::reserved_for(&site, &[]);
        let g = world.graduation_of(site, 7);
        assert_eq!(world.word(g.pool.market, MARKET_FEE), u64::from(fee), "the reservation has the fee");
        let out = world.graduates(&g, 2 * DEPTH);
        measured(&format!("graduation at {fee} basis points"), &out);

        // Both sides pay the fee on what they open and nothing on what they close, into the market's reward.
        let quantity = world.word(g.pool.matcher, 224) / 2;
        let alice = world.trader("alice", g.pool, 100_000_000);
        let one = trading_fee(quantity, PRICE, fee.into());
        let money = |world: &World, portfolio: Address| world.word(portfolio, 104) + world.word(portfolio, 112);
        let (mine, pools) = (money(&world, alice.portfolio), money(&world, g.pool.portfolio));
        alice.trades(&mut world, true, false, quantity);
        let difference = (u128::from(quantity) * u128::from(world.word(g.pool.matcher, 16) - PRICE)).div_ceil(1_000_000) as u64;
        assert_eq!(money(&world, alice.portfolio), mine - difference - one);
        assert_eq!(money(&world, g.pool.portfolio), pools + difference - one);
        assert_eq!(world.word(g.pool.market, 400), 2 * one, "the market's reward");
        alice.trades(&mut world, false, true, quantity);
        assert_eq!((world.contracts(&g.pool), world.word(g.pool.market, 400)), ((0, 0), 2 * one));
        assert!(world.sim.conserves(quote()));
    }
}

/// A market with another fee than its curve does not start, whether the fee was changed behind the Wrapper or by it.
#[test]
fn a_market_with_another_fee_does_not_start() {
    let path = changed_build("trading_fee");
    for fee in [10, 1_000] {
        let site = site_at(fee);
        let world = World::reserved_for(&site, &[]);
        let g = world.graduation_of(site, 7);
        for other in [0, 9, 10, 999, 1_000, 1_001, u64::from(fee) + (1 << 16)] {
            if other == u64::from(fee) { continue; }
            let mut world = world.clone();
            world.patch_u64(g.pool.market, MARKET_FEE, other);
            refused(&world, &g.ixs(), &[], "Verifier", MARKET_PARAMETERS);
        }
        let faulty = World::reserved_for(&site, &[("WRAPPER", &path)]);
        assert_eq!(faulty.word(g.pool.market, MARKET_FEE), u64::from(fee) - 1);
        let ixs = faulty.graduation_of(site, 7).ixs();
        caught_by_refusal("trading_fee", &send(&mut faulty.clone(), &[], &ixs), "Verifier", MARKET_PARAMETERS);
    }
}

/// The Verifier by itself: another fee or another capital in its data than in the accounts, and a fee outside the range
/// that both name.
#[test]
fn the_verifier_compares_the_fee_and_the_capital() {
    let mut world = World::reserved();
    let g = world.graduation();
    let call = world.asserts(&g);
    accepted(&mut world.clone(), &[call.clone()], &[]);
    let names = |fee: u16| edited(&call, |data, _| put(data, NAMED_FEE, &fee.to_le_bytes()));
    refused(&world, &[names(OTHER_FEE.trading_fee)], &[], "Verifier", MARKET_PARAMETERS);
    for (fee, taken) in [(0, false), (9, false), (10, true), (500, true), (1_000, true), (1_001, false), (u16::MAX, false)] {
        let mut world = world.clone();
        world.patch_u64(g.pool.market, MARKET_FEE, fee.into());
        if taken { accepted(&mut world, &[names(fee)], &[]); } else { refused(&world, &[names(fee)], &[], "Verifier", MARKET_PARAMETERS); }
    }
    let capital = world.word(g.pool.portfolio, 104);
    for other in [capital - 1, capital + 1] {
        let ix = edited(&call, |data, _| put(data, NAMED_CAPITAL, &other.to_le_bytes()));
        refused(&world, &[ix.clone()], &[], "Verifier", PORTFOLIO_CAPITAL);
    }
    // With the portfolio changed as well, the first capacity is that of another capital.
    for other in [capital - 1_000, capital + 1_000] {
        let ix = edited(&call, |data, _| put(data, NAMED_CAPITAL, &other.to_le_bytes()));
        let mut world = world.clone();
        world.patch_u64(g.pool.portfolio, 104, other);
        refused(&world, &[ix], &[], "Verifier", BASE_CAPACITY);
    }
}

/// The capital is the reserve and what pot and pool part add: portfolio, vault, first capacity and the matcher's ceiling all
/// have it, at both ends of the fee.
#[test]
fn a_market_starts_with_the_capital_that_was_paid() {
    for fee in [10, 1_000] {
        for extra in [0, 1, 40_000_001, RESERVE, 3 * RESERVE] {
            let site = site_at(fee);
            let mut world = World::reserved_with_capital(&site, &[], extra);
            let g = world.graduation_of(site, 7);
            let named = world.terms_of(&site, 2 * DEPTH);
            assert_eq!((named.capital, named.buffer), (RESERVE + extra, BUFFER));
            let out = world.graduates(&g, 2 * DEPTH);
            measured(&format!("graduation at {fee} basis points with {extra} more capital"), &out);
            assert!(out.bytes <= 1_232);
            trade_and_close(&mut world, &g);
            assert!(world.sim.conserves(quote()));
        }
    }
}

/// The record and the receiver have to name the same capital, and the first capacity is that of the capital paid.
#[test]
fn a_market_does_not_start_with_another_capital() {
    for fault in ["curve_names_more", "curve_names_less"] {
        let path = changed_build(fault);
        for extra in [0, 1, 40_000_000] {
            let world = World::reserved_with_capital(&site_a(), &[("CURVE", &path)], extra);
            caught_by_refusal(fault, &send(&mut world.clone(), &[], &world.graduation().ixs()), "Wrapper", RECEIVED);
        }
    }
    for (fault, program, code) in [("base_reserve", "Verifier", BASE_CAPACITY), ("capital", "Wrapper", 1410)] {
        let path = changed_build(fault);
        let world = World::reserved_with_capital(&site_a(), &[("WRAPPER", &path)], 40_000_000);
        caught_by_refusal(fault, &send(&mut world.clone(), &[], &world.graduation().ixs()), program, code);
    }
    // With neither pot nor pool part both words are the same: the build is loaded and nothing is caught.
    let path = changed_build("base_reserve");
    let mut world = World::reserved_with_capital(&site_a(), &[("WRAPPER", &path)], 0);
    let g = world.graduation();
    world.graduates(&g, 2 * DEPTH);
}
