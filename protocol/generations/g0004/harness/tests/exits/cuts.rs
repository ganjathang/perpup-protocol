// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Full exits from a side that a liquidation cut, so that a position's units differ from its worth, and a market that
// nobody touched for longer than the age limit of a price.

/// Sue and Tom are long, Una short, Ida short by the smallest quantity. Tom's long on little money is liquidated: the
/// short side is cut to about what Sue holds.
fn cut_side() -> (World, Pool, u64) {
    let (mut world, p) = traded(&[("tom", 9 * USDC + more_fee(FIRST_FILL * 3 / 4)), ("sue", 1_000 * USDC), ("una", 1_000 * USDC), ("ida", 1_000 * USDC)]);
    let coin = Coin { pool: p };
    let size = world.capacity(&p);
    world.opens(&p, "sue", true, size / 4);
    world.opens(&p, "tom", true, size - size / 4);
    world.opens(&p, "una", false, size / 8);
    world.opens(&p, "ida", false, 1);
    world.mark_to(&p, world.mark(&p) * 60 / 100);
    world.does(coin, "tom", "liquidate", serde_json::json!({ "portfolio": portfolio_of("tom").to_string() }));
    (world, p, size / 8)
}

#[test]
fn a_position_on_a_cut_side_is_closed_in_full() {
    let (mut world, p, _) = cut_side();
    let coin = Coin { pool: p };
    let una = portfolio_of("una");
    world.priced(&p);
    let (units, worth) = (world.open_position(&p, una).expect("short").raw, world.contracts_told(coin, "una"));
    assert!(worth > 0 && worth < units, "{worth} of {units}");
    world.does(coin, "una", "close", serde_json::json!({ "portfolio": una.to_string(), "limit": "1000000000000" }));
    assert!(world.open_position(&p, una).is_none());
    assert!(world.holdings(coin, "una").iter().all(|h| h["state"] != "position, market active" || h["waits"]["code"].is_null() && h["send"].is_null()));
    let gain = world.position(&p, una).map_or(0, |l| l.profit);
    let capital = world.u(una, pfl::CAPITAL);
    let got = world.does(coin, "una", "withdraw", serde_json::json!({ "portfolio": una.to_string() }));
    assert_eq!((got, world.u(una, pfl::CAPITAL)), (capital, 0));
    assert!(gain > 0, "the short gained by the fall");
    {
        world.later(STALE_SLOTS);
        world.ends(coin, "bob");
        let (num, den) = (world.u(p.market, mkt::RES_NUM), world.u(p.market, mkt::RES_DEN));
        world.does(coin, "una", "claim", serde_json::json!({ "portfolio": una.to_string() }));
        assert_eq!(world.u(una, pfl::CAPITAL), part(gain, num, den));
        let got = world.does(coin, "una", "withdraw", serde_json::json!({ "portfolio": una.to_string() }));
        assert_eq!((got, world.u(una, pfl::CAPITAL)), (part(gain, num, den), 0));
    }
    assert!(world.holdings(coin, "una").iter().all(|h| h["portfolio"] != una.to_string()), "{:?}", world.holdings(coin, "una"));
}

#[test]
fn a_position_that_is_worth_nothing_is_cleared_not_sold() {
    let (mut world, p, _) = cut_side();
    let coin = Coin { pool: p };
    let ida = portfolio_of("ida");
    world.priced(&p);
    assert_eq!(world.open_position(&p, ida).expect("short").raw, 1);
    assert_eq!(world.contracts_told(coin, "ida"), 0);
    let row = world.row(coin, "ida", "position");
    assert_eq!(row["send"], "clear", "{row}");
    world.declines(coin, "ida", "close", serde_json::json!({ "portfolio": ida.to_string(), "limit": "1000000000000" }), "clear");
    world.does(coin, "ida", "clear", serde_json::json!({ "portfolio": ida.to_string() }));
    assert!(world.open_position(&p, ida).is_none());
    let capital = world.u(ida, pfl::CAPITAL);
    let got = world.does(coin, "ida", "withdraw", serde_json::json!({ "portfolio": ida.to_string() }));
    assert_eq!((got, world.u(ida, pfl::CAPITAL)), (capital, 0));
}

/// `old_price.rs` ("open a trade") shows what an opening answers by the age of the price: up to Core's staleness bound
/// it is filled at the old mark, past it the matcher refuses it. Here the market is past the bound and nobody has
/// wound it down; a wallet that is neither keeper nor holder brings the price itself and trades.
#[test]
fn a_third_party_prices_a_quiet_market_and_trades() {
    let (mut world, p) = traded(&[("zed", 100 * USDC)]);
    let size = world.capacity(&p) / 16;
    world.later(STALE_SLOTS);
    let open = |world: &World| [compute_limit(1_400_000), world.ix_trade(&p, "zed", true, false, size)];
    let trade = open(&world);
    let out = send_by(&mut world.clone(), &wallet("zed"), &[], &trade);
    assert!(!out.accepted && out.error.contains("Custom(106)"), "{}", out.error);

    let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, world.mark(&p)) };
    let mut publish = vec![];
    for venue in [1, 2] {
        let mut ixs = ix_observe(&world, &round, venue);
        ixs[1].accounts[0] = ws(at("zed"));
        publish.push(ixs.to_vec());
    }
    publish.push(vec![ix_aggregate(&round), ix_publish(p.site.mint, p.unit), world.ix_record(&p), world.ix_crank(&p)]);
    for ixs in publish {
        let out = send_by(&mut world, &wallet("zed"), &[], &ixs);
        assert!(out.accepted, "{} from {}", out.error, out.program);
    }
    let trade = open(&world);
    let out = send_by(&mut world, &wallet("zed"), &[], &trade);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    assert_eq!(world.open_position(&p, portfolio_of("zed")).map(|l| l.raw), Some(size));
}
