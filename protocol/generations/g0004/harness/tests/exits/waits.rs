// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A wait is told only after the steps that anyone can send were tried: a price update in front of a settlement, and a
// loser's refresh in front of a winner's gain.

/// A round that nobody has brought to the market: the settlement takes it there itself.
#[test]
fn locked_shares_are_settled_with_the_price_update_in_front() {
    let stopped = Stopped::new();
    let p = stopped.p;
    let coin = Coin { pool: p };
    let mut world = stopped.world.clone();
    world.later(OLD);
    assert_eq!(world.told(coin, "alice"), ["locked shares: - waits 1471"]);
    let mark = world.mark(&p);
    world.next_round(&p, mark);
    assert_eq!(world.told(coin, "alice"), ["locked shares: settle-locked"]);
    world.does(coin, "alice", "settle-locked", serde_json::json!({}));
}

/// Vera wins while Walt's loss is not settled: her gain waits for a refresh of his portfolio, which anyone sends.
#[test]
fn a_gain_that_waits_for_the_loser_is_told_and_paid() {
    let (mut world, p, _) = two_markets();
    let coin = Coin { pool: p };
    for user in ["vera", "walt"] { world.trader(user, 1_000 * USDC); }
    world.priced(&p);
    let quantity = world.largest(&p) / 8;
    world.trade(&p, "vera", true, false, quantity);
    world.trade(&p, "walt", false, false, quantity);
    let up = world.mark(&p) * 11 / 10;
    world.mark_to(&p, up);
    world.refresh(&p, p.portfolio);
    world.does(coin, "vera", "close", serde_json::json!({ "portfolio": portfolio_of("vera").to_string(), "limit": "1" }));
    let rows = world.holdings(coin, "vera");
    let row = rows.iter().find(|row| row["holding"] == "unpaid gain").unwrap_or_else(|| panic!("{rows:?}"));
    assert_eq!((row["send"].as_str(), row["portfolio"].as_str()), (Some("refresh"), Some(portfolio_of("walt").to_string().as_str())), "{row}");
    assert!(number(&row["amount"]) > 0);
    world.does(coin, "vera", "refresh", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert!(world.told(coin, "vera").iter().all(|row| !row.starts_with("unpaid gain")));
}

#[test]
fn a_gain_behind_two_losers_is_paid_one_refresh_after_the_other() {
    let (mut world, p, _) = two_markets();
    let coin = Coin { pool: p };
    for user in ["vera", "walt", "tom", "uma"] { world.trader(user, 1_000 * USDC); }
    world.priced(&p);
    let quantity = world.largest(&p) / 16;
    for (user, buys) in [("vera", true), ("walt", false), ("tom", true), ("uma", false)] { world.trade(&p, user, buys, false, quantity); }
    let up = world.mark(&p) * 11 / 10;
    world.mark_to(&p, up);
    world.refresh(&p, p.portfolio);
    world.refresh(&p, portfolio_of("vera"));
    let tom = portfolio_of("tom");
    world.does(coin, "tom", "close", serde_json::json!({ "portfolio": tom.to_string(), "limit": "1" }));
    let owed = world.position(&p, tom).expect("a gain that waits").profit;
    let capital = world.u(tom, pfl::CAPITAL);
    let mut named: Vec<serde_json::Value> = vec![];
    while let Some(row) = world.holdings(coin, "tom").into_iter().find(|row| row["holding"] == "unpaid gain") {
        assert_eq!((row["send"].as_str(), number(&row["amount"])), (Some("refresh"), owed), "{row}");
        assert!(!named.contains(&row["portfolio"]) && named.len() < 3, "{row} after {named:?}");
        named.push(row["portfolio"].clone());
        world.does(coin, "tom", "refresh", serde_json::json!({ "portfolio": row["portfolio"] }));
    }
    assert!(!named.is_empty());
    assert_eq!(world.does(coin, "tom", "withdraw", serde_json::json!({ "portfolio": tom.to_string() })), capital + owed);
}
