// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The released line in the states where one step is not enough: a pool on either side, a cut side, a settlement that
// needs refreshes, a market that is gone, a loss above the money and a gain that waits for the loser.

/// Offsets of a released market.
const OI_LONG: usize = 208;
const RAW_LONG: usize = 224;

impl Released {
    /// A second coin's released market, in which Tom goes long too.
    fn opens_second(&mut self, part: u64) -> (Pool, Pool) {
        let p = self.pool;
        let spare = World { sim: self.world.sim.clone() };
        let mut world = std::mem::replace(&mut self.world, spare).full_at(&site_b());
        let second = world.graduation_of(site_b());
        world.must(&second.ixs(), &[]);
        let q = second.pool;
        world.next_round(&q, world.shown(&q));
        world.crank(&q);
        world.next_round(&p, world.shown(&p));
        let mark = world.mark(&q);
        let data = [&[23, 1, 0, 1][..], &(world.largest(&q) / part).to_le_bytes(), &(mark + mark / 20).to_le_bytes()].concat();
        let context = key_at(&world.data(q.portfolio), 112);
        let accounts = vec![w(dex()), w(portfolio_of("tom")), rs(at("tom")), w(q.portfolio), r(matcher_program()), w(context), w(q.market), r(q.price()), r(p.market)];
        let refresh = core_ix(vec![10, 0], vec![w(dex()), w(p.market), w(portfolio_of("tom"))]);
        world.must(&[compute_limit(1_400_000), refresh, core_ix(data, accounts)], &[&wallet("tom")]);
        self.world = world;
        (p, q)
    }
    fn closes(&mut self, user: &str, amount: Option<u64>) {
        let row = self.row(user, "position").expect("the position");
        assert_eq!(row["send"], "close", "{row}");
        let mut args = serde_json::json!({ "portfolio": row["portfolio"], "limit": "1" });
        if let Some(amount) = amount { args["amount"] = amount.to_string().into(); }
        self.sends(user, "close", args);
    }
    fn raw(&self, user: &str) -> u64 { self.world.open_position(&self.pool, portfolio_of(user)).map_or(0, |leg| leg.raw) }
    /// Uma sells `times` what Tom holds to the pool.
    fn uma_sells(&mut self, amount: u64) {
        let pool = self.pool;
        self.world.trader("uma", 1_000 * USDC);
        self.world.next_round(&pool, self.world.shown(&pool));
        self.world.crank(&pool);
        self.world.trade(&pool, "uma", false, amount);
    }
}

#[test]
fn a_released_close_takes_the_way_that_the_pool_side_allows() {
    // Flat first, then on the holder's own side.
    for times in [1, 2] {
        let mut released = holds(1);
        let held = released.raw("tom");
        released.uma_sells(held * times);
        // What is read before signing is the holder's sale, also where the pool takes the position over.
        let row = released.row("tom", "position").expect("the position");
        let args = serde_json::json!({ "portfolio": row["portfolio"], "limit": "7", "maxRent": "100000000" });
        let told = released.asked("tom", "close", &args);
        let order = told["summary"].as_array().and_then(|steps| steps.iter().find(|step| !step["orders"].is_null()))
            .unwrap_or_else(|| panic!("{told}"))["orders"][0].clone();
        assert_eq!(order["side"], "sells", "{order}");
        released.closes("tom", None);
        assert_eq!(released.raw("tom"), 0);
    }
}

#[test]
fn a_released_close_into_a_flat_pool_has_its_own_size_limit() {
    let mut released = holds(3);
    let held = released.raw("tom");
    released.uma_sells(held);
    let row = released.row("tom", "position").expect("the position");
    let takes = figure(&row["takes"]);
    assert!(takes > 0 && takes < held, "{row}");
    released.closes("tom", Some(takes));
    assert_eq!(released.raw("tom"), held - takes);
}

/// A side that was cut: the market counts more raw units than contracts. The fill changes the ratio, and the assertion
/// behind it is that of the units that Core leaves.
#[test]
fn a_released_close_of_a_cut_side_binds_what_core_leaves() {
    for (more, amount) in [(3, 1u64), (2, 1), (3, 2), (2, 2)] {
        let mut released = holds(1);
        let (market, held) = (released.pool.market, released.raw("tom"));
        let contracts = released.world.u(market, OI_LONG);
        released.world.patch_u64(market, RAW_LONG, contracts + contracts / more);
        let effective = u64::try_from(u128::from(held) * u128::from(contracts) / u128::from(contracts + contracts / more)).unwrap();
        let row = released.row("tom", "position").expect("the position");
        assert_eq!(figure(&row["amount"]), effective, "{row}");
        released.closes("tom", Some(amount));
        let units = (u128::from(amount) * u128::from(contracts + contracts / more)).div_ceil(u128::from(contracts));
        assert_eq!(released.raw("tom"), held - u64::try_from(units).unwrap(), "{more} {amount}");
    }
}

#[test]
fn a_released_fill_of_less_than_the_named_amount_is_not_signed() {
    let mut released = holds(1);
    let (market, held) = (released.pool.market, released.raw("tom"));
    released.uma_sells(held - 1);
    let contracts = released.world.u(market, OI_LONG);
    released.world.patch_u64(market, RAW_LONG, contracts + contracts / 3);
    let row = released.row("tom", "position").expect("the position");
    let why = released.declined("tom", "close", serde_json::json!({ "portfolio": row["portfolio"], "limit": "1", "amount": "2" }));
    assert!(why.contains("takes 1 of these 2"), "{why}");
}

#[test]
fn released_locked_shares_are_settled_with_the_refreshes_in_front() {
    // One unit of the pool's position stays open, a slot passes: the pool's portfolio has to be refreshed first.
    let (sim, _) = graduated();
    let mut released = locks(sim, false);
    let held = released.raw("tom");
    released.closes("tom", Some(held - 1));
    released.world.pass(1);
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!(row["send"], "settle-locked", "{row}");
    released.sends("alice", "settle-locked", serde_json::json!({}));
    // A flat pool, a fresh round that no one has brought to the market.
    let (sim, _) = graduated();
    let mut released = locks(sim, false);
    released.closes("tom", None);
    released.later(287);
    let pool = released.pool;
    released.world.next_round(&pool, released.world.shown(&pool));
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!(row["send"], "settle-locked", "{row}");
    released.sends("alice", "settle-locked", serde_json::json!({}));
}

#[test]
fn released_locked_shares_are_told_after_core_has_closed_the_market() {
    let (sim, _) = graduated();
    let mut released = locks(sim, true);
    let pool = released.pool;
    released.world.wind_down(&pool);
    released.world.resolve(&pool, &[]);
    released.world.must(&[released.world.ix_settle_fees(&pool)], &[]);
    released.closes_market("alice");
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!(row["send"], "settle-locked", "{row}");
    released.sends("alice", "settle-locked", serde_json::json!({}));
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!(row["send"], "collect-locked", "{row}");
    released.sends("alice", "collect-locked", serde_json::json!({}));
}

#[test]
fn a_released_loss_in_one_of_two_markets_is_cleared_with_the_other_refreshed() {
    // A small position in the other market: what it keeps back does not cover the loss of the large one.
    let mut released = holds(3);
    let (p, q) = released.opens_second(16);
    let row = released.row("tom", "free trading money").expect("free money");
    released.sends("tom", "withdraw", serde_json::json!({ "portfolio": row["portfolio"] }));
    released.world.market_at(&p, released.world.shown(&p) * 65 / 100);
    released.world.wind_down(&p);
    // The other market has a price that the portfolio has not taken.
    released.world.next_round(&q, released.world.shown(&q) * 101 / 100);
    released.world.crank(&q);
    let rows = released.told("tom");
    let row = rows.iter().find(|row| row["market"] == p.market.to_string()).expect("the position");
    assert_eq!(row["send"], "clear", "{row}");
    let portfolio = portfolio_of("tom");
    let accounts = vec![w(dex()), w(p.market), w(portfolio), r(q.market)];
    let alone = send_by(&mut released.world.clone(), &wallet("tom"), &[], &[compute_limit(1_400_000), core_ix(vec![13], accounts)]);
    assert!(!alone.accepted && alone.error.contains("Custom(122)"), "clearing without the other refresh: {}", alone.error);
    released.sends("tom", "clear", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert!(released.world.open_position(&p, portfolio_of("tom")).is_none());
}

/// Tom wins while Uma's loss is not settled: his gain waits for a refresh of her portfolio, which anyone sends.
#[test]
fn a_released_gain_that_waits_for_the_loser_is_told_and_paid() {
    let mut released = holds(1);
    let held = released.raw("tom");
    released.uma_sells(held);
    let pool = released.pool;
    released.world.market_at(&pool, released.world.shown(&pool) * 110 / 100);
    released.closes("tom", None);
    let row = released.row("tom", "unpaid gain").expect("the gain");
    let owed = figure(&row["amount"]);
    assert!(owed > 0 && row["send"] == "refresh", "{row}");
    assert!(released.row("tom", "position").is_none(), "no position of no contract");
    released.sends("tom", "refresh", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert!(released.row("tom", "unpaid gain").is_none());
    let cash = released.cash("tom");
    let row = released.row("tom", "free trading money").expect("free money");
    let free = figure(&row["amount"]);
    released.sends("tom", "withdraw", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert_eq!(released.cash("tom") - cash, free);
    assert!(free > owed, "the gain is in it: {free} {owed}");
}

/// Two winners and two losers: the gain waits until both losses are settled, so status names one loser after the other.
#[test]
fn a_released_gain_behind_two_losers_is_paid_one_refresh_after_the_other() {
    let (sim, _) = graduated();
    let mut released = Released { world: World { sim }, pool: Pool::new(site_a(), 1) };
    let pool = released.pool;
    for user in ["vera", "walt", "tom", "uma"] { released.world.trader(user, 20 * USDC); }
    released.world.pass(1);
    released.world.next_round(&pool, released.world.shown(&pool));
    released.world.crank(&pool);
    for (user, buys) in [("vera", true), ("walt", false), ("tom", true), ("uma", false)] { released.world.trade(&pool, user, buys, 100_000); }
    released.world.market_at(&pool, released.world.shown(&pool) * 110 / 100);
    released.world.refresh(&pool, portfolio_of("vera"));
    released.closes("tom", None);
    let owed = figure(&released.row("tom", "unpaid gain").expect("the gain")["amount"]);
    let (capital, cash) = (released.capital("tom"), released.cash("tom"));
    let mut named = vec![];
    while let Some(row) = released.row("tom", "unpaid gain") {
        assert_eq!(row["send"], "refresh", "{row}");
        assert!(!named.contains(&row["portfolio"]) && named.len() < 3, "{row} after {named:?}");
        assert_eq!(row["state"].as_str().unwrap().contains("1 more"), named.is_empty(), "{row}");
        named.push(row["portfolio"].clone());
        released.sends("tom", "refresh", serde_json::json!({ "portfolio": row["portfolio"] }));
    }
    assert_eq!(named.len(), 2);
    released.withdraws("tom");
    assert_eq!(released.cash("tom") - cash, capital + owed);
}

/// The refusal of a settlement names its own cause: a price that is too old asks for a price, not for a smaller position.
#[test]
fn a_released_settlement_refused_for_its_price_asks_for_a_price() {
    let (sim, _) = graduated();
    let mut released = locks(sim, false);
    let pool = released.pool;
    let held = released.raw("tom");
    released.closes("tom", Some(held - 1));
    released.older_than_the_minute();
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!(row["waits"]["code"], 1433, "{row}");
    let reason = row["waits"]["reason"].as_str().unwrap();
    assert!(reason.contains("newer published price") && !reason.contains("smaller"), "{row}");
    released.world.next_round(&pool, released.world.shown(&pool));
    released.world.crank(&pool);
    assert_eq!(released.row("alice", "locked shares").expect("the lot")["send"], "settle-locked");
}
