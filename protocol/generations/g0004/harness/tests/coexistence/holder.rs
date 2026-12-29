// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A holder of the released line leaves with the key: the open position, the free trading money and the locked shares.
// No keeper acts; every step is the one `status` names, and every balance is read back from the programs' accounts.

/// Tom is long by `times` the pool's usual quantity, and his price is the last that anyone published.
fn holds(times: u64) -> Released {
    let (sim, _) = graduated();
    let mut world = World { sim };
    let p = Pool::new(site_a(), 1);
    world.trader("tom", 1_000 * USDC);
    world.pass(1);
    world.next_round(&p, world.shown(&p));
    world.crank(&p);
    let quantity = world.largest(&p) * times;
    world.trade(&p, "tom", true, quantity);
    Released { world, pool: p }
}

fn figure(value: &serde_json::Value) -> u64 {
    value.as_str().and_then(|text| text.parse().ok()).unwrap_or_else(|| panic!("no figure: {value}"))
}

impl Released {
    fn row(&self, user: &str, holding: &str) -> Option<serde_json::Value> { self.told(user).into_iter().find(|row| row["holding"] == holding) }
    fn later(&mut self, slots: u64) {
        let (slot, now) = self.world.now();
        self.world.clock(slot + slots, now + generation_4_harness::seconds_of(slots));
    }
    /// Past the 60 seconds of a publication and within the 286 slots of a market's last update: the two limits alone.
    fn older_than_the_minute(&mut self) {
        let (slot, now) = self.world.now();
        self.world.clock(slot + 200, now + 80);
    }
    fn capital(&self, user: &str) -> u64 { self.world.u(portfolio_of(user), pfl::CAPITAL) }
    /// What the client shows of the command's own instruction before anything is signed: the last one.
    fn shown(&self, user: &str, command: &str, mut args: serde_json::Value) -> serde_json::Value {
        args["userQuote"] = quote_of(user).to_string().into();
        args["maxRent"] = "100000000".into();
        let told = self.asked(user, command, &args);
        told["summary"].as_array().and_then(|steps| steps.last()).unwrap_or_else(|| panic!("{command}: {told}")).clone()
    }
    fn asked(&self, user: &str, command: &str, args: &serde_json::Value) -> serde_json::Value {
        let (slot, now) = self.world.now();
        let (rent_base, rent_per_byte) = self.world.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        client::ask(&self.world.sim, node, &self.site(), &wallet(user), Some(command), args)
    }
    /// Why the command is not built.
    fn declined(&self, user: &str, command: &str, args: serde_json::Value) -> String {
        let told = self.asked(user, command, &args);
        told["error"].as_str().unwrap_or_else(|| panic!("{command} was built: {told}")).to_string()
    }
    /// The free money that status names is what arrives, and Core keeps none of it.
    fn withdraws(&mut self, user: &str) {
        let row = self.row(user, "free trading money").expect("free money");
        assert_eq!(row["send"], "withdraw", "{row}");
        let (free, cash) = (figure(&row["amount"]), self.cash(user));
        assert!(free > 0 && free <= self.capital(user) + self.world.u(portfolio_of(user), pfl::LOCKED) + free);
        let args = serde_json::json!({ "portfolio": row["portfolio"] });
        assert_eq!(figure(&self.shown(user, "withdraw", args.clone())["usdcBaseUnits"]), free);
        self.sends(user, "withdraw", args);
        assert_eq!(self.cash(user) - cash, free, "the amount told and the amount paid");
        assert_eq!(self.capital(user), 0);
    }
}

#[test]
fn a_released_position_and_its_money_leave_with_the_key() {
    let mut released = holds(1);
    let row = released.row("tom", "position").expect("the position");
    assert_eq!((row["send"].as_str(), row["side"].as_str()), (Some("close"), Some("long")), "{row}");
    let portfolio = row["portfolio"].clone();
    // Two minutes without a price: the released pool takes no order, and status says so.
    released.later(generation_4_harness::slots_in(120));
    let old = released.row("tom", "position").expect("the position");
    assert!(old["send"].is_null() && old["waits"]["reason"].as_str().is_some_and(|why| why.contains("older than the minute")), "{old}");
    let why = released.declined("tom", "close", serde_json::json!({ "portfolio": portfolio, "limit": "1" }));
    assert!(why.contains("older than the minute"), "{why}");
    let pool = released.pool;
    released.world.next_round(&pool, released.world.shown(&pool));
    released.world.crank(&pool);
    let why = released.declined("tom", "close", serde_json::json!({ "portfolio": portfolio }));
    assert!(why.contains("--limit"), "{why}");
    let why = released.declined("tom", "close", serde_json::json!({ "portfolio": portfolio, "limit": u64::MAX.to_string() }));
    assert!(why.contains("refuses this close"), "a sale below the named price: {why}");
    let told = released.asked("tom", "close", &serde_json::json!({ "portfolio": portfolio, "limit": "7", "maxRent": "100000000" }));
    let order = told["summary"].as_array().and_then(|steps| steps.iter().find(|step| !step["orders"].is_null())).unwrap_or_else(|| panic!("{told}"))["orders"][0].clone();
    assert_eq!((order["side"].as_str(), figure(&order["worstPrice"])), (Some("sells"), 7), "{order}");
    released.sends("tom", "close", serde_json::json!({ "portfolio": portfolio, "limit": "1" }));
    assert!(released.world.open_position(&released.pool, portfolio_of("tom")).is_none());
    // The money leaves at an old price.
    released.later(5_000);
    released.withdraws("tom");
}

#[test]
fn a_released_position_that_the_pool_cannot_take_in_full_leaves_in_parts() {
    let mut released = holds(3);
    let mut parts = 0;
    while let Some(row) = released.row("tom", "position").filter(|row| row["amount"] != "0") {
        assert_eq!(row["send"], "close", "{row}");
        let args = |amount: &serde_json::Value| serde_json::json!({ "portfolio": row["portfolio"], "limit": "1", "amount": amount });
        let amount = if row["takes"].is_null() { row["amount"].clone() } else {
            let why = released.declined("tom", "close", args(&row["amount"]));
            assert!(why.contains("name --amount"), "{why}");
            row["takes"].clone()
        };
        released.sends("tom", "close", args(&amount));
        parts += 1;
        assert!(parts < 8);
    }
    assert!(parts > 1, "the whole position was taken at once");
    released.withdraws("tom");
}

#[test]
fn a_position_in_a_released_market_that_wound_down_leaves() {
    let mut released = holds(1);
    let pool = released.pool;
    released.world.market_at(&pool, released.world.shown(&pool) * 110 / 100);
    released.later(9_001);
    let (cash, capital) = (released.cash("tom"), released.capital("tom"));
    let mut done = vec![];
    for _ in 0..12 {
        let rows = released.told("tom");
        let Some(row) = rows.iter().find(|row| row["holding"] == "position").or_else(|| rows.iter().find(|row| row["holding"] == "free trading money")) else { break };
        let (command, portfolio) = match row["blockers"].as_array().and_then(|blockers| blockers.first()) {
            Some(blocker) => (blocker["command"].clone(), blocker["portfolio"].clone()),
            None => (row["send"].clone(), row["portfolio"].clone()),
        };
        let command = command.as_str().unwrap_or_else(|| panic!("stuck after {done:?}: {row}")).to_string();
        let args = if ["wind-down", "resolve"].contains(&command.as_str()) { serde_json::json!({}) } else { serde_json::json!({ "portfolio": portfolio }) };
        released.sends("tom", &command, args);
        done.push(command);
    }
    assert_eq!((done.first().map(String::as_str), done.last().map(String::as_str)), (Some("wind-down"), Some("withdraw")), "{done:?}");
    assert!(done.iter().any(|command| command == "claim") && done.iter().any(|command| command == "resolve"), "{done:?}");
    assert!(released.cash("tom") - cash > capital && released.capital("tom") == 0, "the gain is paid too: {done:?}");
}

#[test]
fn released_locked_shares_are_collected_once_they_can_be_paid() {
    let (sim, _) = graduated();
    let mut released = locks(sim, false);
    // The price falls: the pool has a gain that is not paid yet, a part of which is the lot's.
    let pool = released.pool;
    released.world.market_at(&pool, released.world.shown(&pool) * 98 / 100);
    let row = released.row("alice", "locked shares").expect("the lot");
    assert!(row["send"].is_null() && row["waits"]["reason"].is_string(), "{row}");
    let why = released.declined("alice", "collect-locked", serde_json::json!({}));
    assert!(why.contains("no settled lot"), "{why}");
    // Tom leaves; with the pool flat again the lot can be paid.
    let position = released.row("tom", "position").expect("the position");
    released.sends("tom", "close", serde_json::json!({ "portfolio": position["portfolio"], "limit": "1" }));
    // The pool is flat: the lot is paid at a price of up to two minutes, which the pool itself no longer trades at.
    released.later(1_000);
    let old = released.row("alice", "locked shares").expect("the lot");
    assert_eq!((old["send"].as_str(), old["waits"]["code"].as_u64()), (None, Some(1471)), "{old}");
    assert!(old["waits"]["reason"].as_str().is_some_and(|why| why.contains("newer published price")), "{old}");
    released.world.next_round(&pool, released.world.shown(&pool));
    released.world.crank(&pool);
    released.older_than_the_minute();
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!(row["send"], "settle-locked", "{row}");
    let pays = figure(&row["pays"]);
    released.sends("alice", "settle-locked", serde_json::json!({}));
    released.later(20_000);
    let row = released.row("alice", "locked shares").expect("the lot");
    assert_eq!((row["send"].as_str(), figure(&row["pays"])), (Some("collect-locked"), pays), "{row}");
    let cash = released.cash("alice");
    assert_eq!(figure(&released.shown("alice", "collect-locked", serde_json::json!({}))["usdcBaseUnits"]), pays);
    released.sends("alice", "collect-locked", serde_json::json!({}));
    assert_eq!(released.cash("alice") - cash, pays);
    assert!(pays > 0 && released.row("alice", "locked shares").is_none());
}

/// Free money leaves while the position is open and its loss is not yet taken: the amount is that after the refresh.
#[test]
fn released_free_money_leaves_beside_an_open_position() {
    let mut released = holds(1);
    let pool = released.pool;
    released.world.market_at(&pool, released.world.shown(&pool) * 98 / 100);
    let stored = released.capital("tom");
    let row = released.row("tom", "free trading money").expect("free money");
    let (free, cash) = (figure(&row["amount"]), released.cash("tom"));
    assert!(free < stored, "the loss is taken first: {free} of {stored}");
    released.sends("tom", "withdraw", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert_eq!(released.cash("tom") - cash, free);
    // What stays is the margin of the position: none of it is offered again.
    let row = released.row("tom", "free trading money").expect("the margin");
    assert!(row["send"].is_null() && released.capital("tom") > 0, "{row}");
    assert!(released.world.open_position(&pool, portfolio_of("tom")).is_some());
}

/// A position whose loss is above its money: the released programs let nobody sell it, and after the end of the market
/// the holder clears it alone.
#[test]
fn a_released_position_under_water_is_named_and_cleared_after_the_end() {
    let mut released = holds(1);
    let pool = released.pool;
    // Tom takes out all but the margin of the position, and the price falls by more than the margin.
    let row = released.row("tom", "free trading money").expect("free money");
    released.sends("tom", "withdraw", serde_json::json!({ "portfolio": row["portfolio"] }));
    released.world.market_at(&pool, released.world.shown(&pool) * 65 / 100);
    let row = released.row("tom", "position").expect("the position");
    assert!(row["send"].is_null() && row["waits"]["code"] == 107, "{row}");
    let why = released.declined("tom", "close", serde_json::json!({ "portfolio": row["portfolio"], "limit": "1" }));
    assert!(why.contains("cannot bear its loss"), "{why}");
    released.later(9_001);
    let row = released.row("tom", "position").expect("the position");
    assert_eq!(row["send"], "wind-down", "{row}");
    released.sends("tom", "wind-down", serde_json::json!({}));
    let row = released.row("tom", "position").expect("the position");
    assert_eq!(row["send"], "clear", "{row}");
    released.sends("tom", "clear", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert!(released.world.open_position(&pool, portfolio_of("tom")).is_none());
}

/// A command is named only where it passes: a wallet that cannot pay the fee is told so, not told to send.
#[test]
fn a_released_command_is_named_only_where_it_passes() {
    let mut released = holds(1);
    let row = released.row("tom", "position").expect("the position");
    released.sends("tom", "close", serde_json::json!({ "portfolio": row["portfolio"], "limit": "1" }));
    let tom = at("tom");
    let held = released.world.sim.get_account(&tom).expect("tom");
    released.world.sim.set_account(tom, Account { lamports: 1, ..held });
    let row = released.row("tom", "free trading money").expect("free money");
    assert!(row["send"].is_null() && row["waits"]["reason"].as_str().is_some_and(|why| why.contains("refused now")), "{row}");
}

/// Positions of two coins in one portfolio: each command takes the other market along, and a position of another coin is
/// left to that coin's configuration.
#[test]
fn a_released_portfolio_in_two_markets_leaves_from_one_of_them() {
    let mut released = holds(1);
    let (p, q) = released.opens_second(1);
    let rows: Vec<_> = released.told("tom").into_iter().filter(|row| row["holding"] == "position").collect();
    let other = rows.iter().find(|row| row["market"] == q.market.to_string()).expect("the other coin");
    assert!(other["send"].is_null() && other["waits"]["reason"].as_str().is_some_and(|why| why.contains("another coin")), "{other}");
    let row = rows.iter().find(|row| row["market"] == p.market.to_string()).expect("this coin");
    assert_eq!(row["send"], "close", "{row}");
    released.sends("tom", "close", serde_json::json!({ "portfolio": row["portfolio"], "limit": "1" }));
    assert!(released.world.open_position(&p, portfolio_of("tom")).is_none());
    assert!(released.world.open_position(&q, portfolio_of("tom")).is_some());
    let row = released.row("tom", "free trading money").expect("free money");
    let (free, cash) = (figure(&row["amount"]), released.cash("tom"));
    released.sends("tom", "withdraw", serde_json::json!({ "portfolio": row["portfolio"] }));
    assert_eq!(released.cash("tom") - cash, free);
}
