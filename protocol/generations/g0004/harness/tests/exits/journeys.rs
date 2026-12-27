// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// No price is published after the one that `Stopped` ends with, and nothing is sent that the holder of a key could not
// send. `old_price.rs` shows what the programs answer at each age; here the client's commands take everything out.

/// Older than the outage rule, younger than Core's staleness bound.
const OLD: u64 = 3_500;

impl World {
    fn later(&mut self, slots: u64) {
        let (slot, now) = self.now();
        self.clock(slot + slots, now + seconds_of(slots) as i64);
    }
    /// A command that pays out of the pool: the holder gains what `record` says, and the pool's `word` falls by it.
    #[track_caller]
    fn takes(&mut self, coin: Coin, user: &str, command: &str, args: serde_json::Value, word: usize, record: u64) {
        let before = self.u(coin.pool.key, word);
        assert!(record > 0);
        assert_eq!(self.does(coin, user, command, args), record, "{user} {command}");
        assert_eq!(before - self.u(coin.pool.key, word), record, "{user} {command}");
    }
    /// All the free money of the user's portfolio.
    #[track_caller]
    fn withdraws(&mut self, coin: Coin, user: &str) {
        let k = portfolio_of(user);
        let capital = self.u(k, pfl::CAPITAL);
        assert!(capital > 0, "{user}");
        // The locks cover maintenance; what they lack of the initial margin of open positions stays.
        let stays = self.u(k, pfl::IM).saturating_sub(self.u(k, pfl::LOCKED));
        let got = self.does(coin, user, "withdraw", serde_json::json!({ "portfolio": k.to_string() }));
        assert_eq!((got, self.u(k, pfl::CAPITAL)), (capital - stays, stays), "{user}");
    }
}

/// A long in the other market, beside the one the user has in the pool's.
fn also_long(world: &mut World, p: &Pool, other: &Pool, user: &str, quantity: u64) {
    let order = |quantity: u64| [&[0, 1][..], &quantity.to_le_bytes(), &1_000_000_000_000u64.to_le_bytes()].concat();
    let data = [vec![23], order(0), order(quantity)].concat();
    let ix = core_ix(data, vec![r(dex()), w(portfolio_of(user)), rs(at(user)), w(other.portfolio), r(matcher_program()), w(other.matcher),
        r(INSTRUCTIONS), w(p.market), w(other.market)]);
    let refresh = core_ix(vec![10], vec![r(dex()), w(portfolio_of(user)), w(p.market)]);
    world.refresh(other, other.portfolio);
    world.must(&[compute_limit(1_400_000), refresh, ix], &[&wallet(user)]);
}

#[test]
fn every_holding_leaves_after_the_price_stopped() {
    let stopped = Stopped::new();
    let (p, other) = (stopped.p, stopped.other);
    let (coin, second) = (Coin { pool: p }, Coin { pool: other });
    let mut world = stopped.world.clone();
    world.priced(&other);
    let quantity = world.largest(&other) / 8;
    also_long(&mut world, &p, &other, "tom", quantity);
    // The other market rises before everything stops, so that its longs are owed a gain.
    world.mark_to(&other, world.mark(&other) * 11 / 10);
    world.clock(stopped.since.0 + OLD, stopped.since.1 + seconds_of(OLD) as i64);
    assert_eq!(world.u(p.market, mkt::LAST_ORACLE), stopped.since.0);

    // Bob: a returned deposit, an owed payout and four requests that no price will execute.
    let told = world.told(coin, "bob");
    assert_eq!(told.iter().filter(|h| *h == "deposit request: collect" || *h == "redemption request: collect").count(), 2, "{told:?}");
    assert_eq!(told.iter().filter(|h| h.ends_with("request: cancel")).count(), 4, "{told:?}");
    for (holding, owed) in [("deposit request", IN), ("redemption request", world.u(p.request(at("bob"), 12), 184))] {
        let rows = world.holdings(coin, "bob");
        let row = rows.iter().find(|h| h["holding"] == holding && h["send"] == "collect").unwrap();
        assert_eq!((row["asset"].as_str(), number(&row["amount"])), (Some("USDC"), owed), "{holding}");
    }
    for nonce in [11, 12] {
        let owed = world.u(p.request(at("bob"), nonce), 184);
        world.takes(coin, "bob", "collect", serde_json::json!({ "nonce": nonce }), pol::OWED_QUOTE, owed);
    }
    for (nonce, word) in [(21, pol::PENDING_DEPOSIT), (22, pol::PENDING_REDEEM), (31, pol::PENDING_DEPOSIT), (32, pol::PENDING_REDEEM)] {
        let amount = world.u(p.request(at("bob"), nonce), 144);
        let (before, held) = (world.u(p.key, word), world.held(&p, "bob"));
        let cash = world.does(coin, "bob", "cancel", serde_json::json!({ "nonce": nonce }));
        let back = if word == pol::PENDING_DEPOSIT { cash } else { world.held(&p, "bob") - held };
        assert_eq!((back, before - world.u(p.key, word)), (amount, amount), "request {nonce}");
    }

    // Carol: a settled lot.
    assert!(world.told(coin, "carol").contains(&"locked shares: collect-locked".to_string()));
    let lot = p.lot(at("carol"), LOT);
    let end = p.epoch_end(world.u(lot, 16));
    let (start, lock, shares, payment) = (world.u(lot, 88), world.u(lot, 96), world.u(end, 16), world.u(end, 24));
    let due = part(payment, start + lock, shares) - part(payment, start, shares);
    world.takes(coin, "carol", "collect-locked", serde_json::json!({ "lot": LOT }), pol::UNPAID, due);

    // Ida has free money, Tom a position in each market. Both close at the last price, then everything is free.
    assert_eq!(world.told(coin, "ida"), ["free trading money: withdraw"]);
    world.withdraws(coin, "ida");
    let tom = portfolio_of("tom");
    assert_eq!(world.told(coin, "tom"), ["free trading money: withdraw", "position: close waits", "position: close waits"]);
    for (site, pool) in [(coin, p), (second, other)] {
        world.does(site, "tom", "close", serde_json::json!({ "portfolio": tom.to_string(), "limit": "1" }));
        assert!(world.open_position(&pool, tom).is_none());
    }
    // Tom's closes paid his gain with them.
    assert_eq!(world.told(coin, "tom"), ["free trading money: withdraw"]);
    world.withdraws(coin, "tom");

    // Bob's shares: a request is not paid without a later price, and comes back.
    let shares = world.held(&p, "bob");
    assert!(world.told(coin, "bob").contains(&"pool shares: request-redeem waits 1407".to_string()));
    world.does(coin, "bob", "request-redeem", serde_json::json!({ "nonce": 1, "lot": 1, "flags": 0, "minOut": "1", "maxForfeit": MAX.to_string() }));
    assert_eq!(world.told(coin, "bob"), ["redemption request: execute waits 1434"]);
    let execute = world.command(coin, "bob", "execute", serde_json::json!({ "nonce": 1 }));
    let out = send_by(&mut world.clone(), &wallet("bob"), &[], &[vec![compute_limit(1_400_000)], execute].concat());
    assert!(!out.accepted && out.error.contains("Custom(1432)"), "{}", out.error);
    world.later(CANCEL_AFTER);
    world.does(coin, "bob", "cancel", serde_json::json!({ "nonce": 1 }));
    assert_eq!(world.held(&p, "bob"), shares);

    // Alice's locked shares and Una's position in the other market wait for the end, which anyone starts.
    assert_eq!(world.told(coin, "alice"), ["locked shares: - waits 1471"]);
    assert_eq!(world.told(second, "una"), ["free trading money: withdraw", "position: close waits"]);
    world.later(STALE_SLOTS);
    assert_eq!(world.told(coin, "alice"), ["locked shares: wind-down waits 1413"]);
    assert_eq!(world.told(second, "una"), ["free trading money: withdraw", "position: wind-down"]);
    world.ends(coin, "bob");
    let una = portfolio_of("una");
    world.does(second, "una", "wind-down", serde_json::json!({}));
    assert!(world.told(second, "una").contains(&"position: clear".to_string()), "{:?}", world.holdings(second, "una"));
    for k in [una, other.portfolio] {
        if world.open_position(&other, k).is_some() { world.does(second, "una", "clear", serde_json::json!({ "portfolio": k.to_string() })); }
    }
    let held = world.position(&other, una).expect("a gain that waits").profit;
    assert!(held > 0);
    assert!(world.told(second, "una").contains(&"position: resolve".to_string()));
    world.does(second, "una", "resolve", serde_json::json!({}));
    assert!(world.told(second, "una").contains(&"position: claim".to_string()));
    let (num, den, capital) = (world.u(other.market, mkt::RES_NUM), world.u(other.market, mkt::RES_DEN), world.u(una, pfl::CAPITAL));
    world.does(second, "una", "claim", serde_json::json!({ "portfolio": una.to_string() }));
    assert_eq!(world.u(una, pfl::CAPITAL) - capital, part(held, num, den));
    world.withdraws(second, "una");

    // The holders of the ended market: the locked shares first, then everybody.
    assert_eq!(world.told(coin, "alice"), ["locked shares: settle-locked"]);
    world.does(coin, "alice", "settle-locked", serde_json::json!({}));
    let lot = p.lot(at("alice"), LOT);
    let end = p.epoch_end(world.u(lot, 16));
    let (start, lock, locked, payment) = (world.u(lot, 88), world.u(lot, 96), world.u(end, 16), world.u(end, 24));
    let due = part(payment, start + lock, locked) - part(payment, start, locked);
    world.takes(coin, "alice", "collect-locked", serde_json::json!({ "lot": LOT }), pol::UNPAID, due);
    world.does(coin, "bob", "settle-fees", serde_json::json!({}));
    let holders: Vec<&str> = ["alice", "bob", "carol"].into_iter().filter(|u| world.held(&p, u) > 0).collect();
    assert!(holders.contains(&"bob"), "{holders:?}");
    for user in holders {
        assert!(world.told(coin, user).contains(&"pool shares: redeem".to_string()), "{user}");
        let (capital, held, total) = (world.capital(&p), world.held(&p, user), world.total(&p));
        let got = world.does(coin, user, "redeem", serde_json::json!({ "minOut": "1" }));
        assert_eq!((got, world.held(&p, user)), (capital - world.capital(&p), 0), "{user}");
        assert_eq!(got, part(held, capital, total), "{user}");
    }
    for user in ["alice", "bob", "carol", "tom", "ida"] { assert!(world.told(coin, user).is_empty(), "{user}"); }
    assert!(world.told(second, "una").is_empty());
    assert_eq!((world.total(&p), world.capital(&p), world.pool_supply(&p)), (0, 0, 0));
    for word in [pol::UNPAID, pol::LOCKED, pol::OWED_QUOTE, pol::OWED_SHARES, pol::PENDING_DEPOSIT, pol::PENDING_REDEEM] {
        assert_eq!(world.u(p.key, word), 0, "{word}");
    }
}

/// Slots from which the owner can cancel a request without a later price.
const CANCEL_AFTER: u64 = 286;

impl World {
    /// Anyone winds the market down, sends what the client names as blocking its end, and resolves it.
    #[track_caller]
    fn ends(&mut self, coin: Coin, by: &str) {
        self.does(coin, by, "wind-down", serde_json::json!({}));
        for _ in 0..32 {
            let blockers: Vec<serde_json::Value> = self.holdings(coin, by).iter().filter_map(|h| h["blockers"].as_array().cloned()).flatten().collect();
            let Some(first) = blockers.first() else {
                self.does(coin, by, "resolve", serde_json::json!({}));
                return;
            };
            self.does(coin, by, first["command"].as_str().unwrap(), serde_json::json!({ "portfolio": first["portfolio"] }));
        }
        panic!("the market keeps being blocked");
    }
}

/// The shares of an open curve and of a full one whose market has not started: no price is used.
#[test]
fn curve_shares_leave_without_a_market() {
    let mut open = World::with_head(&[]);
    open.run(|w| step_open_at(w, &site_a()));
    open.run(|w| step_buy(w, &site_a(), "alice", 10_000_000));
    let mut full = World::ready();
    full.pass(1);
    for (mut world, first, state) in [(open, "sell", "curve shares: sell"), (full, "reopen", "curve shares: reopen")] {
        let coin = Coin { pool: Pool::new(site_a(), 0) };
        if first == "reopen" {
            assert_eq!(world.told(coin, "alice"), ["curve shares: - waits 1181"]);
            world.pass(600);
        }
        assert_eq!(world.told(coin, "alice"), [state]);
        if first == "reopen" { world.does(coin, "alice", "reopen", serde_json::json!({})); }
        let site = site_a();
        let shares = shares_of("alice", world.curve(&site).key(crv::SHARES));
        let (reserve, fees) = (world.curve(&site).u(crv::RESERVE), world.tokens(site.fee_escrow()));
        let got = world.does(coin, "alice", "sell", serde_json::json!({ "minOut": "1" }));
        let paid = reserve - world.curve(&site).u(crv::RESERVE);
        assert_eq!((got, world.tokens(shares)), (paid - (world.tokens(site.fee_escrow()) - fees), 0), "{state}");
        assert!(got > 0 && world.told(coin, "alice").is_empty());
    }
}
