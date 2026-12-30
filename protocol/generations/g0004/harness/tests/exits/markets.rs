// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A trader with positions in both markets: another portfolio takes both over in one instruction. Then the first
// market is emptied and closed, and the second one goes on.

impl World {
    /// Core Takeover (15): both portfolios are up to date, every market of either is passed, and one quantity is asked,
    /// in the market at `from`. Returns how much moved.
    fn takes_over(&mut self, markets: [&Pool; 2], from: usize, loser: &str, taker: &str) -> u64 {
        let [a, b] = markets;
        let [loser, to] = [portfolio_of(loser), portfolio_of(taker)];
        let held = |world: &World, k| world.open_position(markets[from], k).map_or(0, |l| l.raw);
        let before = held(self, loser);
        let mut ixs = vec![compute_limit(1_400_000)];
        for k in [loser, to] {
            let legs: Vec<AccountMeta> = markets.iter().filter(|p| self.position(p, k).is_some()).map(|p| w(p.market)).collect();
            if !legs.is_empty() { ixs.push(core_ix(vec![10], [vec![r(dex()), w(k)], legs].concat())); }
        }
        let mut quantities = [0, 0];
        quantities[from] = u64::MAX;
        ixs.push(core_ix([vec![15], quantities.map(u64::to_le_bytes).concat()].concat(),
            vec![r(dex()), w(loser), w(to), rs(at(taker)), w(a.market), w(b.market)]));
        self.must(&ixs, &[&wallet(taker)]);
        before - held(self, loser)
    }
    /// Every pot that keeps a market open.
    fn pots(&self, p: &Pool) -> [u64; 2] { [self.u(p.market, mkt::BUFFER), self.u(p.market, mkt::REWARD)] }
}

#[test]
fn positions_in_two_markets_are_taken_over_and_the_first_market_closes() {
    let (mut world, p, other) = two_markets();
    let (coin, second) = (Coin { pool: p }, Coin { pool: other });
    assert!(world.u(p.market, mkt::ID) < world.u(other.market, mkt::ID));
    // A request made while prices still come is executed by the holder, too.
    let shares = world.held(&p, "alice") / 4;
    world.does(coin, "alice", "request-redeem", serde_json::json!({ "shares": shares.to_string(), "nonce": 1, "flags": 0, "minOut": "1", "maxForfeit": MAX.to_string() }));
    world.priced(&p);
    let owed = world.u(p.key, pol::PENDING_REDEEM);
    let paid = world.does(coin, "alice", "execute", serde_json::json!({ "nonce": 1 }));
    assert_eq!((owed, world.u(p.key, pol::PENDING_REDEEM)), (shares, 0));
    assert!(paid > 0);
    for user in ["tom", "sue"] { world.trader(user, if user == "tom" { 25 * USDC + more_fee(2 * FIRST_FILL) } else { 1_000 * USDC }); }
    world.priced(&p);
    world.priced(&other);
    // The largest opening in each market, on less money than the two together need after a fall.
    let sizes = [&p, &other].map(|pool| world.capacity(pool));
    world.trade(&p, "tom", true, false, sizes[0]);
    also_long(&mut world, &p, &other, "tom", sizes[1]);
    for pool in [&p, &other] { world.mark_to(pool, world.mark(pool) * 66 / 100); }
    for pool in [&p, &other] { world.priced(pool); }

    let (tom, sue) = (portfolio_of("tom"), portfolio_of("sue"));
    let had = [&p, &other].map(|pool| world.open_position(pool, tom).expect("a position").raw);
    // The money locks the first market's position first: the second has none, and goes first.
    let second_taken = world.takes_over([&p, &other], 1, "tom", "sue");
    assert_eq!(second_taken, had[1]);
    assert!(world.open_position(&other, tom).is_none());
    let first_taken = world.takes_over([&p, &other], 0, "tom", "sue");
    let rest = world.open_position(&p, tom).map_or(0, |l| l.raw);
    assert!(first_taken > 0 && first_taken + rest == had[0], "{first_taken} {rest}");
    for (pool, quantity) in [(&p, first_taken), (&other, second_taken)] {
        assert_eq!(world.open_position(pool, sue).map(|l| (l.side, l.raw)), Some((1, quantity)));
    }
    // What the loser keeps: a rest in the first market, and money that its margin needs until it is closed.
    assert_eq!(world.told(coin, "tom"), ["free trading money: - waits 107", "position: close waits"]);
    // the written price stands for a look of this slot, which the client takes itself on a pool
    let slot = world.now().0;
    let mut data = world.data(p.price());
    data[224..232].copy_from_slice(&(slot << 16).to_le_bytes());
    world.put_price(p.price(), data);
    world.does(coin, "tom", "close", serde_json::json!({ "portfolio": tom.to_string(), "limit": "1" }));
    world.withdraws(coin, "tom");
    assert_eq!(world.told(coin, "sue"), ["free trading money: withdraw", "position: close waits", "position: close waits"]);

    // The first market ends: the client's commands, with no price published any more.
    world.later(STALE_SLOTS);
    world.ends(coin, "bob");
    for k in [sue, p.portfolio] {
        if world.position(&p, k).is_some() {
            let user = if k == sue { "sue" } else { "bob" };
            world.does(coin, user, "claim", serde_json::json!({ "portfolio": k.to_string() }));
        }
    }
    world.does(coin, "bob", "settle-fees", serde_json::json!({}));
    for user in ["alice", "bob", "carol"] {
        let (capital, held, total) = (world.capital(&p), world.held(&p, user), world.total(&p));
        let got = world.does(coin, user, "redeem", serde_json::json!({ "minOut": "1" }));
        assert_eq!((got, capital - world.capital(&p)), (part(held, capital, total), got), "{user}");
    }
    assert_eq!(world.total(&p), 0);
    assert_eq!((world.capital(&p), world.pots(&p)), (0, [0, 0]));
    let receiver = key_at(&world.data(p.market), 176);
    let (rent, held) = (world.lamports(p.market), world.lamports(receiver));
    // Anyone sends it; the rent goes back to whoever the reservation named.
    let close = core_ix(vec![26], vec![w(p.market), w(receiver)]);
    let out = send_by(&mut world, &wallet("sue"), &[], &[close]);
    assert!(out.accepted && !world.exists(p.market), "{}", out.error);
    assert_eq!(world.lamports(receiver), held + rent);

    // Sue keeps the second position and the free money, and leaves the second market in turn.
    assert_eq!(world.told(second, "sue"), ["free trading money: withdraw", "position: wind-down"]);
    world.does(second, "sue", "wind-down", serde_json::json!({}));
    world.does(second, "sue", "clear", serde_json::json!({ "portfolio": sue.to_string() }));
    let left = world.u(sue, pfl::CAPITAL);
    assert!(left > 0);
    world.withdraws(second, "sue");
    assert!(world.told(second, "sue").is_empty() && world.told(second, "tom").is_empty());
}

/// One wallet's positions in two markets: what only reduces its pool shares a packet, what adds to its pool has its own.
#[test]
fn closes_in_two_markets_share_a_packet_where_both_only_reduce() {
    let (mut world, p, other) = two_markets();
    let (coin, second) = (Coin { pool: p }, Coin { pool: other });
    world.trader("tom", 1_000 * USDC);
    world.priced(&p);
    world.priced(&other);
    let sizes = [&p, &other].map(|pool| world.capacity(pool) / 8);
    world.trade(&p, "tom", true, false, sizes[0]);
    also_long(&mut world, &p, &other, "tom", sizes[1]);
    let tom = portfolio_of("tom");
    let args = serde_json::json!({ "portfolio": tom.to_string(), "others": [second.site()], "limits": ["1", "1"] });
    let shared = world.client(coin, "tom", Some("close-all"), args.clone());
    let packets = shared["packets"].as_array().unwrap_or_else(|| panic!("{shared}"));
    assert_eq!(packets.iter().map(|x| x["markets"].as_u64().unwrap()).collect::<Vec<_>>(), [2], "{shared}");

    // Another trader turns the second pool's position around: the same close adds to it there.
    world.trader("una", 1_000 * USDC);
    world.trade(&other, "una", false, false, 2 * sizes[1]);
    let split = world.client(coin, "tom", Some("close-all"), args);
    let packets = split["packets"].as_array().unwrap_or_else(|| panic!("{split}"));
    assert_eq!(packets.len(), 2, "{split}");
    for packet in packets {
        let ixs: Vec<Instruction> = packet["built"].as_array().unwrap().iter().map(client::built).collect();
        let out = world.sends("tom", &ixs);
        assert!(out.accepted, "{}", out.error);
    }
    assert!(world.open_position(&p, tom).is_none() && world.open_position(&other, tom).is_none());
}
