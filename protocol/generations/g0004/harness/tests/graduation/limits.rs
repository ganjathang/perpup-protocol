// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The edges of a reservation and of the pool's room for openings. Depths are totals of both venues; the price account
// shows ten times the price of a round.

/// 15% of it is 450,000,750, less than the pool's cash: the depth limits the capacity.
const SHALLOW: u64 = 3_000_005_000;

impl World {
    /// Mint A's curve is full, and its price account shows this price and depth.
    fn ready_at(price: u64, depth: u64) -> Self {
        let mut world = Self::ready();
        world.show(price, depth);
        world
    }
    /// A new round and its publication, a minute after the last.
    fn show(&mut self, price: u64, depth: u64) {
        assert!(price % 10 == 0 && depth % 2 == 0);
        self.pass(61);
        self.round_at(&site_a(), price / 10, depth / 2);
        self.publish(&site_a());
    }
    #[track_caller]
    fn reserves(&mut self) -> u64 {
        let ix = self.ix_reserve(&site_a(), 7);
        accepted(self, &[ix], &[]);
        self.pass(1);
        self.word(Pool::new(site_a(), 7).market, 248)
    }
    /// The graduation from a new round with this price and depth succeeds; returns the pool.
    #[track_caller]
    fn graduates_at(&mut self, price: u64, depth: u64) -> Pool {
        self.show(price, depth);
        let g = self.graduation();
        accepted(self, &g.ixs(), &[]);
        g.pool
    }
    #[track_caller]
    fn refuses_at(&self, price: u64, depth: u64, program: &'static str, code: u32) {
        let mut world = self.clone();
        world.show(price, depth);
        refused(&world, &world.graduation().ixs(), &[], program, code);
    }
    /// What the client's `openingRoom` says from the accounts as they are, for a taker on this side against a pool
    /// that holds `held` contracts on `maker` (the matcher's numbers: 0 flat, 1 long, 2 short).
    fn room(&self, p: &Pool, buys: bool, maker: u64, held: u64) -> (u64, u64) {
        let fills = self.orders(p, buys, maker, held, None);
        (fills.first().map_or(0, |f| f.0), fills.iter().map(|f| f.0).sum())
    }
    /// The orders, quantity and price, that it says Core takes one after the other, at this price limit.
    fn orders(&self, p: &Pool, buys: bool, maker: u64, held: u64, limit: Option<u64>) -> Vec<(u64, u64)> {
        let hex = |key| self.data(key).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let script = r#"
            const [client, core, market, portfolio, context, slot, buys, maker, held, limit] = process.argv.slice(1);
            const from = name => import(`${client}/${name}.mjs`);
            const {readMarket, readPortfolio} = await from('core-accounts');
            const {money, readContext} = await from('matcher');
            const {openingRoom} = await from('graduation');
            const account = text => ({owner: core, data: Buffer.from(text, 'hex')});
            const {depth, halfSpread, skew, slope, maxOi, baseCapacity} = readContext(Buffer.from(context, 'hex'));
            const pool = {money: money(readPortfolio(account(portfolio), core)), depth, halfSpread, skew, slope, maxOi, baseCapacity};
            const {fills} = openingRoom(pool, {takerBuys: buys === 'true', makerSide: BigInt(maker), held: BigInt(held),
              market: readMarket(account(market), core), slot: BigInt(slot), ...(limit ? {limit: BigInt(limit)} : {})});
            for (const {qty, price} of fills) console.log(`${qty} ${price}`);
        "#;
        let out = std::process::Command::new("node").args(["--input-type=module", "-e", script])
            .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../client")).arg(core().to_string())
            .args([hex(p.market), hex(p.portfolio), hex(p.matcher)])
            .args([self.now().0.to_string(), buys.to_string(), maker.to_string(), held.to_string(), limit.map_or(String::new(), |l| l.to_string())]).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let text = String::from_utf8(out.stdout).unwrap();
        text.lines().map(|line| {
            let (quantity, price) = line.split_once(' ').unwrap();
            (quantity.parse().unwrap(), price.parse().unwrap())
        }).collect()
    }
    /// The reserved ceiling, the base capacity and the matcher's ceiling.
    fn limits(&self, p: &Pool) -> (u64, u64, u64) { (self.word(p.market, 248), self.word(p.matcher, 224), self.word(p.matcher, 216)) }
}

/// The market ceiling of 800,001 gives a reservation of 600,001, which is also the base capacity: rounding up loses no
/// contract.
#[test]
fn an_odd_ceiling_loses_no_contract() {
    let mut world = World::ready_at(PRICE, SHALLOW);
    assert_eq!(world.reserves(), 600_001);
    let p = world.graduates_at(PRICE, SHALLOW);
    assert_eq!(world.limits(&p), (600_001, 600_001, 1_200_002));
}

/// At unchanged depth a reservation serves from two thirds to four thirds of its price, rounding aside.
#[test]
fn a_reservation_serves_between_both_price_bounds() {
    let mut world = World::ready_at(PRICE, SHALLOW);
    assert_eq!(world.reserves(), 600_001);
    for (price, accepted) in [(33_333_310, true), (33_333_300, false), (66_666_660, true), (66_666_670, false)] {
        // One round moves at most 35% from the last.
        let mut moved = world.clone();
        if accepted { moved.graduates_at(price, SHALLOW); } else { moved.refuses_at(price, SHALLOW, "Wrapper", CEILING); }
    }
}

#[test]
fn a_reservation_of_one_contract_serves() {
    // 15% of 5,000 is 750: both the ceiling and the base capacity are one.
    let mut world = World::ready_at(PRICE, 5_000);
    assert_eq!(world.reserves(), 1);
    let p = world.graduates_at(PRICE, 5_000);
    assert_eq!(world.limits(&p), (1, 1, 2));
    // With less depth there is still a ceiling, but no base capacity.
    let mut thin = World::ready_at(PRICE, 4_000);
    assert_eq!(thin.reserves(), 1);
    thin.refuses_at(PRICE, 4_000, "Wrapper", CAPACITY);
    let none = World::ready_at(PRICE, 3_000);
    refused(&none, &[none.ix_reserve(&site_a(), 7)], &[], "Wrapper", CAPACITY);
}

#[test]
fn the_policy_bounds_of_the_price_hold_in_both_steps() {
    // The FEED shows no price of 100 quote or more in this unit, so there is nothing to refuse above.
    for (price, taken) in [(10_000_000, true), (9_999_990, false), (999_999_990, true)] {
        let mut world = World::ready();
        // Move there in rounds of at most 34%.
        let mut at = PRICE / 10;
        while at != price / 10 {
            at = if price / 10 < at { (at - at * 34 / 100).max(price / 10) } else { (at + at * 34 / 100).min(price / 10) };
            world.show(at * 10, 2 * DEPTH);
        }
        let reserve = world.ix_reserve(&site_a(), 7);
        if taken {
            accepted(&mut world, &[reserve], &[]);
            world.pass(1);
            world.graduates_at(price, 2 * DEPTH);
        } else {
            refused(&world, &[reserve], &[], "Wrapper", EVIDENCE);
        }
    }
}

/// With enough depth behind the market its ceiling leaves the pool's whole room, twice the base capacity.
#[test]
fn a_taker_can_open_twice_the_base_capacity() {
    let mut world = World::ready_at(PRICE, 8_000_000_000);
    world.reserves();
    let p = world.graduates_at(PRICE, 8_000_000_000);
    let (ceiling, base, most) = world.limits(&p);
    assert!(most == 2 * base && most < ceiling, "{base}, {most}, {ceiling}");
    let alice = world.trader("alice", p, 100_000_000);
    assert_eq!(world.room(&p, true, 0, 0), (most, most));
    // The matcher quotes no more than its limit, whatever is asked for.
    alice.trades(&mut world, true, false, most + 1_000);
    assert_eq!(world.contracts(&p), (most, most));
}

/// The market's ceiling lies between one and two base capacities, and Core takes a quote whole or not at all. An order
/// above the ceiling, or above what a tight price limit allows, is refused whole; what the client sizes goes through, and
/// one contract more does not.
#[test]
fn an_oversized_opening_is_refused_whole_and_the_sized_one_is_filled() {
    let mut world = World::ready_at(PRICE, 5_000_000_000);
    world.reserves();
    let p = world.graduates_at(PRICE, 5_000_000_000);
    let (ceiling, base, most) = world.limits(&p);
    assert!(base < ceiling && ceiling < most, "{base}, {ceiling}, {most}");
    let mark = world.word(p.market, 280);
    let alice = world.trader("alice", p, 100_000_000);
    let key = [&wallet("alice")];
    for buys in [true, false] {
        alice.refused(&world, buys, most);
        alice.refused(&world, buys, ceiling + 1);
        let limit = if buys { mark + mark * 25 / 10_000 } else { mark - mark * 25 / 10_000 };
        let too_dear = |quantity: u64| {
            let out = send(&mut world.clone(), &key, &alice.fill_within(buys, false, quantity, limit));
            assert!(!out.accepted && out.program == "Core" && out.error.contains("InvalidArgument"), "{} from {}", out.error, out.program);
            assert!(out.changed.is_empty(), "a refusal changes nothing");
        };
        too_dear(most);
        too_dear(ceiling);

        let sized = |limit: Option<u64>| {
            let orders = world.orders(&p, buys, 0, 0, limit);
            assert_eq!(orders.len(), 1);
            let (quantity, price) = orders[0];
            let mut after = world.clone();
            accepted(&mut after, &alice.fill_within(buys, false, quantity, price), &key);
            assert_eq!(after.contracts(&p), (quantity, quantity));
            assert_eq!((after.word(p.matcher, 16), after.word(p.matcher, 24)), (price, quantity), "the price that the client shows");
            quantity
        };
        assert_eq!(sized(None), ceiling);
        let within = sized(Some(limit));
        assert!(base < within && within < ceiling, "{base}, {within}, {ceiling}");
        too_dear(within + 1);
    }
}

/// After a fall of the price the base capacity is above the market's ceiling. Core then ends openings first, and no
/// close.
#[test]
fn the_market_ceiling_ends_openings_and_never_a_close() {
    let mut world = World::ready_at(PRICE, SHALLOW);
    assert_eq!(world.reserves(), 600_001);
    let p = world.graduates_at(40_000_000, SHALLOW);
    let (ceiling, base, _) = world.limits(&p);
    assert_eq!((ceiling, base), (600_001, 750_001));
    let alice = world.trader("alice", p, 100_000_000);
    let bob = world.trader("bob", p, 100_000_000);
    // Core takes a quote whole or not at all.
    alice.refused(&world, true, base);
    alice.refused(&world, true, ceiling + 1);
    alice.trades(&mut world, true, false, ceiling);
    alice.refused(&world, true, 1);
    assert_eq!(world.contracts(&p), (ceiling, ceiling));
    // Bob takes the other side over from the pool: no contract is added.
    bob.trades(&mut world, false, false, ceiling);
    assert_eq!(world.contracts(&p), (ceiling, ceiling));
    // Alice closes and the pool takes the position on, at a market that is full.
    let mut closed = world.clone();
    alice.trades(&mut closed, false, true, ceiling);
    assert_eq!(closed.contracts(&p), (ceiling, ceiling), "the pool holds what Alice held, against Bob");
    bob.trades(&mut closed, true, true, ceiling);
    assert_eq!(closed.contracts(&p), (0, 0));
}

/// A taker on the side that the pool holds takes it off the pool, at a full market too; one fill ends at flat, and the
/// next adds only what the ceiling leaves. The same in both directions.
#[test]
fn the_client_room_is_what_the_pool_fills() {
    let mut world = World::ready_at(PRICE, SHALLOW);
    world.reserves();
    let p = world.graduates_at(40_000_000, SHALLOW);
    let (ceiling, base, _) = world.limits(&p);
    assert_eq!((ceiling, base), (600_001, 750_001));
    let alice = world.trader("alice", p, 100_000_000);
    let bob = world.trader("bob", p, 100_000_000);
    // `first` is the side of the takers that fill the pool; it holds the other one.
    for (first, maker) in [(true, 2), (false, 1)] {
        assert_eq!(world.room(&p, first, 0, 0), (ceiling, ceiling));
        for held in [ceiling, 200_000] {
            let mut world = world.clone();
            alice.trades(&mut world, first, false, held);
            assert_eq!(world.room(&p, first, maker, held), (ceiling - held, ceiling - held));
            assert_eq!(world.room(&p, !first, maker, held), (held, ceiling));
            // Asking for more gives what the pool holds, and no contract is added.
            bob.trades(&mut world, !first, false, 1_000_000);
            assert_eq!(world.contracts(&p), (held, held));
            let rest = ceiling - held;
            assert_eq!(world.room(&p, !first, 0, 0), (rest, rest));
            bob.refused(&world, !first, rest + 1);
            if rest > 0 {
                bob.trades(&mut world, !first, false, rest);
                assert_eq!(world.contracts(&p), (ceiling, ceiling));
            }
        }
    }
}

/// The market's ceiling binds only what a fill adds to the market, as `largestFill` counts it: an order takes what the
/// taker hands over to the pool and, beyond that, what the ceiling leaves.
#[test]
fn an_order_takes_what_the_taker_hands_over_and_what_the_ceiling_leaves() {
    let mut world = World::ready_at(PRICE, SHALLOW);
    world.reserves();
    let p = world.graduates_at(40_000_000, SHALLOW);
    let (ceiling, _, _) = world.limits(&p);
    let alice = world.trader("alice", p, 100_000_000);
    let bob = world.trader("bob", p, 100_000_000);
    for buys in [true, false] {
        for held in [ceiling, 200_000] {
            let mut world = world.clone();
            // Alice's position stands against Bob's, and the pool is flat.
            alice.trades(&mut world, buys, false, held);
            bob.trades(&mut world, !buys, false, held);
            assert_eq!(world.contracts(&p), (held, held));
            let most = held + (ceiling - held);
            alice.refused(&world, !buys, most + 1);
            alice.trades(&mut world, !buys, false, most);
            assert_eq!(world.contracts(&p), (ceiling, ceiling));
        }
    }
}

/// At an old price, and in a market that winds down, the client says that there is no room, whether the pool is flat or
/// holds the other side. The programs refuse every order, but for one: in wind-down the pool's own position can still be
/// taken over, at the mark. The client does not offer that as an opening.
#[test]
fn there_is_no_room_at_an_old_price_or_in_wind_down() {
    const OLD_PRICE: u32 = 106;
    let mut world = World::ready_at(PRICE, SHALLOW);
    world.reserves();
    let p = world.graduates_at(PRICE, SHALLOW);
    let alice = world.trader("alice", p, 100_000_000);
    let bob = world.trader("bob", p, 100_000_000);
    let mut held = world.clone();
    alice.trades(&mut held, true, false, 1_000);
    let stale = world.word(p.market, 288) + world.word(p.market, 264);
    for (world, buys, maker, holds) in [(&world, true, 0, 0), (&world, false, 0, 0), (&held, true, 2, 1_000), (&held, false, 2, 1_000)] {
        let mut world = world.clone();
        let (_, time) = world.now();
        world.clock(stale, time + 60);
        assert_ne!(world.room(&p, buys, maker, holds), (0, 0));
        bob.trades(&mut world.clone(), buys, false, 1_000);
        world.clock(stale + 1, time + 61);
        assert_eq!(world.room(&p, buys, maker, holds), (0, 0));
        let takes_over = maker == 2 && !buys;
        let order = bob.fill(buys, false, 1_000);
        refused(&world, &order, &[&wallet("bob")], if takes_over { "Core" } else { "Matcher" }, OLD_PRICE);
        // the wind-down that anyone may start once the price is old for long enough
        world.clock(stale + 100_000, time + 40_000);
        accepted(&mut world, &[Instruction { program_id: core(), accounts: vec![w(p.market)], data: vec![14] }], &[]);
        assert_eq!(world.room(&p, buys, maker, holds), (0, 0));
        if takes_over {
            accepted(&mut world, &order, &[&wallet("bob")]);
            assert_eq!((world.word(p.matcher, 16), world.contracts(&p)), (world.word(p.market, 280), (1_000, 1_000)));
        } else {
            refused(&world, &order, &[&wallet("bob")], "Matcher", OLD_PRICE);
        }
    }
}

/// With several things wrong, the first check in the program's order answers: addresses, then the reservation, the
/// evidence, the ceiling and the capacity.
#[test]
fn the_first_failing_check_answers() {
    let world = World::ready_at(PRICE, SHALLOW);
    let mut reserved = world.clone();
    let ix = reserved.ix_reserve(&site_a(), 7);
    accepted(&mut reserved, &[ix], &[]);
    // Reserved in this slot and with evidence of a later price.
    let mut now = reserved.graduation();
    now.publish = false;
    now.graduate.accounts[18].pubkey = price_key(site_b().mint, 1);
    refused(&reserved, &now.ixs(), &[], "Wrapper", RESERVATION);
    let mut other = now.clone();
    other.graduate.accounts[12].pubkey = Pool::new(site_a(), 8).market;
    refused(&reserved, &other.ixs(), &[], "Wrapper", ADDRESS);
    // A slot later the evidence answers, before the ceiling that it would also miss.
    reserved.pass(61);
    reserved.pass(61);
    let mut stale = reserved.graduation();
    stale.publish = false;
    refused(&reserved, &stale.ixs(), &[], "Wrapper", EVIDENCE);
    // A ceiling out of bounds answers before a capacity of zero.
    reserved.refuses_at(PRICE, 3_000, "Wrapper", CEILING);
    // The reservation step: the release before the evidence's capacity.
    let none = World::ready_at(PRICE, 3_000);
    let mut ix = none.ix_reserve(&site_a(), 7);
    ix.accounts[6].pubkey = config_key();
    refused(&none, &[ix], &[], "Wrapper", RELEASE);
}

/// The rent of an unused reservation returns to its payer when Core closes it, unless somebody paid into its pots. What is in the
/// insurance becomes a reward at the resolution, and a reward keeps the market open, too.
#[test]
fn an_unused_reservation_returns_its_rent() {
    let mut world = World::reserved();
    let market = Pool::new(site_a(), 7).market;
    let rent = world.lamports(market);
    let (slot, now) = world.now();
    world.clock(slot + 9_001, now + 3_600);
    let core_ix = |data: u8, accounts: Vec<AccountMeta>| Instruction { program_id: core(), accounts, data: vec![data] };
    let close = [core_ix(14, vec![w(market)]), core_ix(16, vec![w(market)]), core_ix(26, vec![w(market), w(keeper().pubkey())])];
    // Buffer and insurance: op, place in the market and place after the resolution.
    for (op, pot, resolved) in [(24, 392, 392), (8, 368, 400)] {
        let mut paid = world.clone();
        let deposit = Instruction { program_id: core(), data: [&[op][..], &1u64.to_le_bytes()].concat(),
            accounts: vec![r(dex()), w(market), rs(wallet("bob").pubkey()), w(quote_of("bob")), r(quote()), w(vault()), r(TOKEN)] };
        paid.must(&[deposit], &[&wallet("bob")]);
        assert_eq!(paid.word(market, pot), 1);
        refused(&paid, &close, &[], "Core", 119);
        paid.must(&close[..2], &[]);
        assert_eq!(paid.word(market, resolved), 1);
        refused(&paid, &close[2..], &[], "Core", 119);
    }
    let before = world.lamports(keeper().pubkey());
    accepted(&mut world, &close, &[]);
    assert!(!world.exists(market));
    assert_eq!(world.lamports(keeper().pubkey()), before + rent - 5_000, "one signature");
}
