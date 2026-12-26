// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The edges of a reservation and of the pool's opening capacity. Depths are totals of both venues; the price account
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
        let hex = |key| self.data(key).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let script = r#"
            const [client, core, market, portfolio, context, buys, maker, held] = process.argv.slice(1);
            const from = name => import(`${client}/${name}.mjs`);
            const {readMarket, readPortfolio} = await from('core-accounts');
            const {money, readContext} = await from('matcher');
            const {openingRoom} = await from('graduation');
            const account = text => ({owner: core, data: Buffer.from(text, 'hex')});
            const {maxOi: ceiling, markPrice: mark, oiLong, oiShort} = readMarket(account(market), core);
            const {depth, maxOi} = readContext(Buffer.from(context, 'hex'));
            const room = openingRoom({money: money(readPortfolio(account(portfolio), core)), depth, maxOi, mark},
              {takerBuys: buys === 'true', makerSide: BigInt(maker), held: BigInt(held), ceiling,
                open: oiLong > oiShort ? oiLong : oiShort});
            console.log(`${room.next} ${room.total}`);
        "#;
        let out = std::process::Command::new("node").args(["--input-type=module", "-e", script])
            .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../client")).arg(core().to_string())
            .args([hex(p.market), hex(p.portfolio), hex(p.matcher)])
            .args([buys.to_string(), maker.to_string(), held.to_string()]).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let text = String::from_utf8(out.stdout).unwrap();
        let (next, total) = text.trim().split_once(' ').unwrap();
        (next.parse().unwrap(), total.parse().unwrap())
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

#[test]
fn a_taker_can_open_the_whole_base_capacity() {
    let mut world = World::reserved();
    let g = world.graduation();
    world.graduates(&g, 2 * DEPTH);
    let p = g.pool;
    let (reserved, base, _) = world.limits(&p);
    assert!(base < reserved);
    let alice = world.trader("alice", p, 100_000_000);
    // The matcher quotes no more than its capacity, whatever is asked for.
    alice.trades(&mut world, true, false, base + 1_000);
    assert_eq!(world.contracts(&p), (base, base));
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
