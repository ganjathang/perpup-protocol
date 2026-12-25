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

/// The rent of an unused reservation returns to its payer when Core closes it, unless somebody paid into its pots.
#[test]
fn an_unused_reservation_returns_its_rent() {
    let mut world = World::reserved();
    let market = Pool::new(site_a(), 7).market;
    let rent = world.lamports(market);
    let (slot, now) = world.now();
    world.clock(slot + 9_001, now + 3_600);
    let core_ix = |data: u8, accounts: Vec<AccountMeta>| Instruction { program_id: core(), accounts, data: vec![data] };
    let close = [core_ix(14, vec![w(market)]), core_ix(16, vec![w(market)]), core_ix(26, vec![w(market), w(keeper().pubkey())])];
    let mut paid = world.clone();
    let deposit = Instruction { program_id: core(), data: [&[24][..], &1u64.to_le_bytes()].concat(),
        accounts: vec![r(dex()), w(market), rs(wallet("bob").pubkey()), w(quote_of("bob")), r(quote()), w(vault()), r(TOKEN)] };
    paid.must(&[deposit], &[&wallet("bob")]);
    refused(&paid, &close, &[], "Core", 119);
    let before = world.lamports(keeper().pubkey());
    accepted(&mut world, &close, &[]);
    assert!(!world.exists(market));
    assert_eq!(world.lamports(keeper().pubkey()), before + rent - 5_000, "one signature");
}
