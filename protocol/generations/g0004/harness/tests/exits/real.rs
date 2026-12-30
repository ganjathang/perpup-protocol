// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The exit client alone on the compiled price program: no service and no keeper, and no written price or check. A pool
// price (the price program's own account) and a Pyth price (the program's reading of a push account).

const PUSH: Address = Address::new_from_array([0x5E; 32]);
const PYTH_RECEIVER: Address = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");

fn named_portfolio(user: &str) -> serde_json::Value { serde_json::json!({ "portfolio": portfolio_of(user).to_string(), "limit": "1" }) }

impl World {
    fn contracts_of(&self, p: &Pool, user: &str) -> u64 { self.position(p, portfolio_of(user)).map_or(0, |l| l.raw) }
    /// The command as the client builds it, sent with the wallet's signature alone, and measured.
    #[track_caller]
    fn real_command(&mut self, coin: Coin, user: &str, command: &str, args: serde_json::Value, label: &str) -> Vec<Instruction> {
        let ixs = self.command(coin, user, command, args);
        let out = self.sends(user, &ixs);
        measured_real(label, &out);
        ixs
    }
    fn one_slot_on(&mut self) {
        let (slot, now) = self.now();
        self.clock(slot + 1, now);
    }
    /// The push account of the feed shows `price` (for ten coins, in USDC millionths), published `age` seconds ago.
    fn pyth_publishes(&mut self, mint: Address, price: u64, age: i64) {
        let (slot, now) = self.now();
        let mut d = vec![0u8; 133];
        for (at, value) in [(0, 0xcdf4_7e9d_6323_f122u64), (73, price * 10), (81, price / 100), (93, (now - age) as u64), (125, slot)] {
            d[at..at + 8].copy_from_slice(&value.to_le_bytes());
        }
        d[40] = 1;
        d[41..73].copy_from_slice(mint.as_ref());
        d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
        self.put_input(PUSH, PYTH_RECEIVER, d);
    }
    fn ix_read_pyth(&self, p: &Pool) -> Instruction {
        Instruction { program_id: feed(), data: vec![5], accounts: vec![w(p.price()), r(PUSH)] }
    }
    /// One fill on a Pyth price with the reading, the record, the crank and the check ahead of it.
    #[track_caller]
    fn pyth_fill(&mut self, p: &Pool, user: &str, buys: bool, quantity: u64, adds: bool) -> Outcome {
        self.pass(1);
        self.pyth_publishes(p.site.mint, 50_000_000, 0);
        let mut ixs = vec![compute_limit(1_400_000), self.ix_read_pyth(p), self.ix_record(p), self.ix_bring(p)];
        if adds { ixs.push(self.ix_check(p)); }
        for k in [p.portfolio, portfolio_of(user)] {
            if self.position(p, k).is_some() { ixs.push(self.ix_refresh(p, k)); }
        }
        ixs.push(self.ix_trade(p, user, buys, false, quantity));
        let out = send(self, &[&wallet(user)], &ixs);
        assert!(out.accepted, "{} from {}", out.error, out.program);
        out
    }
}

/// Bob is short twice what alice is long, so the pool is long and alice's close adds to it.
fn real_coin() -> (World, Pool, RealPool, u64) {
    let (mut world, p, rp) = World::real_graduated();
    for user in ["alice", "bob"] { world.trader(user, 100 * USDC); }
    let quantity = world.capacity(&p) / 16;
    let out = world.real_fill(&p, &rp, "bob", false, 2 * quantity);
    measured_real("opening fill (look, record, crank, check, refresh, trade)", &out);
    let out = world.real_fill(&p, &rp, "alice", true, quantity);
    measured_real("reducing fill (look, record, crank, check, refresh, trade)", &out);
    // a reduction pays the pool's half-spread of 30 basis points on a pool price
    let mark = world.mark(&p);
    assert_eq!(world.u(p.matcher, 16), mark + (mark * 30).div_ceil(10_000), "at mark {mark}");
    assert_eq!((world.contracts_of(&p, "alice"), world.contracts_of(&p, "bob")), (quantity, 2 * quantity));
    (world, p, rp, quantity)
}

#[test]
fn the_exit_client_alone_closes_an_adding_position_on_a_pool_price() {
    let (mut world, p, rp, _) = real_coin();
    let coin = Coin { pool: p };
    // the last look of anybody is one slot old
    world.looks(&rp, 1);
    world.one_slot_on();
    let ixs = world.real_command(coin, "alice", "close", named_portfolio("alice"), "adding close through the exit client");
    let price = world.u(rp.price, 224) >> 16;
    assert_eq!(price, world.now().0, "the client's own look");
    assert!(ixs.iter().any(|ix| ix.program_id == feed() && ix.data == [2]), "the price source's instruction");
    assert_eq!(world.contracts_of(&p, "alice"), 0);
}

/// A pool that takes no look holds back a close that reduces the pool for as long as the last look is at most 150 slots
/// old. After that the exit client builds it without a look, and the pool takes it on the mark.
#[test]
fn a_close_goes_on_where_the_pool_takes_no_look_any_more() {
    let (mut world, p, rp, quantity) = real_coin();
    let coin = Coin { pool: p };
    // the pool's status names no open pool from here on
    let mut pool = world.data(rp.pool);
    pool[0..8].copy_from_slice(&0u64.to_le_bytes());
    world.put_input(rp.pool, RAYDIUM, pool);
    world.one_slot_on();
    // the half of bob's short that the pool offsets
    let mut half = named_portfolio("bob");
    half["amount"] = serde_json::json!(quantity.to_string());
    half["limit"] = serde_json::json!("1000000000000");
    let early = world.asks_client(coin, "bob", "close", half.clone());
    let traded = early.is_ok_and(|ixs| ixs.iter().any(|ix| ix.program_id == core() && ix.data[0] == 23));
    assert!(!traded, "a look of 1 to 150 slots ago");
    world.pass(61);
    let ixs = world.command(coin, "bob", "close", half);
    assert!(ixs.iter().all(|ix| ix.program_id != feed()), "no look can be taken");
    let out = world.sends("bob", &ixs);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    assert_eq!((world.contracts_of(&p, "bob"), world.contracts_of(&p, "alice")), (quantity, quantity));
}

#[test]
fn after_a_silence_the_exit_client_brings_the_pool_price_back_itself() {
    let (mut world, p, _, quantity) = real_coin();
    let coin = Coin { pool: p };
    // nobody looks for ten minutes
    world.pass(600);
    // While no price can be had, `close` is the price steps alone: each brings the source nearer to its publication.
    let trades = |ixs: &[Instruction]| ixs.iter().any(|ix| ix.program_id == core() && ix.data[0] == 23);
    let mut looks = 0;
    let ixs = loop {
        let ixs = world.command(coin, "alice", "close", named_portfolio("alice"));
        if trades(&ixs) { break ixs; }
        assert!(ixs.iter().any(|ix| ix.program_id == feed() && ix.data == [2]), "the price source's instruction");
        let out = world.sends("alice", &ixs);
        assert!(out.accepted, "{}", out.error);
        looks += 1;
        assert!(looks < 20, "the price does not come back");
        assert_eq!(world.contracts_of(&p, "alice"), quantity);
        world.pass(between_looks());
    };
    println!("[real] after a silence of the pool source: the close is taken after {looks} looks of the client, 7 s apart");
    assert!(looks >= 8, "a silent source takes additions after eight samples: {looks}");
    let out = world.sends("alice", &ixs);
    measured_real("adding close after the silence", &out);
    assert_eq!(world.contracts_of(&p, "alice"), 0);
    let got = world.does(coin, "alice", "withdraw", serde_json::json!({ "portfolio": portfolio_of("alice").to_string() }));
    assert!(got > 90 * USDC, "{got}");
}

#[test]
fn a_fall_through_real_swaps_and_looks_is_liquidated_and_paid_out() {
    let (mut world, p, rp) = World::real_graduated();
    let coin = Coin { pool: p };
    let mint = p.site.mint;
    for user in ["bob", "carol"] { world.trader(user, 100 * USDC); }
    // Bob is short one capacity of the pool, alice long half of it on 36 % of its value: the pool is long, so a sale
    // adds to it.
    let quantity = world.capacity(&p);
    let notional = quantity / 2 * world.mark(&p) / 1_000_000;
    let paid = notional * 36 / 100 + more_fee(notional);
    world.trader("alice", paid);
    let out = world.real_fill(&p, &rp, "bob", false, quantity);
    measured_real("bob opens short", &out);
    let out = world.real_fill(&p, &rp, "alice", true, quantity / 2);
    measured_real("alice opens long", &out);
    assert_eq!((world.contracts_of(&p, "alice"), world.contracts_of(&p, "bob")), (quantity / 2, quantity));
    let start = world.spot(&rp);
    world.dump(&rp, mint, 4_000);
    let spot = world.spot(&rp);
    assert!(spot < start * 61 / 100, "{spot} of {start}");
    let (mut rounds, mut liquidated, mut taken, mut highest) = (0u32, false, 0u32, i64::MIN);
    while world.u(rp.price, 16) > spot + spot / 200 || world.mark(&p) > spot + spot / 100 {
        rounds += 1;
        assert!(rounds < 600, "the mark does not arrive: {} of {spot}", world.mark(&p));
        world.pass(between_looks());
        let ixs = world.current(&p, &rp);
        world.must(&ixs, &[]);
        // What the pool pays for a sale that adds to it, against its source, while the record is behind.
        if rounds % 8 == 0 {
            let mut taker = world.clone();
            let out = taker.real_fill(&p, &rp, "carol", false, quantity / 4);
            if out.accepted {
                taken += 1;
                let price = taker.u(p.matcher, 16);
                highest = highest.max((price as i64 - spot as i64) * 10_000 / spot as i64);
            }
        }
        if !liquidated && rounds % 4 == 0 {
            let args = serde_json::json!({ "portfolio": portfolio_of("alice").to_string() });
            if let Ok(ixs) = world.asks_client(coin, "stranger", "liquidate", args) {
                let mut trial = world.clone();
                if trial.sends("stranger", &ixs).accepted {
                    let out = world.sends("stranger", &ixs);
                    measured_real("liquidation through the exit client", &out);
                    liquidated = true;
                }
            }
        }
    }
    assert!(liquidated, "alice is not liquidated");
    println!("[real] fall of 40 %: the mark arrives after {rounds} looks, {taken} adding sales accepted, the highest {highest} bps from spot");
    assert_eq!((taken, highest), (4, -32), "the pool buys behind its source on the way down, and always below it");
    let cash = world.tokens(quote_of("bob"));
    world.looks(&rp, 10);
    world.real_command(coin, "bob", "close", serde_json::json!({ "portfolio": portfolio_of("bob").to_string(), "limit": "1000000000000" }),
        "bob closes after the fall");
    assert_eq!(world.contracts_of(&p, "bob"), 0);
    world.real_command(coin, "bob", "withdraw", serde_json::json!({ "portfolio": portfolio_of("bob").to_string() }), "bob is paid out");
    let bob = world.tokens(quote_of("bob")) - cash;
    let cash = world.tokens(quote_of("alice"));
    if world.u(portfolio_of("alice"), pfl::CAPITAL) > 0 {
        world.real_command(coin, "alice", "withdraw", serde_json::json!({ "portfolio": portfolio_of("alice").to_string() }), "alice is paid out");
    }
    let alice = world.tokens(quote_of("alice")) - cash;
    println!("[real] paid out: alice {alice} of {paid}, bob {bob} of 100000000");
    assert!(bob > 100 * USDC && alice < paid / 2, "{alice} {bob}");
}

#[test]
fn the_exit_client_alone_closes_on_a_pyth_price_and_refuses_an_old_publication() {
    let mut world = World::reserved();
    let site = site_a();
    let key = price_key(site.mint, 1);
    // What names the source is written as Pyth's `Init` leaves it: `Init` takes only the feeds of SOL and JUP, so it is
    // not shown here. Price, time and slots are the program's own reading of the publication.
    let mut data = world.data(key);
    for at in [73..89, 93..101, 125..133, 208..216] { data[at].fill(0); }
    data[8] = 2;
    data[12..16].fill(0);
    data[109..117].copy_from_slice(&120u64.to_le_bytes());
    data[117..125].copy_from_slice(&500u64.to_le_bytes());
    data[136..168].copy_from_slice(PUSH.as_ref());
    data[168..200].copy_from_slice(site.mint.as_ref());
    data[224..232].fill(0);
    world.put_price(key, data);
    world.pass(1);
    world.pyth_publishes(site.mint, 50_000_000, 0);
    let read = Instruction { program_id: feed(), data: vec![5], accounts: vec![w(key), r(PUSH)] };
    assert!(send(&mut world, &[], &[read]).accepted, "Pyth's reading");
    let g = world.graduation();
    let out = send(&mut world, &[], &g.ixs());
    measured_real("market start on a Pyth price", &out);
    let p = g.pool;
    let coin = Coin { pool: p };
    for user in ["alice", "bob"] { world.trader(user, 100 * USDC); }
    let quantity = world.capacity(&p) / 16;
    world.pyth_fill(&p, "bob", false, 2 * quantity, true);
    let out = world.pyth_fill(&p, "alice", true, quantity, false);
    measured_real("reducing fill on a Pyth price", &out);
    // a reduction pays the pool's half-spread of 30 basis points, on Pyth too
    let mark = world.mark(&p);
    assert_eq!(world.u(p.matcher, 16), mark + (mark * 30).div_ceil(10_000), "at mark {mark}");
    // the half-spread of an addition is at least 50 basis points
    let mut adds = world.clone();
    adds.pyth_fill(&p, "alice", false, 4 * quantity, true);
    let mark = adds.mark(&p);
    assert!(adds.u(p.matcher, 16) <= mark * 9_950 / 10_000, "{} at mark {mark}", adds.u(p.matcher, 16));

    // the publication is one slot old: the client copies, records and checks it itself
    let mut fresh = world.clone();
    fresh.pass(30);
    fresh.pyth_publishes(site.mint, 50_000_000, 0);
    fresh.one_slot_on();
    let ixs = fresh.real_command(coin, "alice", "close", named_portfolio("alice"), "adding close on a Pyth price");
    assert!(ixs.iter().any(|ix| ix.program_id == feed() && ix.data == [5]), "Pyth's reading");
    assert_eq!(fresh.contracts_of(&p, "alice"), 0);
    // 100 seconds old is taken, more than 120 is refused in words
    let mut older = world.clone();
    older.pass(300);
    older.pyth_publishes(site.mint, 50_000_000, 100);
    older.real_command(coin, "alice", "close", named_portfolio("alice"), "adding close on a publication of 100 s");
    let mut old = world.clone();
    old.pass(300);
    old.pyth_publishes(site.mint, 50_000_000, 130);
    old.declines(coin, "alice", "close", named_portfolio("alice"), "published 130 s ago and the programs take at most 120 s");
    old.pyth_publishes(site.mint, 50_000_000, 0);
    old.real_command(coin, "alice", "close", named_portfolio("alice"), "adding close once Pyth has published");
}

/// The guarantee of `CheckMark` is about the observation that it read: the pool moves and is looked at again in the same
/// slot, and the check taken before quotes as it did. The next check takes the new look.
#[test]
fn a_later_look_of_the_slot_changes_nothing_for_a_checked_quote() {
    let (mut world, p, rp, quantity) = real_coin();
    world.looks(&rp, 1);
    world.pass(1);
    let mut ixs = world.current(&p, &rp).to_vec();
    ixs.push(world.ix_check(&p));
    world.must(&ixs, &[]);
    let checked = world.data(p.matcher)[32..56].to_vec();
    let sells = |world: &mut World| {
        let mut ixs = vec![compute_limit(1_400_000)];
        for k in [p.portfolio, portfolio_of("alice")] { ixs.push(world.ix_refresh(&p, k)); }
        ixs.push(world.ix_trade(&p, "alice", false, false, 2 * quantity));
        let out = send(world, &[&wallet("alice")], &ixs);
        assert!(out.accepted, "{} from {}", out.error, out.program);
        world.u(p.matcher, 16)
    };
    let before = sells(&mut world.clone());
    world.dump(&rp, p.site.mint, 300);
    let look = world.ix_look(&rp);
    world.must(&[look], &[]);
    assert!(world.u(rp.price, 224) & 0xFFFF >= 250, "the look saw the fall");
    assert_eq!(world.data(p.matcher)[32..56].to_vec(), checked);
    assert_eq!(sells(&mut world.clone()), before, "the checked observation");
    let check = world.ix_check(&p);
    world.must(&[check], &[]);
    let after = sells(&mut world);
    assert!(after < before - before / 50, "a new check takes the new look: {after} against {before}");
}

/// The market was cranked in this slot and the source has moved since: no look can go ahead of the execution without leaving
/// the price account and the market apart. The client brings the price first, in transactions of their own, and nobody else
/// has to send anything.
#[test]
fn an_execution_behind_a_moved_price_brings_that_price_alone_first() {
    let (mut world, p, rp, _) = real_coin();
    let coin = Coin { pool: p };
    let args = serde_json::json!({ "nonce": 1, "flags": 0, "minOut": "1", "maxForfeit": MAX.to_string() });
    world.does(coin, "alice", "request-redeem", args);
    world.looks(&rp, 3);
    // the next look holds the fall back, the one behind it publishes it
    world.dump(&rp, p.site.mint, 300);
    world.looks(&rp, 1);
    world.pass(between_looks());
    let cranked = [world.ix_record(&p), world.ix_bring(&p)];
    world.must(&cranked, &[]);
    let args = serde_json::json!({ "nonce": 1 });
    assert!(world.brings_prices(coin, "alice", "execute", &args) > 0, "the price goes before the execution");
    let ixs = world.command(coin, "alice", "execute", args);
    let at = |program: Address, data: u8| ixs.iter().position(|ix| ix.program_id == program && ix.data[0] == data);
    let (look, execution) = (at(feed(), 2), at(wrapper(), 21));
    assert!(look.is_some() && look < execution, "the look and the execution in one transaction");
    assert!(at(adapter_program(), 2).is_none() && at(wrapper(), 25).is_none(), "and no step of the price that a refusal would roll back");
    let out = world.sends("alice", &ixs);
    measured_real("execution with a look", &out);
    assert_eq!(world.u(rp.price, 224) >> 16, world.now().0, "the look of the execution");
}
