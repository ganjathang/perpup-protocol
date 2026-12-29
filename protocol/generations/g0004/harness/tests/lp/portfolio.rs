// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// AssertPortfolio (17): the conditions that a trader signs beside a trade, on states that trades made and
// on constructed ones, and whole packets that fail with them.

const ERR_MALFORMED: u32 = 1403;
const ERR_ACCOUNTS: u32 = 1411;
const ERR_MARKET_ID: u32 = 1465;
const ERR_PORTFOLIO: u32 = 1472;
/// The code of each bit of the mask.
const CONDITIONS: [u32; 8] = [1460, 1461, 1462, 1463, 1466, 1467, 1468, 1469];
/// The masks before a trade, after it, and around an exit.
const BEFORE: u8 = 0x81;
const AFTER: u8 = 0x89;
const EXIT: u8 = 0xf1;
/// Open interest and raw units of the long side; the short side follows each by 8.
const OI_LONG: usize = 320;
const RAW_LONG: usize = 336;

#[derive(Clone, Copy, Debug, PartialEq)]
struct Claim { mask: u8, market: u64, side: u8, quantity: u64, profit: u64, free: u64, backing: u64, effective: u64 }
impl Claim {
    fn ix(&self, portfolio: Address, market: Address) -> Instruction {
        let mut data = vec![17, self.mask];
        data.extend(self.market.to_le_bytes());
        data.push(self.side);
        for v in [self.quantity, self.profit, self.free, self.backing, self.effective] { data.extend(v.to_le_bytes()); }
        wrapper_ix(data, vec![r(portfolio), r(market)])
    }
    fn with(self, mask: u8) -> Self { Claim { mask, ..self } }
    /// The same with the value of `bit` just off its condition.
    fn broken(self, bit: usize) -> Self {
        let mut c = self;
        match bit {
            0 => c.quantity += 1,
            2 => c.profit -= 1,
            3 => c.free += 1,
            4 => c.profit += 1,
            5 => c.free -= 1,
            6 => c.backing += 1,
            7 => c.effective += 1,
            _ => panic!("bit 1 has no value"),
        }
        c
    }
}

impl World {
    /// Everything that holds of `portfolio` in the pool's market, as Core counts it.
    fn claim_of(&self, p: &Pool, portfolio: Address) -> Claim {
        let leg = self.position(p, portfolio);
        let (side, quantity, profit) = leg.map_or((0, 0, 0), |l| (l.side, l.raw, l.profit));
        let other = if side == 1 { 0 } else { 8 };
        let (oi, units) = (self.u(p.market, OI_LONG + other), self.u(p.market, RAW_LONG + other));
        let free = self.u(portfolio, pfl::CAPITAL);
        Claim { mask: 0, market: self.u(p.market, mkt::ID), side, quantity, profit, free,
            backing: free + self.u(portfolio, pfl::LOCKED),
            effective: if units <= oi { quantity } else { part(quantity, oi, units) } }
    }
    #[track_caller]
    fn holds(&self, what: &str, ix: Instruction) {
        let out = send(&mut self.clone(), &[], &[compute_limit(1_400_000), ix]);
        assert!(out.accepted, "{what}: {} from {}", out.error, out.program);
        assert!(out.changed.is_empty() && out.calls.is_empty(), "{what}: it reads only");
    }
    #[track_caller]
    fn fails(&self, what: &str, ix: Instruction, code: u32) { self.refused(what, ix, &[], "Wrapper", code); }
    /// Tom's position with the pool's gain booked and not paid: he has not paid his loss.
    fn owing() -> (Self, Pool) {
        let (mut world, p) = Self::positioned(DOWN);
        world.refresh(&p, p.portfolio);
        assert!(world.position(&p, p.portfolio).unwrap().profit > 1);
        (world, p)
    }
    /// The bytes of the position of `portfolio` in the pool's market, and where they lie.
    fn leg(&self, p: &Pool, portfolio: Address) -> (usize, Vec<u8>) {
        let at = pfl::LEGS + usize::from(self.position(p, portfolio).unwrap().place) * pfl::LEG;
        (at, self.data(portfolio)[at..at + pfl::LEG].to_vec())
    }
}

#[test]
fn every_condition_decides_alone_and_the_lowest_bit_first() {
    let (mut world, p) = World::owing();
    world.trader("idle", USDC);
    for (who, k) in [("tom, long", portfolio_of("tom")), ("the pool, short with a gain", p.portfolio),
        ("nobody's position", portfolio_of("idle"))] {
        let claim = world.claim_of(&p, k);
        let open = claim.effective != 0;
        // Bit 1 asks for a position that is worth nothing.
        let all: u8 = if open { 0xfd } else { 0xff };
        world.holds(who, claim.with(all).ix(k, p.market));
        world.holds(who, claim.with(0).ix(k, p.market));
        for (bit, code) in CONDITIONS.iter().enumerate() {
            let one = 1u8 << bit;
            let wrong = match bit { 1 => claim, 2 if claim.profit == 0 => continue, _ => claim.broken(bit) };
            if bit != 1 || open { world.fails(&format!("{who}, bit {bit}"), wrong.with(one).ix(k, p.market), *code); }
            // Bits 2 and 4 read one value, and so do 3 and 5.
            let same = match bit { 2 | 4 => 0x14, 3 | 5 => 0x28, _ => one };
            world.holds(&format!("{who}, bit {bit} not selected"), wrong.with(all & !same).ix(k, p.market));
        }
        world.fails("another side", Claim { side: claim.side ^ 3, ..claim }.with(1).ix(k, p.market), 1460);
        // A bound is no equality.
        let room = Claim { profit: claim.profit + 1, free: claim.free - 1, ..claim };
        world.holds("room above the gain and below the capital", room.with(0x0c).ix(k, p.market));
    }
    let pool = world.claim_of(&p, p.portfolio);
    let bad = Claim { side: 3, quantity: 1, profit: pool.profit - 1, free: pool.free + 1, backing: 0,
        effective: pool.effective + 1, ..pool };
    for mask in 1..=255u8 {
        let first = CONDITIONS[mask.trailing_zeros() as usize];
        world.fails(&format!("selection {mask:#x}"), bad.with(mask).ix(p.portfolio, p.market), first);
    }
}

#[test]
fn it_reads_one_portfolio_and_one_market_of_the_exchange() {
    let (world, p) = World::owing();
    let (tom, market) = (portfolio_of("tom"), p.market);
    let claim = world.claim_of(&p, tom).with(0xfd);
    let ix = claim.ix(tom, market);
    let shaped = |change: &dyn Fn(&mut Instruction)| { let mut ix = ix.clone(); change(&mut ix); ix };
    world.fails("a byte short", shaped(&|ix| { ix.data.pop(); }), ERR_MALFORMED);
    world.fails("a byte more", shaped(&|ix| ix.data.push(0)), ERR_MALFORMED);
    world.fails("an account more", shaped(&|ix| ix.accounts.push(r(dex()))), ERR_ACCOUNTS);
    world.fails("an account short", shaped(&|ix| { ix.accounts.pop(); }), ERR_ACCOUNTS);
    world.fails("one account twice", shaped(&|ix| ix.accounts[1] = ix.accounts[0].clone()), ERR_ACCOUNTS);
    world.fails("the two swapped", shaped(&|ix| ix.accounts.swap(0, 1)), ERR_PORTFOLIO);
    world.fails("no portfolio there", shaped(&|ix| ix.accounts[0] = r(named("nothing"))), ERR_PORTFOLIO);
    world.fails("no market there", shaped(&|ix| ix.accounts[1] = r(named("nothing"))), ERR_MARKET_ID);
    // A trade beside it makes both accounts writable for the whole transaction.
    world.holds("writable accounts", shaped(&|ix| for a in &mut ix.accounts { a.is_writable = true }));

    let patched = |k: Address, change: &dyn Fn(&mut Account)| world.clone().tap(|w| w.patch(k, |a| change(a)));
    for (k, code, owner) in [(tom, ERR_PORTFOLIO, 8), (market, ERR_MARKET_ID, 16)] {
        for (what, change) in [
            ("another program's account", &(|a: &mut Account| a.owner = third_party()) as &dyn Fn(&mut Account)),
            ("a byte less", &|a| { a.data.pop(); }),
            ("a byte more in it", &|a| a.data.push(0)),
            ("another record", &|a| a.data[0] ^= 1),
            ("a closed record", &|a| a.data[..4].copy_from_slice(b"DAED")),
            ("another exchange", &|a| a.data[owner] ^= 1),
            ("another exchange in the last word", &|a| a.data[owner + 31] ^= 1),
        ] {
            patched(k, change).fails(what, ix.clone(), code);
        }
    }
    world.fails("another number", Claim { market: claim.market + 1, ..claim }.ix(tom, market), ERR_MARKET_ID);
    world.fails("the number zero", Claim { market: 0, ..claim }.ix(tom, market), ERR_MARKET_ID);
    patched(market, &|a| a.data[mkt::ID..mkt::ID + 8].fill(0))
        .fails("a market without a number", Claim { market: 0, ..claim }.ix(tom, market), ERR_MARKET_ID);
    for status in [1, 2] { patched(market, &|a| a.data[mkt::STATUS] = status).holds("a market that ends", ix.clone()); }
    patched(market, &|a| a.data[mkt::STATUS] = 3).fails("a market that ended", ix, ERR_MARKET_ID);
}

#[test]
fn it_finds_the_position_in_every_place_and_refuses_a_doubtful_one() {
    let (world, p) = World::owing();
    let k = p.portfolio;
    let claim = world.claim_of(&p, k).with(0xfd);
    let (at, leg) = world.leg(&p, k);
    let empty = world.clone().tap(|w| w.patch(k, |a| a.data[at..at + pfl::LEG].fill(0)));
    let mut other = leg.clone();
    other[8] ^= 1;
    other[16] ^= 1;
    let place = |i: usize, leg: &[u8]| {
        let leg = leg.to_vec();
        move |a: &mut Account| a.data[pfl::LEGS + i * pfl::LEG..][..pfl::LEG].copy_from_slice(&leg)
    };
    for i in 0..8 {
        let mut world = empty.clone();
        // Seven positions in other markets around it.
        for j in 0..8 { world.patch(k, place(j, if i == j { &leg } else { &other })); }
        world.holds(&format!("place {i}"), claim.ix(k, p.market));
        let mut twice = world.clone();
        twice.patch(k, place((i + 3) % 8, &leg));
        twice.fails("two positions", claim.ix(k, p.market), ERR_PORTFOLIO);
        for (what, byte) in [("the number of another market", 8), ("the address of another market", 16)] {
            let mut wrong = leg.clone();
            wrong[byte] ^= 1;
            let mut world = world.clone();
            world.patch(k, place(i, &wrong));
            world.fails(what, claim.ix(k, p.market), ERR_PORTFOLIO);
        }
        let mut idle = leg.clone();
        idle[0] = 0;
        world.patch(k, place(i, &idle));
        let nothing = Claim { mask: 0xff, side: 0, quantity: 0, profit: 0, effective: 0, ..claim };
        world.holds("a place that is not in use", nothing.ix(k, p.market));
    }
}

/// Sides that were cut, amounts beyond 64 bits in the product, positions without a side and full books.
#[test]
fn it_counts_the_contracts_as_core_does() {
    let (world, p) = World::owing();
    let k = portfolio_of("tom");
    let (at, _) = world.leg(&p, k);
    let mut draw = Draw(0x2545_f491_4f6c_dd1d);
    let edges = [(11, 9, 7), (11, 8, 7), (3, 1, 2), (1_000, 1, 999), (5, 5, 5), (0, 0, 0), (5, 0, 5),
        (MAX, MAX - 1, MAX), (MAX, 1, MAX - 1), (1, MAX, 1)];
    let drawn: Vec<(u64, u64, u64)> = (0..60).map(|_| {
        let units = draw.next() >> draw.below(63);
        (units, draw.below(units), draw.below(units))
    }).collect();
    let mut cut = 0;
    for (units, contracts, raw) in edges.into_iter().chain(drawn) {
        for side in [1u8, 2] {
            let mut world = world.clone();
            let other = if side == 1 { 0 } else { 8 };
            world.patch(k, |a| { a.data[at + 1] = side; put(&mut a.data, at + 48, &raw.to_le_bytes()); });
            world.patch(p.market, |a| {
                put(&mut a.data, OI_LONG + other, &contracts.to_le_bytes());
                put(&mut a.data, RAW_LONG + other, &units.to_le_bytes());
            });
            let claim = world.claim_of(&p, k);
            cut += u32::from(claim.effective < raw);
            let nothing = u8::from(claim.effective == 0) << 1;
            world.holds(&format!("{raw} of {units} units, {contracts} contracts"), claim.with(0xfd | nothing).ix(k, p.market));
            let more = Claim { effective: claim.effective.wrapping_add(1), ..claim };
            world.fails("a contract more", more.with(0x80).ix(k, p.market), 1469);
            if nothing == 0 { world.fails("still worth something", claim.with(2).ix(k, p.market), 1461); }
        }
    }
    assert!(cut > 60, "{cut}");

    // What is left of a closed position is the gain that the market owes.
    let mut flat = world.clone();
    flat.patch(k, |a| {
        a.data[at + 1] = 0;
        put(&mut a.data, at + 48, &0u64.to_le_bytes());
        put(&mut a.data, at + 64, &77u64.to_le_bytes());
    });
    let claim = flat.claim_of(&p, k);
    assert_eq!((claim.side, claim.quantity, claim.profit, claim.effective), (0, 0, 77, 0));
    flat.holds("a gain without a side", claim.with(0xff).ix(k, p.market));

    let mut full = world.clone();
    full.patch_u64(k, pfl::CAPITAL, MAX);
    full.patch_u64(k, pfl::LOCKED, 1);
    let claim = Claim { free: MAX, backing: 0, ..world.claim_of(&p, k) };
    full.fails("a sum above 64 bits", claim.with(0x40).ix(k, p.market), 1468);
    full.patch_u64(k, pfl::LOCKED, 0);
    full.holds("the largest sum", Claim { backing: MAX, ..claim }.with(0x60).ix(k, p.market));
}

impl World {
    /// Refreshes, the assertion before, the trade, and the assertion after it.
    fn packet(&self, p: &Pool, user: &str, before: Claim, trade: Instruction, after: Claim) -> Vec<Instruction> {
        let k = portfolio_of(user);
        let mut ixs = vec![compute_limit(1_400_000)];
        for k in [p.portfolio, k] { if self.position(p, k).is_some() { ixs.push(self.ix_refresh(p, k)); } }
        ixs.extend([before.ix(k, p.market), trade, after.ix(k, p.market)]);
        ixs
    }
    /// What holds before the trade and after it, from the packet without assertions.
    fn reviewed(&self, p: &Pool, user: &str, trade: &Instruction) -> (Claim, Claim) {
        let k = portfolio_of(user);
        let mut world = self.clone();
        for k in [p.portfolio, k] { world.refresh(p, k); }
        let before = world.claim_of(p, k);
        world.must(&[compute_limit(1_400_000), trade.clone()], &[&wallet(user)]);
        (before, world.claim_of(p, k))
    }
    /// The packet is refused by its instruction `index` from behind, and no account keeps a trace of it.
    #[track_caller]
    fn rolls_back(&self, what: &str, ixs: &[Instruction], user: &str, from_behind: usize, code: u32) {
        let mut after = self.clone();
        let out = send(&mut after, &[&wallet(user)], ixs);
        assert!(out.matches(&Expect::Code("Wrapper", code)), "{what}: expected {code}, got {} from {}", out.error, out.program);
        assert_eq!(out.index as usize, ixs.len() - from_behind, "{what}");
        assert!(out.changed.is_empty(), "{what}: {:?} changed", out.changed);
    }
}

impl World {
    /// One reviewed trade between two assertions: it passes with all that holds, and with each condition broken that can be,
    /// before it and after it, the whole packet fails. Gives the bits that were broken before and after, and what the trader
    /// holds then.
    #[track_caller]
    fn fails_with_each(&mut self, p: &Pool, what: &str, user: &str, order: (bool, bool, u64)) -> ((u8, u8), Claim) {
        let (buys, only_reduces, quantity) = order;
        self.mark_checked(p);
        let trade = self.ix_trade(p, user, buys, only_reduces, quantity);
        let (before, after) = self.reviewed(p, user, &trade);
        let packet = |b: Claim, a: Claim| self.packet(p, user, b, trade.clone(), a);
        let mut done = self.clone();
        let ixs = packet(before.with(BEFORE), after.with(AFTER));
        let out = send(&mut done, &[&wallet(user)], &ixs);
        assert!(out.accepted, "{what}: {} from {}", out.error, out.program);
        assert_eq!(done.claim_of(p, portfolio_of(user)), after, "{what}");
        let plain: Vec<Instruction> = ixs.iter().filter(|ix| ix.program_id != wrapper()).cloned().collect();
        let alone = send(&mut self.clone(), &[&wallet(user)], &plain);
        println!("[measure] {what} with both assertions: {} CU, {} bytes; without: {} CU, {} bytes",
            out.cu, out.bytes, alone.cu, alone.bytes);
        assert!(out.bytes <= 1_232 && out.bytes - alone.bytes <= 146 && out.cu - alone.cu <= 2_000, "{what}");

        let selected = |c: Claim| if c.effective == 0 { 0xffu8 } else { 0xfd };
        let mut broken = (0u8, 0u8);
        for (bit, code) in CONDITIONS.iter().enumerate() {
            let break_it = |c: Claim| match bit {
                1 => (c.effective != 0).then_some(c.with(2)),
                2 => (c.profit != 0).then(|| c.broken(2).with(4)),
                _ => Some(c.broken(bit).with(1 << bit)),
            };
            if let Some(b) = break_it(before) {
                self.rolls_back(&format!("{what}, bit {bit} before"), &packet(b, after.with(selected(after))), user, 3, *code);
                broken.0 |= 1 << bit;
            }
            if let Some(a) = break_it(after) {
                self.rolls_back(&format!("{what}, bit {bit} after"), &packet(before.with(selected(before)), a), user, 1, *code);
                broken.1 |= 1 << bit;
            }
        }
        (broken, after)
    }
}

#[test]
fn a_trade_fails_with_each_condition_and_leaves_no_trace() {
    let (mut world, p) = World::positioned(50_000_000);
    world.trader("ann", 1_000 * USDC);
    let step = world.capacity(&p) / 8;
    world.trade(&p, "tom", false, true, 4 * step);
    world.trade(&p, "ann", true, false, step);
    let tom_holds = world.position(&p, portfolio_of("tom")).unwrap().raw;
    for (what, user, order) in [("an opening", "ann", (true, false, step)), ("a reduction", "tom", (false, true, step)),
        ("a full close", "tom", (false, true, tom_holds)), ("a turn to the other side", "ann", (false, false, 2 * step))] {
        world.fails_with_each(&p, what, user, order);
    }

    // Ann gains more than the pool loses. The rest is the loss of Tom, who is short and has not paid it.
    world.trade(&p, "ann", true, false, 2 * step);
    world.trade(&p, "tom", false, false, tom_holds + 2 * step);
    world.mark_to(&p, 55_000_000);
    let (broken, after) = world.fails_with_each(&p, "a reduction with an unpaid gain", "ann", (false, true, step));
    assert!(after.profit > 0 && after.effective > 0, "{after:?}");
    assert_eq!(broken, (0xff, 0xff), "every condition was broken before the trade and after it");
}

/// What the assertions are for: another trade came first, so that the same signed order does something else.
#[test]
fn a_trade_on_another_state_than_the_signed_one_is_refused() {
    let (mut world, p) = World::positioned(50_000_000);
    let step = world.capacity(&p) / 8;
    world.mark_checked(&p);
    let trade = world.ix_trade(&p, "tom", false, true, step);
    let (before, after) = world.reviewed(&p, "tom", &trade);
    let packet = |world: &World| world.packet(&p, "tom", before.with(BEFORE), trade.clone(), after.with(AFTER));
    let mut changed = world.clone();
    changed.trade(&p, "tom", false, true, step);
    changed.rolls_back("the position is smaller already", &packet(&changed), "tom", 3, 1460);
    // A worse price takes more of the capital than the reviewed minimum leaves.
    world.mark_to(&p, 49_000_000);
    world.rolls_back("the price moved", &packet(&world), "tom", 1, 1463);
}

/// Core accepts a fill of a part. The assertion after the trade does not.
#[test]
fn a_partial_fill_is_refused_by_the_assertion_after_it() {
    let (mut world, p) = World::graduated();
    world.trader("ann", 5_000 * USDC);
    let k = portfolio_of("ann");
    // At a higher mark the pool fills a part before the market's ceiling is reached.
    world.mark_to(&p, world.mark(&p) * 3 / 2);
    let asked = 3 * world.capacity(&p);
    world.mark_checked(&p);
    let trade = world.ix_trade(&p, "ann", true, false, asked);
    let (before, filled) = world.reviewed(&p, "ann", &trade);
    assert!(filled.quantity > 0 && filled.quantity < asked, "{} of {asked}", filled.quantity);
    let full = Claim { quantity: asked, effective: asked, free: 0, ..filled };
    let packet = |after: Claim| world.packet(&p, "ann", before.with(BEFORE), trade.clone(), after);
    world.rolls_back("the raw quantity", &packet(full.with(AFTER)), "ann", 1, 1460);
    world.rolls_back("the contracts alone", &packet(full.with(0x80)), "ann", 1, 1469);
    // Without it, the part is what the trader gets.
    world.must(&[compute_limit(1_400_000), before.with(BEFORE).ix(k, p.market), trade], &[&wallet("ann")]);
    assert_eq!(world.claim_of(&p, k).quantity, filled.quantity);
}

/// How much of a fill Core's rounding can hide: on a side that was cut, fills of 4 and of 3 millionths leave the same units and
/// contracts. Both packets pass the same two assertions, and no third fill does.
#[test]
fn rounding_hides_one_millionth_of_a_contract() {
    let (mut world, p) = World::graduated();
    for user in ["tom", "ann"] { world.trader(user, 1_000 * USDC); }
    for (user, units) in [("tom", 7), ("ann", 4)] { world.trade(&p, user, true, false, units); }
    let k = portfolio_of("tom");
    let (at, _) = world.leg(&p, p.portfolio);
    // 11 units long are worth `contracts`, which the pool is short.
    let cut = |contracts: u64| world.clone().tap(|w| {
        for at in [OI_LONG, OI_LONG + 8, RAW_LONG + 8] { w.patch_u64(p.market, at, contracts); }
        w.patch_u64(p.portfolio, at + 48, contracts);
    });
    let (mut before, mut after) = (vec![], vec![]);
    for (contracts, fill) in [(9, 4), (8, 3)] {
        let mut world = cut(contracts);
        world.mark_checked(&p);
        let (b, a) = world.reviewed(&p, "tom", &world.ix_trade(&p, "tom", false, true, fill));
        println!("{contracts} contracts, {fill} sold: {b:?} {a:?}");
        before.push((b.side, b.quantity, b.effective));
        after.push((a.side, a.quantity, a.effective));
    }
    assert_eq!((before[0], after[0]), ((1, 7, 5), (1, 2, 1)));
    assert_eq!((before[0], after[0]), (before[1], after[1]));
    let mut passed = vec![];
    for contracts in 1..=11 {
        let mut world = cut(contracts);
        let now = world.claim_of(&p, k);
        let signed = |(side, quantity, effective): (u8, u64, u64)| Claim { side, quantity, effective, ..now }.with(BEFORE);
        for fill in 1..=7 {
            world.mark_checked(&p);
            let ixs = world.packet(&p, "tom", signed(before[0]), world.ix_trade(&p, "tom", false, true, fill), signed(after[0]));
            if send(&mut world.clone(), &[&wallet("tom")], &ixs).accepted { passed.push((contracts, fill)); }
        }
    }
    assert!(passed.contains(&(9, 4)) && passed.contains(&(8, 3)), "{passed:?}");
    assert!(passed.iter().all(|(_, fill)| [3, 4].contains(fill)), "{passed:?}");
}

/// The end of a market: the conditions hold through it, the exits are bound on both sides, and the market that is made at the
/// same address afterwards is another one.
#[test]
fn the_conditions_follow_a_market_to_its_end() {
    let (mut world, p) = World::owing();
    let k = portfolio_of("tom");
    let step = world.capacity(&p) / 8;
    let signed: Vec<Vec<Instruction>> = [(false, true), (true, false)].into_iter().map(|(buys, only_reduces)| {
        world.mark_checked(&p);
        let trade = world.ix_trade(&p, "tom", buys, only_reduces, step);
        let (before, after) = world.reviewed(&p, "tom", &trade);
        world.packet(&p, "tom", before.with(BEFORE), trade, after.with(AFTER))
    }).collect();
    let recorded = world.claim_of(&p, k);
    world.wind_down(&p);
    // Nothing of the portfolio changed. A reduction signed before still does what was signed; the pool's matcher refuses an
    // opening.
    world.holds("the wind-down changes no value", recorded.with(0xfd).ix(k, p.market));
    let out = send(&mut world.clone(), &[&wallet("tom")], &signed[0]);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    let out = send(&mut world.clone(), &[&wallet("tom")], &signed[1]);
    assert!(!out.accepted && out.changed.is_empty() && out.program == "Matcher", "{} from {}", out.error, out.program);

    let exit = |world: &World, k: Address, step: Instruction, what: &str| {
        let mut done = world.clone();
        done.must(&[step.clone()], &[]);
        let (before, after) = (world.claim_of(&p, k).with(EXIT), done.claim_of(&p, k).with(EXIT));
        let packet = |a: Claim| [before.ix(k, p.market), step.clone(), a.ix(k, p.market)];
        world.clone().must(&packet(after), &[]);
        for bit in [0, 4, 5, 6, 7] {
            let out = send(&mut world.clone(), &[], &packet(after.broken(bit)));
            let refused = out.matches(&Expect::Code("Wrapper", CONDITIONS[bit]));
            assert!(refused && out.changed.is_empty(), "{what}, bit {bit}: {}", out.error);
        }
        done
    };
    for k in [k, p.portfolio] {
        world.refresh(&p, k);
        world = exit(&world, k, core_ix(vec![13], vec![w(p.market), w(k)]), "clearing");
    }
    world.must(&[core_ix(vec![16], vec![w(p.market)])], &[]);
    let place = world.position(&p, p.portfolio).expect("a gain to claim").place;
    world = exit(&world, p.portfolio, core_ix(vec![17, place], vec![w(p.market), w(p.portfolio)]), "the claim");
    world.claim(&p, k);
    world.must(&[world.ix_settle_fees(&p)], &[]);

    let old = world.claim_of(&p, k).with(0xff);
    world.holds("a resolved market", old.ix(k, p.market));
    world.close_market(&p);
    world.fails("a closed market", old.ix(k, p.market), ERR_MARKET_ID);
    world.reserve_again(&p);
    world.fails("the next market at the address", old.ix(k, p.market), ERR_MARKET_ID);
    world.holds("signed for the next market", world.claim_of(&p, k).with(0xff).ix(k, p.market));
}

/// Size and compute at the worst place of the position, with the wide division, and in a packet with the price round.
#[test]
fn what_the_assertions_cost() {
    let (mut world, p) = World::owing();
    let k = portfolio_of("tom");
    let (at, leg) = world.leg(&p, k);
    let mut most = 0;
    for (what, last, wide) in [("first place", false, false), ("last place", true, false),
        ("last place, wide product", true, true)] {
        let mut world = world.clone();
        world.patch(k, |a| {
            a.data[at..at + pfl::LEG].fill(0);
            a.data[pfl::LEGS + if last { 7 } else { 0 } * pfl::LEG..][..pfl::LEG].copy_from_slice(&leg);
        });
        if wide {
            let (at, _) = world.leg(&p, k);
            world.patch_u64(k, at + 48, MAX - 2);
            world.patch_u64(p.market, OI_LONG, MAX / 3);
            world.patch_u64(p.market, RAW_LONG, MAX - 1);
        }
        let out = send(&mut world.clone(), &[], &[world.claim_of(&p, k).with(0xfd).ix(k, p.market)]);
        assert!(out.accepted, "{what}: {}", out.error);
        println!("[measure] AssertPortfolio, {what}: {} CU, {} bytes", out.own_cu, out.bytes);
        most = most.max(out.own_cu);
    }
    let mut idle = world.clone();
    idle.trader("idle", USDC);
    let ix = idle.claim_of(&p, portfolio_of("idle")).with(0xff).ix(portfolio_of("idle"), p.market);
    let absent = send(&mut idle, &[], &[ix]);
    assert!(absent.accepted, "{}", absent.error);
    println!("[measure] AssertPortfolio, no position: {} CU", absent.own_cu);
    assert!(most <= 1_000, "{most}");

    let trade = world.ix_trade(&p, "tom", false, true, world.capacity(&p) / 8);
    world.pass(61);
    let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, DOWN) };
    world.deliver(&round);
    world.publish_round(p.site.mint, p.unit);
    let steps = [world.ix_record(&p), world.ix_crank(&p)];
    let mut priced = world.clone();
    priced.must(&steps, &[]);
    let (before, after) = priced.reviewed(&p, "tom", &trade);
    let mut ixs = world.packet(&p, "tom", before.with(BEFORE), trade, after.with(AFTER));
    ixs.splice(1..1, steps);
    let out = send(&mut world, &[&wallet("tom")], &ixs);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    println!("[measure] price round, two refreshes and a trade with both assertions: {} CU, {} bytes", out.cu, out.bytes);
    assert!(out.bytes <= 1_232, "{} bytes", out.bytes);
}

#[test]
fn the_client_reads_and_builds_the_assertion() {
    let (mut world, p) = World::owing();
    world.trader("idle", USDC);
    for k in [portfolio_of("tom"), p.portfolio, portfolio_of("idle")] {
        let claim = world.claim_of(&p, k).with(0xfd);
        let ask = serde_json::json!({ "holder": world.dumped(k) });
        let holds = world.answer(&p, None, serde_json::json!({}), ask)["holds"].clone();
        let mut args = holds.clone();
        args["portfolio"] = serde_json::json!(k.to_string());
        args["mask"] = serde_json::json!(claim.mask);
        let ix = built(&world.asked(&p, None, serde_json::json!({ "assertion": ["assertPortfolio", args] }))["built"]["assertion"]);
        assert_eq!(ix, claim.ix(k, p.market), "{holds}");
        world.holds("what the client read", ix);
    }
}

/// The client counts the position after a full fill as Core does, for the taker and for the pool, on sides that were cut.
#[test]
fn the_client_knows_the_holding_after_a_full_fill() {
    let (mut world, p) = World::graduated();
    for user in ["tom", "ann", "cat"] { world.trader(user, 1_000 * USDC); }
    for (user, buys) in [("tom", true), ("ann", false)] { world.trade(&p, user, buys, false, if buys { 9 } else { 4 }); }
    let holders = [portfolio_of("tom"), portfolio_of("ann"), p.portfolio];
    let places = holders.map(|k| world.leg(&p, k).0);
    let k_of = [world.u(p.market, 304), world.u(p.market, 312)];
    let mut draw = Draw(0x9e37_79b9_7f4a_7c15);
    let (mut kinds, mut cut) = (std::collections::BTreeMap::new(), 0);
    for _ in 0..6 {
        let (mut asked, mut done) = (vec![], vec![]);
        for _ in 0..12 {
            let mut world = world.clone();
            // The pool on one side, Ann on the other, Tom on either.
            let pool_side = 1 + draw.below(2);
            let sides = [1 + draw.below(2), 3 - pool_side, pool_side];
            let most = [12, 3_000][draw.below(2) as usize];
            let raws = [0; 3].map(|_: u64| 1 + draw.below(most));
            let units = [1, 2].map(|side| (0..3).filter(|i| sides[*i] == side).map(|i| raws[i]).sum::<u64>());
            let room = units[0].min(units[1]);
            let contracts = room - draw.below(room.div_ceil(2));
            for i in 0..3 {
                world.patch(holders[i], |a| {
                    a.data[places[i] + 1] = sides[i] as u8;
                    put(&mut a.data, places[i] + 48, &raws[i].to_le_bytes());
                    put(&mut a.data, places[i] + 56, &k_of[sides[i] as usize - 1].to_le_bytes());
                });
            }
            for side in 0..2 {
                world.patch_u64(p.market, OI_LONG + 8 * side, contracts);
                world.patch_u64(p.market, RAW_LONG + 8 * side, units[side]);
            }
            let user = ["tom", "tom", "tom", "cat"][draw.below(4) as usize];
            let k = portfolio_of(user);
            let before = world.claim_of(&p, k);
            // Against its own position the pool fills no more than that in one trade. Such an order asks for no more.
            let pool = world.claim_of(&p, p.portfolio).effective;
            let buys = if pool == 0 { pool_side == 2 } else { draw.below(2) == 0 };
            let room = if buys == (pool_side == 1) { pool } else { 2 * most };
            // Every third order is for exactly the position, if there is one.
            let exactly = before.effective > 0 && before.effective <= room && draw.below(3) == 0;
            let quantity = if exactly { before.effective } else { 1 + draw.below(room) };
            let taker = world.dumped(k);
            let (market, maker) = (world.dumped(p.market), world.dumped(p.portfolio));
            asked.push(serde_json::json!({ "market": market, "taker": taker, "maker": maker, "buys": buys,
                "quantity": quantity.to_string() }));
            world.trade(&p, user, buys, false, quantity);
            let after = world.claim_of(&p, k);
            let kind = match (before.side, after.side) { (0, _) => "opens", (_, 0) => "closes", (a, b) if a != b => "turns",
                _ if (before.side == 1) == buys => "adds", _ => "reduces" };
            *kinds.entry(kind).or_insert(0) += 1;
            cut += u32::from(units.iter().all(|u| *u > contracts));
            done.push([after, world.claim_of(&p, p.portfolio)]);
        }
        let answer = world.answer(&p, None, serde_json::json!({}), serde_json::json!({ "fills": asked }));
        for (told, held) in answer["fills"].as_array().unwrap().iter().zip(&done) {
            for (told, held) in told.as_array().unwrap().iter().zip(held) {
                let told = (told["side"].as_u64().unwrap() as u8, number(&told["quantity"]), number(&told["effective"]));
                assert_eq!(told, (held.side, held.quantity, held.effective));
            }
        }
        assert_eq!(answer["fills"].as_array().unwrap().len(), done.len());
    }
    println!("{kinds:?}, both sides cut in {cut}");
    assert!(kinds.len() == 5 && cut > 20, "{kinds:?}, {cut}");
}

trait Tap: Sized {
    fn tap(mut self, change: impl FnOnce(&mut Self)) -> Self { change(&mut self); self }
}
impl<T> Tap for T {}
