// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// FEE-BUFFER, part two of the gate of 11.6: what the Wrapper makes of the reward Core pays at the end of a
// market. Every sequence of losses, donations and insurance runs with the fees settled before the end, after
// it and at every step, with the market ended step by step and in one transaction. Every settlement is
// compared with the reference to the atom; the orders have to agree with each other and with the table.

#[derive(Clone, Copy)]
enum Event {
    /// Fees without a loss: two traders open and close.
    Trade,
    /// A short owes this much more than it owns and is liquidated. The numbers are the winners' quantities.
    Loss(u64, &'static [u64]),
    /// The same loss, and nobody liquidates.
    Open(u64, &'static [u64]),
    Buffer(u64),
    Insurance(u64),
    WindDown,
}
use Event::{Buffer, Insurance, Loss, Open, Trade, WindDown};

const SEED: u64 = 4 * USDC;
const UNIT: u64 = 1_000_000;
const ONE: &[u64] = &[UNIT];
/// Three winners whose parts of one loss do not divide evenly.
const THREE: &[u64] = &[700_001, 900_007, 1_399_992];
const LOSERS: [&str; 2] = ["loser 1", "loser 2"];
const WINNERS: [[&str; 3]; 2] = [["winner 1a", "winner 1b", "winner 1c"], ["winner 2a", "winner 2b", "winner 2c"]];

/// A row of the table of 11.6, or one of the sequences beside it. `dust` marks rounding that the case
/// measures; `unsolicited` is what the donations and the insurance leave to be counted as fee income.
struct Course { name: &'static str, events: &'static [Event], returned: u64, unsolicited: u64, dust: bool }
#[rustfmt::skip]
const COURSES: &[Course] = &[
    Course { name: "no loss, no donation", events: &[Trade], returned: SEED, unsolicited: 0, dust: false },
    Course { name: "loss 1.00", events: &[Loss(1_000_000, ONE)], returned: 3_000_000, unsolicited: 0, dust: false },
    Course { name: "loss 4.00", events: &[Loss(4_000_000, ONE)], returned: 0, unsolicited: 0, dust: false },
    Course { name: "loss 4.50", events: &[Loss(4_500_000, ONE)], returned: 0, unsolicited: 0, dust: false },
    Course { name: "donation 2.00, no loss", events: &[Trade, Buffer(2_000_000)], returned: SEED, unsolicited: 2_000_000, dust: false },
    Course { name: "loss 1.00, donation 2.00, loss 4.50", events: &[Loss(1_000_000, ONE), Buffer(2_000_000), Loss(4_500_000, ONE)], returned: 0, unsolicited: 500_000, dust: false },
    Course { name: "donation 2.00 during wind-down", events: &[Trade, WindDown, Buffer(2_000_000)], returned: SEED, unsolicited: 2_000_000, dust: false },
    Course { name: "loss 1.00, donation of 3 atoms during wind-down", events: &[Loss(1_000_000, ONE), WindDown, Buffer(3)], returned: 3_000_000, unsolicited: 3, dust: false },
    Course { name: "insurance 0.70 before and 0.30 during wind-down", events: &[Loss(1_000_000, ONE), Insurance(700_000), WindDown, Insurance(300_000)], returned: 3_000_000, unsolicited: 1_000_000, dust: false },
    Course { name: "insurance 0.70, loss 4.70", events: &[Insurance(700_000), Loss(4_700_000, ONE)], returned: 0, unsolicited: 700_000, dust: false },
    Course { name: "a loss shared by three winners", events: &[Loss(5_000_001, THREE)], returned: 0, unsolicited: 0, dust: true },
    Course { name: "loss 1.00 found in wind-down, the claim delayed", events: &[Open(1_000_000, ONE), WindDown], returned: 3_000_000, unsolicited: 0, dust: false },
    Course { name: "loss 4.50 found in wind-down, donation 2.00, claims delayed", events: &[Open(4_500_000, THREE), WindDown, Buffer(2_000_000)], returned: 0, unsolicited: 1_500_000, dust: true },
];

impl World {
    /// Core TradeDirect between two traders at the mark.
    fn trade_direct(&mut self, p: &Pool, long: &str, short: &str, mode: u8, quantity: u64) {
        self.crank(p);
        let data = [&[11, mode][..], &quantity.to_le_bytes(), &[0; 8]].concat();
        let accounts = vec![w(dex()), w(p.market), w(portfolio_of(long)), rs(at(long)), w(portfolio_of(short)), rs(at(short))];
        self.must(&[core_ix(data, accounts)], &[&wallet(long), &wallet(short)]);
    }
    /// Core's deposit into the market's buffer (24) or its orphan insurance (8), by anyone.
    fn ix_donate(&self, p: &Pool, op: u8, amount: u64) -> Instruction {
        core_ix([&[op][..], &amount.to_le_bytes()].concat(), vec![w(dex()), w(p.market), rs(at("carol")), w(quote_of("carol")), r(quote()), w(vault()), r(TOKEN)])
    }
    fn donate(&mut self, p: &Pool, op: u8, amount: u64) { self.must(&[self.ix_donate(p, op, amount)], &[&wallet("carol")]); }
    /// Core Liquidate in mode 0: a bankrupt position is closed against the buffer.
    fn liquidate(&mut self, p: &Pool, portfolio: Address) {
        self.crank(p);
        self.must(&[core_ix([&[12, 0][..], &[0; 8]].concat(), vec![w(dex()), w(p.market), w(portfolio), w(quote_of("carol")), r(quote()), w(vault()), r(TOKEN)])], &[]);
    }
    fn own(&self, portfolio: Address) -> u64 { self.u(portfolio, pfl::CAPITAL) + self.u(portfolio, pfl::LOCKED) }
    /// Rounds until the mark is at `price`, each at most a quarter from the last. No position is refreshed.
    /// From 100 USDC on the FEED quotes a tenth or a hundredth of a lot, so `price` is a multiple of that.
    fn mark_at(&mut self, p: &Pool, price: u64) {
        while self.mark(p) != price {
            self.show_toward(p, price);
            self.crank(p);
        }
    }
    /// The next round on the way to `price`, a multiple of what the FEED quotes there.
    fn show_toward(&mut self, p: &Pool, price: u64) { self.show_with(p, price, DEPTH) }
    fn show_with(&mut self, p: &Pool, price: u64, depth: u64) {
        let (unit, lots) = [(0, 1), (1, 10), (2, 100)].map(|(finer, lots)| (p.unit - finer, lots)).into_iter().find(|(_, lots)| price / lots < 100 * USDC).unwrap();
        let shown = self.shown(p);
        let next = price.clamp(shown - shown / 4, shown + shown / 4) / lots;
        self.pass(if next == self.u(p.reference(), 48) { 4 } else { 61 });
        let round = Round { unit, depth, ..self.round(p.site.mint, unit, next) };
        self.deliver(&round);
        self.must(&[ix_publish(p.site.mint, p.unit)], &[]);
        assert_eq!(self.shown(p), next * lots, "the round was accepted and shown");
    }
    /// Opens a short of `loser` against the winners and raises the mark until it owes `missing` atoms
    /// more than it owns.
    fn open_loss(&mut self, p: &Pool, round: usize, missing: u64, quantities: &[u64]) {
        let (loser, units) = (LOSERS[round], quantities.iter().sum::<u64>() / UNIT);
        let price = self.shown(p);
        self.next_round(p, price);
        self.crank(p);
        let mark = self.mark(p);
        self.trader(loser, units * mark / 5 * 2);
        for (user, quantity) in WINNERS[round].into_iter().zip(quantities) {
            self.trader(user, 1_000 * USDC);
            self.trade_direct(p, user, loser, 0, *quantity);
        }
        // The final price is a multiple of ten atoms, so the loser's collateral is made to fit.
        let more = (10 * units - (self.own(portfolio_of(loser)) + missing + mark * units) % (10 * units)) % (10 * units);
        if more > 0 { self.must(&[ix_collateral(loser, 6, more)], &[&wallet(loser)]); }
        self.mark_at(p, mark + (self.own(portfolio_of(loser)) + missing) / units);
    }
    fn happens(&mut self, p: &Pool, event: Event, round: &mut usize) {
        match event {
            Trade => {
                for user in ["trader 1", "trader 2"] { self.trader(user, 1_000 * USDC); }
                self.next_round(p, START);
                for mode in [0, 1] { self.trade_direct(p, "trader 1", "trader 2", mode, 1_234_567); }
            }
            Loss(missing, quantities) => {
                self.open_loss(p, *round, missing, quantities);
                self.liquidate(p, portfolio_of(LOSERS[*round]));
                for user in &WINNERS[*round][..quantities.len()] { self.must(&[self.ix_clear(p, portfolio_of(user))], &[]); }
                *round += 1;
            }
            Open(missing, quantities) => { self.open_loss(p, *round, missing, quantities); *round += 1; }
            Buffer(amount) => self.donate(p, 24, amount),
            Insurance(amount) => self.donate(p, 8, amount),
            WindDown => self.wind_down(p),
        }
    }
    fn ix_clear(&self, p: &Pool, portfolio: Address) -> Instruction { core_ix(vec![13], vec![w(dex()), w(p.market), w(portfolio)]) }
    fn ix_resolve(&self, p: &Pool) -> Instruction { core_ix(vec![16], vec![w(dex()), w(p.market)]) }
    fn ix_claim(&self, p: &Pool, portfolio: Address) -> Instruction { core_ix(vec![17], vec![w(dex()), w(p.market), w(portfolio)]) }
    fn ix_wind_down(&self, p: &Pool) -> Instruction { core_ix(vec![14], vec![w(p.market), rs(keeper().pubkey())]) }
    /// Everybody but the pool who has a portfolio, the losers first: their loss pays the winners.
    fn traders(&self) -> Vec<Address> {
        LOSERS.into_iter().chain(WINNERS.concat()).chain(["trader 1", "trader 2", "tess"]).map(portfolio_of).filter(|k| self.sim.get_account(k).is_some()).collect()
    }
    /// The instructions that end the market from here, claims included, found on a copy.
    fn ending(&self, p: &Pool) -> (Vec<Instruction>, usize) {
        let mut world = self.clone();
        let mut ixs = vec![];
        if world.status(p) == 0 {
            ixs.push(world.ix_wind_down(p));
            world.wind_down(p);
        }
        for k in world.traders() {
            if world.open_position(p, k).is_some() { ixs.push(world.ix_clear(p, k)); world.must(&[world.ix_clear(p, k)], &[]); }
        }
        ixs.push(world.ix_resolve(p));
        world.must(&[world.ix_resolve(p)], &[]);
        let claims: Vec<_> = world.traders().into_iter().filter(|k| world.position(p, *k).is_some_and(|l| l.profit > 0)).map(|k| world.ix_claim(p, k)).collect();
        let open = claims.len();
        (ixs.into_iter().chain(claims).collect(), open)
    }
    /// The clock at which anybody may start the wind-down.
    fn late(&mut self, p: &Pool) {
        if self.status(p) == 0 {
            let (slot, now) = self.now();
            self.clock(slot + STALE_SLOTS, now + 3_601);
        }
    }
}

fn attribution_cases(s: &mut Suite) {
    let p = pool_a();
    s.group = "FEE-BUFFER";
    for course in COURSES { course_cases(s, &p, course); }
    closed_at_once(s, &p);
    loss_order(s, &p);
    lot_rounding(s, &p);
    claim_orders(s, &p);
    width_cases(s, &p);
}

/// Every order of `items`.
fn permutations(items: &[Address]) -> Vec<Vec<Address>> {
    if items.is_empty() { return vec![vec![]]; }
    items.iter().flat_map(|first| {
        let rest: Vec<Address> = items.iter().copied().filter(|k| k != first).collect();
        permutations(&rest).into_iter().map(|tail| [vec![*first], tail].concat()).collect::<Vec<_>>()
    }).collect()
}

/// Resolved markets in which every winner still has a claim, the claims made in every order. All payouts
/// follow, and the final balance of everybody has to be the same in each order.
fn claim_orders(s: &mut Suite, p: &Pool) {
    let mut alone = World::graduated();
    alone.happens(p, Loss(5_000_001, THREE), &mut 0);
    // The pool is a fourth winner: it is long, against `tess`, while the price rises.
    let mut beside = World::graduated();
    beside.trader("tess", 1_000 * USDC);
    beside.next_round(p, START);
    beside.trade(p, "tess", false, 200_000);
    beside.happens(p, Loss(5_000_001, THREE), &mut 0);
    beside.refresh(p, p.portfolio);
    for (name, mut world, claims) in [("three winners", alone, 3), ("three winners and the pool", beside, 4)] {
        // The loss is above the buffer, so it has started the wind-down.
        assert_eq!(world.status(p), 1, "{name}");
        let everybody: Vec<Address> = world.traders().into_iter().chain([p.portfolio]).collect();
        for k in &everybody { if world.open_position(p, *k).is_some() { world.must(&[world.ix_clear(p, *k)], &[]); } }
        world.must(&[world.ix_resolve(p)], &[]);
        let open: Vec<Address> = everybody.iter().copied().filter(|k| world.position(p, *k).is_some_and(|l| l.profit > 0)).collect();
        assert_eq!(open.len(), claims, "{name}: every winner has an open claim");
        let mut first: Option<Vec<(String, u64)>> = None;
        for order in permutations(&open) {
            let names: Vec<String> = order.iter().map(|k| WINNERS[0].iter().find(|u| portfolio_of(u) == *k).map_or("the pool".into(), |u| u.replace("winner ", ""))).collect();
            // The Wrapper claims for the pool too, when a redemption finds the claim open.
            let by_wrapper = if order.last() == Some(&p.portfolio) { vec![false, true] } else { vec![false] };
            for by_wrapper in by_wrapper {
                let title = format!("{name}, claims in the order {}{}", names.join(", "), if by_wrapper { ", the last by the first redemption" } else { "" });
                let mut world = world.clone();
                s.sequence(&title, "The order of the resolved claims changes nobody's final balance", |steps| {
                    let direct = if by_wrapper { &order[..order.len() - 1] } else { &order[..] };
                    for k in direct {
                        let held = world.balance_of(p, "bob");
                        let early = send(&mut world.clone(), &[&wallet("bob")], &[world.ix_redeem_resolved(p, "bob", held, 0, 0)]);
                        // With only the pool's claim open the redemption makes it, so only another claim stops it.
                        let others = open.iter().any(|o| *o != p.portfolio && world.position(p, *o).is_some_and(|l| l.profit > 0));
                        steps.check(early.matches(&if others { Expect::Code("Wrapper", 1412) } else { Expect::Ok }), "a redemption waits for the claims of the others and for nothing else");
                        world.must(&[world.ix_claim(p, *k)], &[]);
                        steps.transactions += 2;
                    }
                    let sum = |balances: &[(String, u64)]| balances.iter().map(|(_, amount)| amount).sum::<u64>();
                    let before = sum(&balances(&world, p));
                    everybody_takes_everything(steps, &mut world, p);
                    let last = balances(&world, p);
                    steps.check(sum(&last) == before, "the payouts move tokens between these balances only");
                    steps.check(world.own(p.portfolio) == 0 && world.traders().into_iter().all(|k| world.own(k) == 0), "nobody has collateral left");
                    steps.check(world.u(p.key, pol::HELD) == 0 && world.tokens(p.fee_escrow) == 0, "the treasury is paid and the fee escrow is empty");
                    let reference = first.get_or_insert_with(|| last.clone());
                    let differ: Vec<String> = reference.iter().zip(&last).filter(|(a, b)| a != b).map(|(a, b)| format!("{}: {} instead of {}", b.0, b.1, a.1)).collect();
                    steps.check(differ.is_empty(), format!("the final balances are those of the first order {}", differ.join("; ")).trim_end());
                });
            }
        }
    }
}

/// Everybody but the pool who can be paid when these markets end.
fn portfolio_owners(world: &World) -> Vec<&'static str> {
    LOSERS.into_iter().chain(WINNERS.concat()).chain(["trader 1", "trader 2", "tess"]).filter(|u| world.exists(portfolio_of(u))).collect()
}
/// Holders redeem, traders withdraw, the treasury claims.
fn everybody_takes_everything(steps: &mut Steps, world: &mut World, p: &Pool) {
    for user in HOLDERS {
        let ix = world.ix_redeem_resolved(p, user, world.balance_of(p, user), 0, 0);
        world.must(&[ix], &[&wallet(user)]);
        steps.transactions += 1;
    }
    for user in portfolio_owners(world) {
        let own = world.u(portfolio_of(user), pfl::CAPITAL);
        if own > 0 { world.must(&[ix_collateral(user, 7, own)], &[&wallet(user)]); steps.transactions += 1; }
    }
    if world.u(p.key, pol::HELD) > 0 { world.must(&[world.ix_claim_fees(p)], &[]); steps.transactions += 1; }
}
/// The quote tokens of everybody who takes part, and of every shared account.
fn balances(world: &World, p: &Pool) -> Vec<(String, u64)> {
    let users = HOLDERS.into_iter().chain(portfolio_owners(world)).map(|user| (user.to_string(), world.tokens(quote_of(user))));
    let shared = [("treasury", treasury()), ("vault", vault()), ("fee escrow", p.fee_escrow), ("deposit escrow", p.deposit_escrow)].map(|(name, k)| (name.to_string(), world.tokens(k)));
    users.chain(shared).collect()
}

/// What the end of a market left in the pool: all that a later payout depends on.
#[derive(Debug, PartialEq, Clone, Copy)]
struct Terminal { capital: u64, held: u64, carry: u64, returned: u64, inconsistent: u8 }
impl World {
    fn terminal(&self, p: &Pool) -> Terminal {
        let d = self.data(p.key);
        Terminal { capital: self.u(p.portfolio, pfl::CAPITAL), held: u64_at(&d, pol::HELD), carry: u64_at(&d, pol::FEE_CARRY), returned: u64_at(&d, pol::BUFFER_RETURNED), inconsistent: d[pol::INCONSISTENT] }
    }
}

fn course_cases(s: &mut Suite, p: &Pool, course: &Course) {
    let cut = course.events.iter().position(|e| matches!(e, WindDown)).unwrap_or(course.events.len());
    let (head, tail) = course.events.split_at(cut);
    let (mut start, mut round) = (World::graduated(), 0);
    let capital = start.u(p.portfolio, pfl::CAPITAL);
    for event in head { start.happens(p, *event, &mut round); }
    let fees = start.u(p.market, mkt::REWARD);
    let mut ends: Vec<Terminal> = vec![];
    for order in ["settled before", "settled after", "settled at every step"] {
        let (always, name) = (order == "settled at every step", format!("{}, {order}", course.name));
        let mut calls = 0;
        let mut settle = |s: &mut Suite, world: &mut World| {
            calls += 1;
            s.settles_fees(world, p, &format!("{name}: settlement {calls}"), "The split, the carry and the returned buffer are those of the reference");
        };
        let mut world = start.clone();
        if order != "settled after" { settle(s, &mut world); }
        for event in tail {
            world.happens(p, *event, &mut round);
            if always { settle(s, &mut world); }
        }
        let (ixs, open) = world.ending(p);
        let mut composed = world.clone();
        world.late(p);
        for (i, ix) in ixs.iter().enumerate() {
            world.must(std::slice::from_ref(ix), &[]);
            if ixs.len() - i <= open + 1 && i + 1 < ixs.len() {
                // Resolved, and somebody's claim is open.
                let held = world.balance_of(p, "bob");
                s.code(&world, &format!("{name}: RedeemResolved with {} claims open", ixs.len() - i - 1), world.ix_redeem_resolved(p, "bob", held, 0, 0), &[&wallet("bob")], 1412, "the returned buffer is not known yet");
            }
            if always && i + 1 < ixs.len() { settle(s, &mut world); }
        }
        if !always {
            composed.late(p);
            s.case(&mut composed, &format!("{name}: the market ends in one transaction"), "Anybody can end the market at once", &ixs, &[], Expect::Ok, "");
            let same = [p.market, p.portfolio, dex()].into_iter().chain(world.traders()).all(|k| composed.data(k) == world.data(k));
            s.rows.last_mut().unwrap().check(same, "market, DEX and every portfolio are as after the single steps");
        }
        let recorded = world.data(p.key)[pol::BUFFER_RECORDED];
        let sweep = world.u(p.market, mkt::REWARD) - if order == "settled after" { fees } else { 0 };
        settle(s, &mut world);
        let end = world.terminal(p);
        let dust = (sweep - course.returned).checked_sub(course.unsolicited);
        let row = s.rows.last_mut().unwrap();
        row.check(recorded == 0, "nothing was recorded before the sweep");
        row.check(end.returned == course.returned && end.inconsistent == 0, &format!("the returned buffer is {}", course.returned));
        row.check(dust.is_some_and(|d| if course.dust { d < 3 } else { d == 0 }), &format!("of the sweep, {} atoms are not the seed's: donations and insurance of {}, and {dust:?} of rounding", sweep - course.returned, course.unsolicited));
        // All fee income in one division, and the treasury's gain from what was not a fee.
        let income = fees + sweep - course.returned;
        let (lp, treasury, carry) = split_fees(income, 0);
        row.check((end.capital, end.held, end.carry) == (capital + course.returned + lp, treasury, carry), "pool, treasury and carry equal one split of all the income");
        let gain = treasury - split_fees(fees, 0).1;
        row.check(gain <= (sweep - course.returned).div_ceil(5), "the treasury gains at most a fifth of what was not a fee");
        row.metric("swept", sweep).metric("treasuryGain", gain);
        if course.dust { row.metric("dust", dust.unwrap_or(MAX)); }
        ends.push(end);
        row.check(ends[0] == end, "the pool is the same in every order");
        everybody_leaves(s, p, &mut world, &name);
    }
}

/// The market closes first. Traders withdraw, holders redeem and the treasury claims without it.
fn everybody_leaves(s: &mut Suite, p: &Pool, world: &mut World, name: &str) {
    for (op, what) in [(24, "buffer"), (8, "insurance")] {
        s.refused(world, &format!("{name}: a {what} deposit after the resolution"), world.ix_donate(p, op, 5), &[&wallet("carol")], Expect::Code("Core", 101), "no reward arrives after the sweep");
    }
    world.must(&[world.ix_close_market(p, opener().pubkey())], &[]);
    let all: Vec<&str> = LOSERS.into_iter().chain(WINNERS.concat()).chain(["trader 1", "trader 2"]).filter(|u| world.sim.get_account(&portfolio_of(u)).is_some_and(|a| u64_at(&a.data, pfl::CAPITAL) > 0)).collect();
    for user in all { world.must(&[ix_collateral(user, 7, world.u(portfolio_of(user), pfl::CAPITAL))], &[&wallet(user)]); }
    let equity = world.u(p.portfolio, pfl::CAPITAL);
    let mut paid = 0;
    for user in HOLDERS {
        let shares = world.balance_of(p, user);
        let mut after = After::new(world, p);
        paid += after.resolved_redemption(user, shares);
        let ix = world.ix_redeem_resolved(p, user, shares, 0, 0);
        s.leaves(world, &format!("{name}: {user} redeems, the market closed"), "Every payout works without the market", &[ix], &[&wallet(user)], &after);
    }
    let left = world.traders().into_iter().map(|k| world.own(k)).sum::<u64>() + world.own(p.portfolio);
    s.rows.last_mut().unwrap().check(paid == equity && left == 0, "the holders receive the whole capital, and nobody has collateral left");
    if world.u(p.key, pol::HELD) > 0 {
        s.claims(world, p, &format!("{name}: ClaimFees, the market closed"), "The treasury is paid from the escrow");
    }
    let empty = world.tokens(p.fee_escrow) == 0;
    s.rows.last_mut().unwrap().check(empty, "the fee escrow is empty");
}

/// A market that ends and closes in one transaction, before the Wrapper saw it resolved.
fn closed_at_once(s: &mut Suite, p: &Pool) {
    for (name, missing) in [("a used-up buffer", SEED), ("a buffer of 3.00", USDC)] {
        let mut world = World::graduated();
        world.open_loss(p, 0, missing, ONE);
        let close = world.ix_close_market(p, opener().pubkey());
        let (ending, _) = world.ending(p);
        let with = |more: &[Instruction]| ending.iter().chain(more).cloned().collect::<Vec<_>>();
        world.late(p);
        s.case(&mut world.clone(), &format!("{name}: closing with an unpaid reward"), "Core keeps a market that owes a reward", &with(&[close.clone()]), &[], Expect::Code("Core", 119), "the reward is settled first");
        let mut single = world.clone();
        for ix in &ending { single.must(std::slice::from_ref(ix), &[]); }
        s.settles_fees(&mut single, p, &format!("{name}: settled after the end"), "The reference for the composed transactions");
        let mut composed = world.clone();
        s.case(&mut composed, &format!("{name}: ended, settled and closed in one transaction"), "The settlement inside the transaction records what is left of the buffer", &with(&[world.ix_settle_fees(p), close.clone()]), &[], Expect::Ok, "");
        let same = composed.terminal(p) == single.terminal(p) && [p.key, p.portfolio, p.fee_escrow, dex()].iter().all(|k| composed.data(*k) == single.data(*k));
        let row = s.rows.last_mut().unwrap();
        row.check(same, "pool, portfolio, escrow and DEX are as after the single steps");
        row.check(composed.market_state(p) == MarketState::Foreign, "the market is gone");
        everybody_redeems(s, p, &mut composed, name);
        s.treasury_leaves(&composed, p, name);
        if missing < SEED { continue; }
        // Nothing is swept from a used-up buffer, so without fees the market can close unseen.
        world.must(&[world.ix_settle_fees(p)], &[]);
        world.must(&with(&[close]), &[]);
        s.settles_fees(&mut world, p, "a used-up buffer: first seen when the market is gone", "Nothing was swept, so zero is recorded");
        let same = world.terminal(p) == single.terminal(p) && world.data(p.key)[pol::BUFFER_RECORDED] == 1;
        s.rows.last_mut().unwrap().check(same, "the pool is as if the end had been seen");
        everybody_redeems(s, p, &mut world, "closed unseen");
        s.treasury_leaves(&world, p, "closed unseen");
    }
}
fn everybody_redeems(s: &mut Suite, p: &Pool, world: &mut World, name: &str) {
    for user in HOLDERS {
        let shares = world.balance_of(p, user);
        let mut after = After::new(world, p);
        after.resolved_redemption(user, shares);
        let ix = world.ix_redeem_resolved(p, user, shares, 0, 0);
        s.leaves(world, &format!("{name}: {user} redeems"), "Every payout works without the market", &[ix], &[&wallet(user)], &after);
    }
    let left = world.own(p.portfolio);
    s.rows.last_mut().unwrap().check(left == 0, "the pool is empty");
}

/// The example of 11.6: six fee atoms, and a loss of the pool two atoms beyond its capital and the buffer.
/// Settling first saves the market; recognising the loss first ends it. The fees are split the same.
fn loss_order(s: &mut Suite, p: &Pool) {
    let mut world = World::with_long(500_000);
    world.must(&[world.ix_settle_fees(p)], &[]);
    for user in ["trader 1", "trader 2"] { world.trader(user, 1_000 * USDC); }
    world.next_round(p, START);
    // 100 raw units at 50 USDC: 5,000 atoms.
    for mode in [0, 1] { world.trade_direct(p, "trader 1", "trader 2", mode, 100); }
    let atoms = world.u(p.market, mkt::REWARD);
    let part = split_fees(atoms, world.u(p.key, pol::FEE_CARRY)).0;
    world.refresh(p, p.portfolio);
    // Anybody can add to a portfolio's collateral. A few atoms make the final price a multiple of a hundred.
    let more = 50 - (world.own(p.portfolio) + SEED + 2) % 50;
    world.must(&[edited(&ix_collateral("carol", 6, more), |_, a| a[1].pubkey = p.portfolio)], &[&wallet("carol")]);
    let (mark, capital) = (world.mark(p), world.own(p.portfolio));
    world.mark_at(p, mark + 2 * (capital + SEED + 2));
    let mut late = world.clone();
    s.settles_fees(&mut world, p, "a loss of the pool: settled first", "The fees join the capital that bears the loss");
    s.rows.last_mut().unwrap().check(atoms > 0 && part > 2, &format!("{atoms} atoms of fees, {part} for the LPs"));
    let mut ends = vec![];
    for (name, world, buffer, status) in [("settled first", &mut world, part - 2, 0), ("the loss first", &mut late, 0, 1)] {
        world.liquidate(p, p.portfolio);
        let seen = (world.u(p.market, mkt::BUFFER), world.status(p));
        let (ending, _) = world.ending(p);
        world.late(p);
        for ix in &ending { world.must(std::slice::from_ref(ix), &[]); }
        s.settles_fees(world, p, &format!("a loss of the pool, {name}: settled after the end"), "The order moves capital, not the split");
        let end = world.terminal(p);
        s.rows.last_mut().unwrap().check(seen == (buffer, status), &format!("after the loss the buffer had {buffer} atoms and the market the status {status}")).check(end.returned == buffer, "that buffer came back");
        s.treasury_leaves(world, p, &format!("a loss of the pool, {name}"));
        ends.push(end);
    }
    let same = (ends[0].held, ends[0].carry) == (ends[1].held, ends[1].carry);
    s.rows.last_mut().unwrap().check(same, "treasury part and carry are the same in both orders");
}

/// Five donated atoms raise the payment of the cohort and lower that of a lot in its middle by one atom.
fn lot_rounding(s: &mut Suite, p: &Pool) {
    let lots = [("alice", 0u32), ("carol", 7), ("carol", 8)];
    let mut world = World::with_largest_long();
    for (i, (user, lot)) in lots.into_iter().enumerate() {
        let shares = if i == 1 { world.balance_of(p, user) / 10 } else { world.balance_of(p, user) };
        let request = world.redeems(p, &Redemption { lot, nonce: 50 + i as u32, ..redemption(user, shares) });
        world = world.executable(p);
        world.executes(p, request);
    }
    let quantity = world.open_position(p, portfolio_of("tess")).unwrap().raw;
    world.trade(p, "tess", false, quantity);
    for user in ["trader 1", "trader 2"] { world.trader(user, 1_000 * USDC); }
    world.next_round(p, START);
    let small_trade = |world: &mut World| for mode in [0, 1] { world.trade_direct(p, "trader 1", "trader 2", mode, 1); };
    let before = world.u(p.market, mkt::REWARD);
    small_trade(&mut world);
    let (reward, carry, capital) = (world.u(p.market, mkt::REWARD), world.u(p.key, pol::FEE_CARRY), world.own(p.portfolio));
    let v = world.reference(p);
    let middle = p.lot(at("carol"), 7).0;
    let (start, lock) = (world.u(middle, 88), world.u(middle, 96));
    let payment = |trades: u64, more: u64| floor(&[v.l, capital + SEED + split_fees(reward + trades * (reward - before) + more, carry).0], &[v.total()]).small().unwrap();
    let part = |payment: u64| lot_part(start, lock, v.l, payment);
    let trades = (0..500).find(|n| part(payment(*n, 5)) < part(payment(*n, 0))).expect("a payment that shows the effect");
    for _ in 0..trades { small_trade(&mut world); }
    let mut paid = vec![];
    for (name, donated) in [("without a donation", 0), ("with five donated atoms", 5)] {
        let mut world = world.clone();
        if donated > 0 { world.donate(p, 24, donated); }
        world.end_market(p);
        let cohort = s.settlement(&mut world, p, &format!("three lots, {name}: SettleLocked"), "The donation is fee income, of which the cohort has its part");
        let mut parts = vec![];
        for (user, lot) in lots {
            let mut after = After::new(&world, p);
            parts.push(after.lot_collected(user, 0, lot));
            let ix = world.ix_collect_locked(p, user, 0, lot);
            s.leaves(&mut world, &format!("three lots, {name}: lot {lot} of {user}"), "The cumulative formula divides the payment", &[ix], &[&wallet(user)], &after);
        }
        s.rows.last_mut().unwrap().check(parts.iter().sum::<u64>() == cohort, "the lots add up");
        s.treasury_leaves(&world, p, &format!("three lots, {name}"));
        paid.push((cohort, parts[1]));
    }
    s.rows.last_mut().unwrap().check(paid[1].0 > paid[0].0 && paid[1].1 + 1 == paid[0].1, &format!("the cohort has {} atoms more, its middle lot one less", paid[1].0 - paid[0].0));
}

/// ATTR-WIDTH: Core's counter of bad debt around 2^64. The counter is written before the loss, so that
/// Core's own addition ends at `stored`; `holds` says whether the bound holds when the fees are settled
/// before the end, and after it.
fn width_cases(s: &mut Suite, p: &Pool) {
    s.group = "ATTR-WIDTH (constructed)";
    let (base, request) = World::with_every_claim(p);
    #[rustfmt::skip]
    let rows: [(&str, u64, u64, u64, [bool; 2]); 8] = [
        ("counter one below 2^64", 1_000_000, 0, MAX, [true, true]), ("counter exactly 2^64, the amount fits", 1_000_000, 2_000_000, 0, [true, true]),
        ("counter one past 2^64, the amount fits", 1_000_000, 2_000_000, 1, [true, true]), ("counter past 2^64, the amount is the swept buffer", 1_000_000, 500_000, 500_000, [true, true]),
        ("counter past 2^64, the amount one above the swept buffer", 1_000_000, 500_000, 499_999, [false, true]), ("counter exactly 2^64, the bound fails", 1_000_000, 0, 0, [false, false]),
        ("counter one past 2^64, the bound fails", 1_000_000, 0, 1, [false, false]), ("counter exactly 2^64, the buffer used up", 4_000_000, 0, 0, [false, false]),
    ];
    for (name, loss, donation, stored, holds) in rows {
        let mut world = base.clone();
        world.open_loss(p, 0, loss, ONE);
        if donation > 0 { world.donate(p, 24, donation); }
        world.patch_u64(p.market, mkt::BAD_DEBT, stored.wrapping_sub(loss));
        world.liquidate(p, portfolio_of(LOSERS[0]));
        assert_eq!(world.u(p.market, mkt::BAD_DEBT), stored, "{name}");
        for (order, holds) in ["settled before", "settled after"].into_iter().zip(holds) {
            let (name, mut world) = (format!("{name}, {order}"), world.clone());
            if order == "settled before" { s.settles_fees(&mut world, p, &format!("{name}: in the Active market"), "Nothing is recorded yet"); }
            let (ending, _) = world.ending(p);
            world.late(p);
            for ix in &ending { world.must(std::slice::from_ref(ix), &[]); }
            let (reward, before) = (world.u(p.market, mkt::REWARD), world.terminal(p));
            s.settles_fees(&mut world, p, &format!("{name}: after the sweep"), "The bound decides, and nothing stops");
            let (end, amount) = (world.terminal(p), SEED.saturating_sub(stored));
            let row = s.rows.last_mut().unwrap();
            row.check((amount <= reward) == holds, &format!("the amount is {amount}, the reward {reward}"));
            row.check((end.returned, end.inconsistent) == if holds { (amount, 0) } else { (0, 1) }, "the record and the flag follow the bound");
            // With the counter wrapped, nothing of the seed came back; one below, the counter is as it was written.
            let exact = split_fees(reward, before.carry).1;
            let short = exact - (end.held - before.held);
            row.check(short <= amount.div_ceil(5) && (holds || short == 0), &format!("the treasury misses {short} atoms, at most a fifth of the seed, and none where the bound fails"));
            row.metric("treasuryMisses", short);
            s.settles_fees(&mut world, p, &format!("{name}: settled again"), "The record is made once");
            let same = world.terminal(p) == end;
            s.rows.last_mut().unwrap().check(same, "nothing changes, and the flag stays");
            s.pays_every_lp(&mut world, p, request, &name);
            s.claims(&mut world, p, &format!("{name}: ClaimFees"), "The treasury is paid like everybody");
            s.code(&world, &format!("{name}: ClaimFees again"), world.ix_claim_fees(p), &[], 1456, "nothing is due");
        }
    }
}
