// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Closing a trade and paying the wallet in one signature: which transactions fit, what they pay, and
// what is left when the payout part fails.

/// How far the user lets the price be worse than the market price.
const TOLERANCE_BPS: u64 = 200;
const STAKE: u64 = 40 * USDC;
const HELPER_TRADER: &str = "tess";

/// What the payout asks for.
#[derive(Clone, Copy, PartialEq)]
enum Payout {
    None,
    /// The free balance the transaction leaves at the state it was built from.
    Exact,
    /// As much as remains when every fill is at the user's limit.
    AtLeast,
    /// `Exact` and this many atoms more.
    Above(u64),
}
struct Closing { ixs: Vec<Instruction>, amount: u64 }

impl Booked {
    /// `user` has a trading account with `stake`, created in transactions.
    fn trades_with(&mut self, user: &'static str, stake: u64) {
        self.newcomer(user, SOL);
        let mut ixs = self.ixs_trading_account(user).to_vec();
        ixs.push(ix_collateral(user, 6, stake));
        self.must(&ixs, &[&wallet(user)]);
    }
    /// `user` opens with as many of the largest fills, one per round.
    fn opens(&mut self, p: &Pool, user: &'static str, buy: bool, fills: usize) {
        for _ in 0..fills {
            let price = self.shown(p);
            self.next_round(p, price);
            self.crank(p);
            let mut draft = Draft::new(self, user);
            draft.refreshed(p, user);
            let quantity = self.largest_fill(p);
            draft.fill(p, user, buy, quantity);
            self.must(&draft.ixs, &[&wallet(user)]);
        }
    }
    /// A new round at `price` has been shown and the market has it; no position is settled at it yet.
    fn shown_at(&mut self, p: &Pool, price: u64) {
        loop {
            self.next_round(p, price);
            self.crank(p);
            if self.mark(p) == price { break; }
        }
    }
}
impl World {
    fn free(&self, portfolio: Address) -> u64 { self.u(portfolio, pfl::CAPITAL) }
    fn unpaid(&self, p: &Pool, portfolio: Address) -> u64 { self.position(p, portfolio).map_or(0, |l| l.profit) }
}

impl Draft {
    fn refreshed(&mut self, p: &Pool, user: &str) {
        for k in [p.portfolio, portfolio_of(user)] {
            if self.world.position(p, k).is_some() { self.add(self.world.ix_refresh(p, k)); }
        }
    }
    fn fill(&mut self, p: &Pool, user: &str, buy: bool, quantity: u64) {
        let mark = self.world.mark(p);
        let limit = if buy { mark + mark * TOLERANCE_BPS / 10_000 } else { mark - mark * TOLERANCE_BPS / 10_000 };
        self.add(self.world.ix_fill(p, user, portfolio_of(user), buy, quantity, limit));
    }
    /// AssertPortfolio on the trading account as it is now, for the conditions in `mask`.
    fn asserted(&mut self, p: &Pool, user: &str, mask: u8, change: impl FnOnce(&mut Claim)) {
        let own = portfolio_of(user);
        let mut claim = Claim { mask, ..self.world.claim_of(p, own) };
        change(&mut claim);
        self.add(claim.ix(p, own));
    }
}

/// The transaction of section 11.9 that closes `quantity` in fills of at most the largest size, followed
/// by the payout. `settle` are accounts whose losses are settled first.
fn closing(world: &Booked, p: &Pool, user: &'static str, quantity: u64, crank: bool, settle: &[Address], payout: Payout) -> Closing {
    let own = portfolio_of(user);
    let mut d = Draft::new(world, user);
    if crank { d.add(world.ix_crank(p)); }
    for k in settle { d.add(d.world.ix_refresh(p, *k)); }
    d.refreshed(p, user);
    d.asserted(p, user, 0x81, |_| ());
    let long = d.world.open_position(p, own).unwrap().long;
    let (mark, mut left) = (d.world.mark(p), quantity);
    while left > 0 {
        let fill = left.min(d.world.largest_fill(p));
        d.fill(p, user, !long, fill);
        left -= fill;
    }
    // What the fills leave is taken from the books, not from the rehearsal.
    let books = world.says(&d.ixs).expect("the books follow the fills");
    let (free, unpaid) = (small(books.accounts[&own].free), books.leg(0, own).map_or(0, |l| small(l.unpaid)));
    // Every fill at the limit instead of the quote costs at most this much more, plus one atom of rounding
    // per fill.
    let slack = quantity * (mark * TOLERANCE_BPS / 10_000) / 1_000_000 + quantity.div_ceil(world.largest_fill(p));
    let least = free.saturating_sub(slack);
    let amount = match payout { Payout::None => 0, Payout::Exact => free, Payout::AtLeast => least, Payout::Above(more) => free + more };
    d.asserted(p, user, if unpaid == 0 { 0x8d } else { 0x89 }, |c| c.capital = if payout == Payout::Exact { free } else { least });
    if amount > 0 { d.ixs.push(ix_collateral(user, 7, amount)); }
    Closing { ixs: d.ixs, amount }
}

fn payout_cases(s: &mut Suite) {
    let p = pool_a();
    let names: Names = [user_names(DORA, site_a().shares(0)), pool_names(&p)].concat();
    one_signature(s, &p, &names);
    results(s, &p, &names);
    failures(s, &p);
    without_a_trade(s, &p, &names);
    part_of_a_trade(s, &p, &names);
    first_and_second(s, &p, &names);
}

/// A.1 and A.2.
fn one_signature(s: &mut Suite, p: &Pool, names: &Names) {
    s.group = "PAYOUT-ONE";
    for fills in 1..=4 {
        let mut world = Booked::new();
        world.trades_with(DORA, STAKE);
        world.opens(p, DORA, true, fills);
        let price = world.shown(p);
        world.next_round(p, price);
        let updated = { let mut w = world.clone(); w.crank(p); w };
        for (crank, world) in [(false, updated), (true, world)] {
            let quantity = world.open_position(p, portfolio_of(DORA)).unwrap().raw;
            let c = closing(&world, p, DORA, quantity, crank, &[], Payout::Exact);
            let (mut after, before) = (world.clone(), world.tokens(quote_of(DORA)));
            let name = format!("close in {fills} fill{} and be paid{}", if fills == 1 { "" } else { "s" }, if crank { ", with the market update in front" } else { "" });
            s.pays(&mut after, &name, "One signature closes the whole trade and pays the whole balance to the wallet", &c.ixs, names);
            let row = s.rows.last_mut().unwrap();
            row.check(after.tokens(quote_of(DORA)) == before + c.amount, "the wallet has the whole balance");
            row.check(after.own(portfolio_of(DORA)) == 0 && after.position(p, portfolio_of(DORA)).is_none(), "nothing is left in the trading account");
            row.metric("fills", fills as u64).metric("paid", c.amount);
        }
    }
}

/// A.3: the same with a loss, with profit that is paid now, and with profit that comes later.
fn results(s: &mut Suite, p: &Pool, names: &Names) {
    s.group = "PAYOUT-RESULT";
    let mut base = Booked::new();
    base.trades_with(DORA, STAKE);
    base.opens(p, DORA, true, 2);
    let own = portfolio_of(DORA);
    let quantity = base.open_position(p, own).unwrap().raw;
    let stake_left = base.own(own);
    for (name, price, more) in [("a loss of 5 percent of the price", START * 95 / 100, false), ("a gain of 5 percent of the price, paid now", START * 105 / 100, true)] {
        let mut world = base.clone();
        world.shown_at(p, price);
        let c = closing(&world, p, DORA, quantity, false, &[], Payout::Exact);
        let before = world.tokens(quote_of(DORA));
        s.pays(&mut world, &format!("close and be paid with {name}"), "The result is settled, the trade closed and the balance paid with one signature", &c.ixs, names);
        let row = s.rows.last_mut().unwrap();
        row.check((c.amount > stake_left) == more, "the result is in the payment").check(world.tokens(quote_of(DORA)) == before + c.amount && world.own(own) == 0 && world.unpaid(p, own) == 0, "the wallet has everything");
        row.metric("paid", c.amount).metric("balanceBeforeTheMove", stake_left);
    }
    // `tess` is short against the user and has not settled the loss of the last move.
    let mut world = base.clone();
    world.trader(HELPER_TRADER, 1_000 * USDC);
    world.crank(p);
    let data = [&[11, 0][..], &100_000u64.to_le_bytes(), &[0; 8]].concat();
    let tess = portfolio_of(HELPER_TRADER);
    let refreshes: Vec<Instruction> = [own].map(|k| world.ix_refresh(p, k)).into();
    world.must(&[refreshes, vec![core_ix(data, vec![w(dex()), w(p.market), w(own), rs(at(DORA)), w(tess), rs(at(HELPER_TRADER))])]].concat(), &[&dora(), &wallet(HELPER_TRADER)]);
    let quantity = world.open_position(p, own).unwrap().raw;
    world.shown_at(p, START * 103 / 100);
    for k in [p.portfolio, tess, own] { world.refresh(p, k); }
    let first = world.unpaid(p, own);
    world.shown_at(p, START * 105 / 100);
    let c = closing(&world, p, DORA, quantity, false, &[], Payout::Exact);
    let settled = closing(&world, p, DORA, quantity, false, &[tess], Payout::Exact);
    let before = world.tokens(quote_of(DORA));
    let mut other = world.clone();
    s.pays(&mut world, "close and be paid while a losing trade is not settled", "What is free is paid now; the profit of the last move stays in the account as unpaid", &c.ixs, names);
    let later = world.unpaid(p, own);
    s.rows.last_mut().unwrap().check(first == 0 && later > 0, "the profit of the first move was paid, that of the second is not").check(world.tokens(quote_of(DORA)) == before + c.amount, "the wallet has what was free")
        .metric("paid", c.amount).metric("stillToCome", later);
    s.pays(&mut other, "close and be paid, the losing trade settled in the same transaction", "Settling the loser first makes the whole profit payable with one signature", &settled.ixs, names);
    s.rows.last_mut().unwrap().check(other.tokens(quote_of(DORA)) == before + c.amount + later && other.unpaid(p, own) == 0 && other.own(own) == 0, "the wallet has the same sum at once").metric("paid", settled.amount);
    // The rest, once somebody has settled the loser: 11.7, profit collection.
    let mut d = Draft::new(&world, DORA);
    d.add(world.ix_refresh(p, tess));
    d.asserted(p, DORA, 0x51, |_| ());
    d.add(world.ix_refresh(p, own));
    d.asserted(p, DORA, 0x59, |_| ());
    d.add(ix_collateral(DORA, 7, later));
    s.pays(&mut world, "collect the profit that came later", "One signature settles the loser, collects and pays", &d.ixs, names);
    s.rows.last_mut().unwrap().check(world.tokens(quote_of(DORA)) == before + c.amount + later && world.own(own) == 0, "the wallet has the rest").metric("paid", later);
}

/// What is left when the payout part fails.
fn failures(s: &mut Suite, p: &Pool) {
    s.group = "PAYOUT-FAIL";
    let mut world = Booked::new();
    world.trades_with(DORA, STAKE);
    world.opens(p, DORA, true, 2);
    let price = world.shown(p);
    world.next_round(p, price);
    world.crank(p);
    let own = portfolio_of(DORA);
    let quantity = world.open_position(p, own).unwrap().raw;
    let exact = closing(&world, p, DORA, quantity, false, &[], Payout::Exact);
    let row = |s: &mut Suite, world: &Booked, name: &str, ixs: &[Instruction], expect: Expect, condition: &str| {
        let mut after = world.clone();
        s.case_by(&mut after, &dora(), name, "The transaction is refused as a whole, so the trade is still open", ixs, &[], expect, condition);
        s.rows.last_mut().unwrap().check(after.open_position(p, own).is_some_and(|l| l.raw == quantity), "the trade is as it was");
    };
    let above = closing(&world, p, DORA, quantity, false, &[], Payout::Above(1));
    row(s, &world, "one atom more than the balance", &above.ixs, Expect::Code("Core", 108), "the free balance is smaller than the payout");
    let mut frozen = world.clone();
    frozen.freeze(quote_of(DORA));
    row(s, &frozen, "the USDC account is frozen", &exact.ixs, Expect::Code("Token", 17), "a frozen account receives nothing");
    // The price falls a little between the review and the execution.
    let mut moved = world.clone();
    moved.shown_at(p, price - price / 200);
    row(s, &moved, "the exact balance after the price fell by 0.5 percent", &exact.ixs, Expect::Code("Wrapper", 1463), "less is free than the review said");
    let least = closing(&world, p, DORA, quantity, false, &[], Payout::AtLeast);
    let before = moved.tokens(quote_of(DORA));
    let row = s.sends(&mut moved, "the smallest promised balance after the same fall", "A payout of what the user keeps at the limit price survives a move within the limit", &least.ixs, Expect::Ok, "");
    row.check(moved.open_position(p, own).is_none() && moved.tokens(quote_of(DORA)) == before + least.amount, "the trade is closed and the promised balance is in the wallet");
    row.metric("paid", least.amount).metric("leftInTheTradingAccount", moved.own(own));
    // Two transactions: the close stands on its own.
    let apart = closing(&frozen, p, DORA, quantity, false, &[], Payout::None);
    s.sends(&mut frozen, "the close alone while the USDC account is frozen", "Without the payout the close succeeds", &apart.ixs, Expect::Ok, "");
    s.rows.last_mut().unwrap().check(frozen.open_position(p, own).is_none(), "the trade is closed");
    let pay = ix_collateral(DORA, 7, exact.amount);
    s.sends(&mut frozen.clone(), "the payout alone while the USDC account is frozen", "The payout waits and the balance stays", &[pay.clone()], Expect::Code("Token", 17), "a frozen account receives nothing");
    frozen.thaw(quote_of(DORA));
    let before = frozen.tokens(quote_of(DORA));
    s.sends(&mut frozen, "the payout alone once the account works again", "The same payout succeeds later", &[pay], Expect::Ok, "");
    s.rows.last_mut().unwrap().check(frozen.tokens(quote_of(DORA)) == before + exact.amount && frozen.own(own) == 0, "the wallet has everything");
}

/// A.4.
fn without_a_trade(s: &mut Suite, p: &Pool, names: &Names) {
    s.group = "PAYOUT-IDLE";
    let mut world = Booked::new();
    world.trades_with(DORA, STAKE);
    for (name, seconds) in [("with a fresh price", 0), ("a day after the last price", 86_400)] {
        let mut world = world.clone();
        world.next_round(p, START);
        world.pass(seconds);
        let mut d = Draft::new(&world, DORA);
        d.add(ix_collateral(DORA, 7, STAKE));
        s.pays(&mut world, &format!("withdraw without a trade {name}"), "A balance without a position needs no price", &d.ixs, names);
        s.rows.last_mut().unwrap().check(world.tokens(quote_of(DORA)) == WALLET_QUOTE, "the wallet has what it started with");
    }
}

/// A.5: half of the trade is closed; the rest needs its margin.
fn part_of_a_trade(s: &mut Suite, p: &Pool, names: &Names) {
    s.group = "PAYOUT-PART";
    let mut world = Booked::new();
    world.trades_with(DORA, STAKE);
    world.opens(p, DORA, true, 2);
    let price = world.shown(p);
    world.next_round(p, price);
    world.crank(p);
    let own = portfolio_of(DORA);
    let half = world.open_position(p, own).unwrap().raw / 2;
    let mut d = Draft::new(&world, DORA);
    d.refreshed(p, DORA);
    d.fill(p, DORA, false, half);
    d.asserted(p, DORA, 0x8d, |_| ());
    // The margin of the rest is a third of its value at the market price.
    let notional = ceil(&[half, d.world.mark(p)], &[1_000_000]).small().unwrap();
    let margin = ceil(&[notional, 3_334], &[10_000]).small().unwrap();
    let spare = small(world.says(&d.ixs).expect("the books follow the fill").accounts[&own].own()) - margin;
    let pay = |amount: u64| edited(&ix_collateral(DORA, 7, amount), |_, a| a.push(r(p.market)));
    let more = [d.ixs.clone(), vec![pay(spare + 1)]].concat();
    s.sends(&mut world.clone(), "close half and take one atom more than the spare balance", "The rest of the trade keeps its margin", &more, Expect::Code("Core", 107), "the balance after the payout is below the initial margin")
        .metric("spare", spare);
    let before = world.tokens(quote_of(DORA));
    s.pays(&mut world, "close half and take the spare balance", "Everything above the initial margin of the rest can leave with the same signature", &[d.ixs, vec![pay(spare)]].concat(), names);
    s.rows.last_mut().unwrap().check(world.tokens(quote_of(DORA)) == before + spare && world.own(own) == margin, "the margin of the rest stays, everything else is in the wallet").metric("paid", spare).metric("kept", margin);
}

/// A.6 and A.7.
fn first_and_second(s: &mut Suite, p: &Pool, names: &Names) {
    s.group = "PAYOUT-FIRST";
    let mut world = Booked::new();
    world.newcomer(DORA, SOL);
    world.next_round(p, START);
    world.crank(p);
    let own = portfolio_of(DORA);
    let mut d = Draft::new(&world, DORA);
    for ix in world.ixs_trading_account(DORA) { d.add(ix); }
    d.add(ix_collateral(DORA, 6, STAKE));
    let quantity = world.largest_fill(p);
    d.fill(p, DORA, true, quantity);
    d.asserted(p, DORA, 0x89, |_| ());
    let flow = s.pays(&mut world, "first trade: account, stake and opening", "One signature creates the trading account, pays in and opens", &d.ixs, names);
    s.rows.last_mut().unwrap().check(world.open_position(p, own).is_some_and(|l| l.long && l.raw == quantity), "the trade is open").check(flow.of("trading account") == i128::from(world.rent(976)), "the account costs its rent");
    world.next_round(p, START);
    world.crank(p);
    let c = closing(&world, p, DORA, quantity, false, &[], Payout::None);
    s.pays(&mut world, "close without a payout", "The balance stays in the trading account", &c.ixs, names);
    world.next_round(p, START);
    world.crank(p);
    let (balance, held) = (world.own(own), world.tokens(quote_of(DORA)));
    let mut d = Draft::new(&world, DORA);
    d.refreshed(p, DORA);
    d.fill(p, DORA, false, quantity);
    d.asserted(p, DORA, 0x89, |_| ());
    s.pays(&mut world, "second trade with the money left from the first", "No withdrawal and no new account is needed in between", &d.ixs, names);
    s.rows.last_mut().unwrap().check(world.open_position(p, own).is_some_and(|l| !l.long && l.raw == quantity) && world.tokens(quote_of(DORA)) == held, "the trade is open and the wallet paid nothing in").metric("balanceUsed", balance);
}
