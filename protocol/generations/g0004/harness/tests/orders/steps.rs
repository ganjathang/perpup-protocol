// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One run from the start, step by step. Whoever a step is for signs it and pays its fee; no other key is used. What a
// payment must be is worked out from the accounts before the step.

/// One step and what came of it. `amount` is collateral, but for a close or a liquidation, where it is the contracts
/// that were filled. `cost` is what a trader loses with them. `gain_share_not_paid` and `buffer_share_not_paid` are what the shares of
/// this step, or its claim, would have had of an unpaid gain and of the buffer as they stand then. Both stay where they
/// are, so a later step is quoted on them again: the amounts of several steps do not add up.
#[derive(Clone, Debug, Default, PartialEq, serde::Serialize)]
struct Entry { by: &'static str, does: &'static str, amount: u64, cost: u64, gain_share_not_paid: u64, buffer_share_not_paid: u64, refused: Option<Refused> }
/// A refusal: the failing instruction's program and number, its error, what the step waits for, and what the harness
/// read in the accounts that says so.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
struct Refused { program: &'static str, code: u32, instruction: u8, waits_for: &'static str, observed: String }
#[derive(Clone, Copy)]
struct Refusal { program: &'static str, code: u32, waits_for: &'static str }

/// The refusals a run can meet, and what each waits for.
const LIQUIDATION: Refusal = Refusal { program: "Core", code: 107, waits_for: "a liquidation: the position owes more than it holds" };
const LOSER: Refusal = Refusal { program: "Core", code: 108, waits_for: "a loser that has not paid: the gain is not money yet" };
const UNPAID_GAIN: Refusal = Refusal { program: "Wrapper", code: 1442, waits_for: "the loser who owes the pool its gain" };
const NO_FREE_MONEY: Refusal = Refusal { program: "Wrapper", code: 1443, waits_for: "the pool's open position, which holds the money" };
const NO_ROUND: Refusal = Refusal { program: "Wrapper", code: 1432, waits_for: "a price after the request" };
const TOO_EARLY: Refusal = Refusal { program: "Wrapper", code: 1434, waits_for: "the age from which the owner may cancel" };
const NOT_ENDED: Refusal = Refusal { program: "Wrapper", code: 1407, waits_for: "the end of the market" };
const OLD_PRICE: Refusal = Refusal { program: "Wrapper", code: 1471, waits_for: "a new price of the market" };
const WIND_DOWN: Refusal = Refusal { program: "Wrapper", code: 1413, waits_for: "the resolution of the market" };
const PRICES_STILL: Refusal = Refusal { program: "Core", code: 105, waits_for: "the age from which a market may be wound down" };
const BAD_DESTINATION: Refusal = Refusal { program: "Wrapper", code: 1428, waits_for: "a usable account of the owner" };
const ISSUER_FROZE: Refusal = Refusal { program: "Token", code: 17, waits_for: "the issuer of the collateral to thaw the account" };

const REFUSALS: [Refusal; 12] = [LIQUIDATION, LOSER, UNPAID_GAIN, NO_FREE_MONEY, NO_ROUND, TOO_EARLY, NOT_ENDED, OLD_PRICE, WIND_DOWN,
    PRICES_STILL, BAD_DESTINATION, ISSUER_FROZE];

/// What the run itself works out that each participant is due, step by step, from the values before the step.
#[derive(Clone, Default)]
struct Book {
    /// Paid into the participant's account.
    paid: std::collections::BTreeMap<&'static str, u64>,
    /// A trader's money that is still in Core.
    money: std::collections::BTreeMap<&'static str, u64>,
    /// A holder's shares that are neither redeemed nor locked.
    shares: std::collections::BTreeMap<&'static str, u64>,
    /// The locked shares that wait, in the order of their lots.
    lots: Vec<(&'static str, u64)>,
    /// Settled lots and payouts that wait in an escrow.
    settled: std::collections::BTreeMap<&'static str, u64>,
    owed: std::collections::BTreeMap<&'static str, u64>,
    /// The treasury's part of the fees in the escrow.
    treasury: u64,
}

/// `book` has what each step had to pay by the accounts before it, `books` what it has to pay without them.
struct Run { origin: Start, world: World, p: Pool, other: Pool, prices: bool, rows: Vec<Entry>, book: Book, books: Books, seen: Vec<Refused> }

impl Run {
    fn new(start: &Start) -> Self {
        let (world, p) = (start.world.clone(), start.p);
        let mut run = Run { origin: start.clone(), world, p, other: start.other, prices: true, rows: vec![], book: Book::default(), books: start.books.clone(), seen: vec![] };
        for user in HOLDERS {
            let request = p.request(at(user), NONCE);
            let asked = if run.world.exists(request) && run.world.data(request)[req::KIND] == REDEMPTION { run.world.u(request, 144) } else { 0 };
            run.book.shares.insert(user, run.world.held(&p, user) + asked);
            let lot = p.lot(at(user), LOT);
            // A lot that a pending request only reserves holds nothing yet.
            if run.world.exists(lot) && run.world.u(lot, 96) > 0 { run.book.lots.push((user, run.world.u(lot, 96))); }
        }
        // Sue's gain is booked; Vera's loss in the pool's market is not yet, and Tom's is more than he has.
        let fallen = |user| part(run.world.position(&p, portfolio_of(user)).map_or(0, |l| l.raw), ENTRY - FALLEN, POS);
        let (sue, vera) = (run.worth("sue"), run.worth("vera") - fallen("vera"));
        run.book.money = [("tom", 0), ("sue", sue), ("vera", vera)].into();
        run.book.treasury = run.world.tokens(p.fee_escrow);
        run
    }
    fn markets(&self) -> [Pool; 2] { [self.p, self.other] }
    /// The place of a market in the books.
    fn place(&self, m: &Pool) -> usize { self.markets().iter().position(|q| q.market == m.market).unwrap() }
    /// The accounts are what the books say.
    #[track_caller]
    fn agrees(&self) { same_books(&self.origin.world, &self.markets(), &self.world, &self.books); }
    /// Time passes and no price is published.
    fn later(&mut self, slots: u64) {
        let (slot, now) = self.world.now();
        self.world.clock(slot + slots, now + seconds_of(slots) as i64);
    }
    /// A round of both markets at their marks, while prices arrive.
    fn round(&mut self) {
        if !self.prices { return; }
        for m in self.markets() {
            if self.world.status(&m) == 0 { self.world.priced_round(&m); }
        }
    }
    fn send(&mut self, by: &'static str, ixs: &[Instruction]) -> Outcome {
        let ixs = [&[compute_limit(1_400_000)], ixs].concat();
        send_by(&mut self.world, &wallet(by), &[], &ixs)
    }
    #[track_caller]
    fn must(&mut self, by: &'static str, ixs: &[Instruction]) {
        let out = self.send(by, ixs);
        assert!(out.accepted, "{by}: {} from {}", out.error, out.program);
    }
    fn note(&mut self, by: &'static str, does: &'static str, amount: u64, cost: u64) {
        self.rows.push(Entry { by, does, amount, cost, ..Entry::default() });
    }
    /// An instruction of the step is refused as `why` says, the accounts show what it waits for, and no collateral moves.
    /// Which instruction it is, a run states with its refusals.
    #[track_caller]
    fn refused(&mut self, by: &'static str, does: &'static str, ixs: &[Instruction], why: Refusal) {
        let observed = self.observe(by, why);
        let before = self.world.quotes();
        let out = self.send(by, ixs);
        assert!(out.matches(&Expect::Code(why.program, why.code)), "{by} {does}: expected {} {}, got {} from {}", why.program, why.code, out.error, out.program);
        assert_eq!(self.world.quotes(), before, "{by} {does}");
        // The compute limit is in front of the step's instructions.
        let instruction = ixs[usize::try_from(out.index).unwrap() - 1].data[0];
        let refused = Refused { program: why.program, code: why.code, instruction, waits_for: why.waits_for, observed };
        self.seen.push(refused.clone());
        self.agrees();
        self.rows.push(Entry { by, does, refused: Some(refused), ..Entry::default() });
    }
    /// What the accounts show of the reason, before the step is sent.
    #[track_caller]
    fn observe(&mut self, by: &'static str, why: Refusal) -> String {
        let p = self.p;
        let slot = self.world.now().0;
        let price_age = slot - self.world.u(p.market, mkt::LAST_ORACLE);
        let request = p.request(at(by), NONCE);
        let (holds, seen) = match why.code {
            107 => {
                let loss = part(self.world.position(&p, portfolio_of(by)).unwrap().raw, ENTRY - self.world.mark(&p), POS);
                (loss > self.worth(by), format!("the loss is {loss}, the portfolio holds {}", self.worth(by)))
            }
            108 => {
                let gain: u64 = self.markets().iter().filter_map(|m| self.world.position(m, portfolio_of(by))).map(|l| l.profit).sum();
                let (paid, booked) = (self.world.u(p.market, REALIZED), self.world.u(p.market, mkt::TOTAL_PROFIT));
                (gain > 0 && paid < booked, format!("the gain is {gain}; losers have paid {paid} of {booked} booked gains"))
            }
            1442 => {
                let (owed, paid, booked) = (self.world.money(&p).profit, self.world.u(p.market, REALIZED), self.world.u(p.market, mkt::TOTAL_PROFIT));
                (owed > 0 && paid < booked, format!("the pool is owed {owed}; losers have paid {paid} of {booked} booked gains"))
            }
            1443 => {
                // What the losers have paid covers every booked gain, the pool's included.
                let (m, held) = (self.world.money(&p), self.contracts_of(&p, p.portfolio));
                let (paid, booked) = (self.world.u(p.market, REALIZED), self.world.u(p.market, mkt::TOTAL_PROFIT));
                let due = part(self.world.u(p.key, pol::LOCKED), m.equity(), self.world.total(&p));
                (held > 0 && paid >= booked && m.available() < due, format!("the pool holds {held} contracts; {} is free and {due} is due", m.available()))
            }
            1432 => {
                let (priced, asked) = (self.world.u(p.market, mkt::LAST_ORACLE), self.world.u(request, REQUEST_SLOT));
                (priced <= asked, format!("the last price is of slot {priced}, the request of slot {asked}"))
            }
            1434 => {
                let age = slot - self.world.u(request, REQUEST_SLOT);
                (age < CANCEL_MIN_SLOTS, format!("the request is {age} slots old"))
            }
            1407 => (self.world.status(&p) != 2, format!("the market's status is {}", self.world.status(&p))),
            1471 => (price_age > SETTLE_MAX_AGE_SLOTS && price_age < STALE_SLOTS, format!("the last price is {price_age} slots old")),
            105 => (price_age < STALE_SLOTS, format!("the last price is {price_age} slots old")),
            1413 => (price_age >= STALE_SLOTS && self.world.status(&p) != 2, format!("the last price is {price_age} slots old")),
            1428 => {
                let state = self.world.data(quote_of(by))[STATE];
                (state == FROZEN_STATE, format!("the holder's account has state {state}"))
            }
            17 => {
                let state = self.world.data(vault())[STATE];
                (state == FROZEN_STATE, format!("the vault has state {state}"))
            }
            code => panic!("no observation for {code}"),
        };
        assert!(holds, "{by}: {} is not what the accounts show: {seen}", why.waits_for);
        seen
    }
    /// The collateral's issuer freezes or thaws an account.
    fn issuer(&mut self, account: Address, state: u8) {
        self.world.patch(account, |a| a.data[STATE] = state);
        self.note("issuer", if state == THAWED { "thaw the account" } else { "freeze the account" }, 0, 0);
    }
    /// The step pays `to` exactly `amount`.
    #[track_caller]
    fn pays(&mut self, by: &'static str, does: &'static str, ixs: &[Instruction], to: Address, amount: u64) {
        let before = self.world.tokens(to);
        self.must(by, ixs);
        assert_eq!(self.world.tokens(to) - before, amount, "{by} {does}");
        let owner = HOLDERS.into_iter().chain(TRADERS).find(|u| quote_of(u) == to).or_else(|| (to == treasury()).then_some("treasury"));
        if let Some(owner) = owner { *self.book.paid.entry(owner).or_default() += amount; }
        self.note(by, does, amount, 0);
    }
    /// `ix` behind the refresh of the pool's portfolio, where it has a position.
    fn settled(&self, m: &Pool, ix: Instruction) -> Vec<Instruction> {
        let due = self.world.status(m) != 2 && self.world.position(m, m.portfolio).is_some();
        due.then(|| self.world.ix_refresh(m, m.portfolio)).into_iter().chain([ix]).collect()
    }
    /// The instruction with its first account, which pays, replaced by `by`.
    fn paid_by(by: &str, mut ix: Instruction) -> Instruction { ix.accounts[0] = ws(at(by)); ix }

    // Traders

    fn legs(&self, user: &str) -> Vec<Pool> {
        self.markets().into_iter().filter(|m| self.world.position(m, portfolio_of(user)).is_some()).collect()
    }
    /// Core Refresh of the user's portfolio, with every market it holds a position in.
    fn ix_refresh_all(&self, user: &str) -> Instruction {
        let markets = self.legs(user).iter().map(|m| w(m.market)).collect();
        core_ix(vec![10], [vec![r(dex()), w(portfolio_of(user))], markets].concat())
    }
    /// The contracts that the user's position in `m` stands for.
    fn contracts(&self, m: &Pool, user: &str) -> u64 { self.contracts_of(m, portfolio_of(user)) }
    fn contracts_of(&self, m: &Pool, portfolio: Address) -> u64 {
        let Some(l) = self.world.position(m, portfolio) else { return 0 };
        let other = if l.side == 1 { 0 } else { 8 };
        let (oi, units) = (self.world.u(m.market, OI_LONG + other), self.world.u(m.market, RAW_LONG + other));
        if units <= oi { l.raw } else { part(l.raw, oi, units) }
    }
    /// One order that only reduces the user's position in `m`, against that market's pool, and the refresh it needs.
    fn ix_close(&self, m: &Pool, user: &str) -> Vec<Instruction> {
        let buys = self.world.position(m, portfolio_of(user)).unwrap().side == 2;
        let limit: u64 = if buys { 1_000_000_000_000 } else { 1 };
        let legs = self.legs(user);
        let mut data = vec![23];
        for leg in &legs {
            let quantity = if leg.market == m.market { self.contracts(m, user) } else { 0 };
            data.extend([1, u8::from(buys)]);
            data.extend(quantity.to_le_bytes());
            data.extend(limit.to_le_bytes());
        }
        let mut accounts = vec![r(dex()), w(portfolio_of(user)), rs(at(user)), w(m.portfolio), r(matcher_program()), w(m.matcher), r(INSTRUCTIONS)];
        accounts.extend(legs.iter().map(|leg| w(leg.market)));
        let mut ixs = self.settled(m, self.ix_refresh_all(user));
        ixs.push(core_ix(data, accounts));
        ixs
    }
    /// What one close fills and costs, by the matcher's rule: a fill that reduces the pool costs the half-spread and
    /// stops at flat; one that adds to it costs the line. The taker pays no trading fee.
    fn close_terms(&self, m: &Pool, user: &str) -> (u64, u64) {
        let (mine, held, mark) = (self.contracts(m, user), self.contracts_of(m, m.portfolio), self.world.mark(m));
        let side = |k| self.world.position(m, k).map_or(0, |l| l.side);
        let reduces = held > 0 && side(m.portfolio) != side(portfolio_of(user));
        let quantity = if reduces { mine.min(held) } else { mine };
        let line = PriceLine::read(&self.world.data(m.matcher));
        let distance = if reduces {
            part(mark, line.half_spread, 1).div_ceil(10_000)
        } else {
            let money = self.world.money(m).equity();
            assert!(held + quantity <= line.limit(money, mark), "the pool takes the whole position");
            line.distance(mark, line.knee(money, mark), held, quantity)
        };
        (quantity, u64::try_from((u128::from(quantity) * u128::from(distance)).div_ceil(u128::from(POS))).unwrap())
    }
    /// The money and the booked gains of the user's portfolio.
    fn worth(&self, user: &str) -> u64 {
        let k = portfolio_of(user);
        let gains: u64 = self.markets().iter().filter_map(|m| self.world.position(m, k)).map(|l| l.profit).sum();
        self.world.u(k, pfl::CAPITAL) + self.world.u(k, pfl::LOCKED) + gains
    }
    /// The refreshes of the market's pool and of the user's portfolio, which a trade has in front.
    fn refresh_both(&mut self, m: &Pool, user: &'static str) {
        let mut ixs = self.settled(m, self.ix_refresh_all(user));
        if self.world.position(m, portfolio_of(user)).is_none() { ixs.pop(); }
        self.must(user, &ixs);
    }
    /// The trader closes what the pool takes of the position in `m`.
    #[track_caller]
    fn close(&mut self, user: &'static str, m: Pool) {
        self.round();
        assert!(self.contracts(&m, user) > 0, "{user} holds nothing");
        self.refresh_both(&m, user);
        let (before, worth) = (self.contracts(&m, user), self.worth(user));
        let (quantity, cost) = self.close_terms(&m, user);
        let ixs = self.ix_close(&m, user);
        self.must(user, &ixs);
        assert_eq!((before - self.contracts(&m, user), worth - self.worth(user)), (quantity, cost), "{user}");
        *self.book.money.get_mut(user).unwrap() -= cost;
        assert_eq!(self.books.close(trader(user), self.place(&m)), (quantity, cost), "{user}");
        self.agrees();
        self.note(user, "close", quantity, cost);
    }
    #[track_caller]
    fn cannot_close(&mut self, user: &'static str, m: Pool, why: Refusal) {
        self.round();
        let ixs = self.ix_close(&m, user);
        self.refused(user, "close", &ixs, why);
    }
    /// Core Liquidate (12), which the trader sends: the loss takes all the portfolio has, and the buffer pays the rest.
    fn liquidate(&mut self, user: &'static str, m: Pool) {
        self.round();
        let k = portfolio_of(user);
        let leg = self.world.position(&m, k).unwrap();
        let (held, loss) = (self.contracts(&m, user), part(leg.raw, ENTRY - self.world.mark(&m), POS));
        let (worth, buffer) = (self.worth(user), self.world.u(m.market, mkt::BUFFER));
        self.must(user, &[core_ix(vec![12], vec![r(dex()), w(k), w(m.market)])]);
        assert_eq!((self.contracts(&m, user), self.worth(user)), (0, 0));
        assert_eq!(buffer - self.world.u(m.market, mkt::BUFFER), loss - worth, "{user}");
        self.books.liquidate(trader(user), self.place(&m));
        self.agrees();
        self.note(user, "liquidate", held, worth);
    }
    fn ix_withdraw(&self, user: &str, amount: u64) -> Instruction {
        let mut accounts = vec![r(dex()), w(portfolio_of(user)), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)];
        accounts.extend(self.legs(user).iter().map(|m| r(m.market)));
        core_ix([&[7][..], &amount.to_le_bytes()].concat(), accounts)
    }
    /// The free money of the portfolio after its refresh: all but what the margin of open positions still asks for.
    fn free(&mut self, user: &'static str) -> u64 {
        if !self.legs(user).is_empty() && self.legs(user).iter().all(|m| self.world.status(m) != 2) {
            let refresh = self.ix_refresh_all(user);
            self.must(user, &[refresh]);
            self.books.refresh(trader(user));
        }
        let k = portfolio_of(user);
        self.world.u(k, pfl::CAPITAL) - self.world.u(k, pfl::IM).saturating_sub(self.world.u(k, pfl::LOCKED)).min(self.world.u(k, pfl::CAPITAL))
    }
    #[track_caller]
    fn withdraw(&mut self, user: &'static str) {
        self.round();
        let amount = self.free(user);
        assert!(amount > 0, "{user} has no free money");
        let ix = self.ix_withdraw(user, amount);
        self.pays(user, "withdraw", &[ix], quote_of(user), amount);
        assert_eq!(self.books.withdraw(trader(user)), amount, "{user}");
        self.agrees();
        *self.book.money.get_mut(user).unwrap() -= amount;
    }
    #[track_caller]
    fn cannot_withdraw(&mut self, user: &'static str, why: Refusal) {
        self.round();
        let amount = self.free(user);
        assert!(amount > 0, "{user} has no free money");
        let ix = self.ix_withdraw(user, amount);
        self.refused(user, "withdraw", &[ix], why);
    }
    /// A booked gain cannot be withdrawn with the free money.
    #[track_caller]
    fn cannot_take_gain(&mut self, user: &'static str) {
        self.round();
        let gain: u64 = self.markets().iter().filter_map(|m| self.world.position(m, portfolio_of(user))).map(|l| l.profit).sum();
        assert!(gain > 0, "{user} is owed nothing");
        let amount = self.free(user) + gain;
        let ix = self.ix_withdraw(user, amount);
        self.refused(user, "withdraw the gain", &[ix], LOSER);
    }
}
