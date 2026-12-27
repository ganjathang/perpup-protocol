// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One run from the start, step by step. Whoever a step is for signs it and pays its fee; no other key is used. What a
// payment must be is worked out from the accounts before the step.

/// One step and what came of it. `amount` is collateral, but for a close, where it is the contracts that were filled.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
struct Entry { by: &'static str, does: &'static str, amount: u64, gave_up: u64, refused: Option<Refusal> }
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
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

struct Run { world: World, p: Pool, other: Pool, prices: bool, rows: Vec<Entry> }

impl Run {
    fn new(start: &Start) -> Self { Run { world: start.world.clone(), p: start.p, other: start.other, prices: true, rows: vec![] } }
    fn markets(&self) -> [Pool; 2] { [self.p, self.other] }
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
    fn note(&mut self, by: &'static str, does: &'static str, amount: u64, gave_up: u64) {
        self.rows.push(Entry { by, does, amount, gave_up, refused: None });
    }
    /// The step is refused as `why` says, and moves no collateral.
    #[track_caller]
    fn refused(&mut self, by: &'static str, does: &'static str, ixs: &[Instruction], why: Refusal) {
        let before = self.world.quotes();
        let out = self.send(by, ixs);
        assert!(out.matches(&Expect::Code(why.program, why.code)), "{by} {does}: expected {} {}, got {} from {}", why.program, why.code, out.error, out.program);
        assert_eq!(self.world.quotes(), before, "{by} {does}");
        self.rows.push(Entry { by, does, amount: 0, gave_up: 0, refused: Some(why) });
    }
    /// The step pays `to` exactly `amount`.
    #[track_caller]
    fn pays(&mut self, by: &'static str, does: &'static str, ixs: &[Instruction], to: Address, amount: u64, gave_up: u64) {
        let before = self.world.tokens(to);
        self.must(by, ixs);
        assert_eq!(self.world.tokens(to) - before, amount, "{by} {does}");
        self.note(by, does, amount, gave_up);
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
    /// stops at flat; one that adds to it costs the line, below the capacity. The taker pays no trading fee.
    fn close_terms(&self, m: &Pool, user: &str) -> (u64, u64) {
        let (mine, held, mark) = (self.contracts(m, user), self.contracts_of(m, m.portfolio), self.world.mark(m));
        let side = |k| self.world.position(m, k).map_or(0, |l| l.side);
        let reduces = held > 0 && side(m.portfolio) != side(portfolio_of(user));
        let quantity = if reduces { mine.min(held) } else { mine };
        let half = self.world.u(m.matcher, HALF_SPREAD_AT);
        let distance = if reduces {
            part(mark, half, 1).div_ceil(10_000)
        } else {
            let money = self.world.money(m).equity().min(self.world.u(m.matcher, DEPTH_AT));
            let capacity = u128::from(part(money, POS, INVENTORY_DEN * mark));
            assert!(u128::from(held + quantity) <= capacity, "above the capacity the line is another");
            let slope = u128::from(self.world.u(m.matcher, SKEW_AT));
            let line = 2 * capacity * u128::from(half) + slope * u128::from(2 * held + quantity);
            u64::try_from((u128::from(mark) * line).div_ceil(2 * capacity * 10_000)).unwrap()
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
        self.pays(user, "withdraw", &[ix], quote_of(user), amount, 0);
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
