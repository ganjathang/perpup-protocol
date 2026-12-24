// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The shares of a pool in the second books: requests with the terms their owner signed, receipts, locked
// lots and fee income. A step is computed from these terms and from the numbers of shadow.rs; the request
// the Wrapper wrote is not read. The formulas are those of lp/reference.rs.

/// A request as its owner signed it, and what it owes once it ended without a delivery.
#[derive(Clone)]
struct Ask { user: Address, buys: bool, amount: N, min_out: N, max_forfeit: N, flags: u8, slot: N, quote_to: Address, shares_to: Address, lot: Option<Address>, owed: Option<[N; 2]> }
/// `shares` is zero while the lot is only reserved for a request.
#[derive(Clone)]
struct Lot { user: Address, epoch: N, start: N, shares: N }

/// The ledger of one pool.
#[derive(Clone, Default)]
struct Shares {
    supply: N, locked: N, epoch: N, version: N, risk_base: N,
    seed: N, recorded: N, returned_buffer: N, carry: N,
    /// Fees of the treasury: earned, paid and still held.
    accrued: N, paid: N, held: N,
    ownerless: N, pending: [N; 2], owed: [N; 2], unpaid: N,
    requests: std::collections::BTreeMap<Address, Ask>,
    lots: std::collections::BTreeMap<Address, Lot>,
    /// Locked shares and their payment, by epoch.
    ends: std::collections::BTreeMap<N, [N; 2]>,
}

fn wrapper_needs(ok: bool, code: u32) -> Result<(), Refusal> { need(ok, "Wrapper", code) }
fn small(v: N) -> u64 { u64::try_from(v).expect("a number of 64 bits") }

impl Shadow {
    fn values(&self, i: usize) -> PoolValues {
        let (v, a) = (&self.venues[i], &self.accounts[&self.venues[i].pool.portfolio]);
        PoolValues { a: small(v.shares.supply), l: small(v.shares.locked), f: small(a.free), e: small(a.own()), i: small(a.sum(|l| l.initial)), r: small(a.sum(|l| l.unpaid)) }
    }
    fn moves(&mut self, from: Address, to: Address, amount: N) { self.pay(from, -amount); self.pay(to, amount); }
    /// Collateral of the pool, to or from a token account.
    fn capital(&mut self, i: usize, tokens: Address, by: N) {
        self.moves(tokens, vault(), by);
        self.accounts.get_mut(&self.venues[i].pool.portfolio).unwrap().free += by;
    }
    fn treasury_earns(&mut self, i: usize, by: N) { let s = &mut self.venues[i].shares; s.accrued += by; s.held += by; }
    /// Fees leave the market: four fifths and the unused buffer to the pool, the rest to the treasury.
    fn settles_fees(&mut self, i: usize) {
        let p = self.venues[i].pool;
        let v = &mut self.venues[i];
        if v.closed { v.shares.recorded = 1; return; }
        let reward = std::mem::take(&mut v.reward);
        let mut returned = 0;
        if v.status == 2 && v.profits == 0 && v.buffer == 0 && v.shares.recorded == 0 {
            returned = (v.shares.seed - v.bad_debt).max(0);
            assert!(returned <= reward, "the buffer came back with the fees");
            (v.shares.recorded, v.shares.returned_buffer) = (1, returned);
        }
        let (lp, treasury, carry) = split_fees(small(reward - returned), small(v.shares.carry));
        v.shares.carry = carry.into();
        self.moves(vault(), p.fee_escrow, reward);
        self.capital(i, p.fee_escrow, N::from(lp) + returned);
        self.book(p.portfolio).fee_income += N::from(lp) + returned;
        self.treasury_earns(i, treasury.into());
    }
    /// A request ends. What an account cannot receive is owed to the owner.
    fn delivers(&mut self, i: usize, request: Address, out: [(Address, Address, bool); 2], amounts: [N; 2]) {
        let mut owed = [0; 2];
        for (n, (from, to, works)) in out.into_iter().enumerate() {
            if amounts[n] == 0 { continue; }
            if works { self.moves(from, to, amounts[n]); } else { owed[n] = amounts[n]; }
        }
        let s = &mut self.venues[i].shares;
        let ask = s.requests.get_mut(&request).unwrap();
        s.pending[usize::from(!ask.buys)] -= ask.amount;
        for n in 0..2 { s.owed[n] += owed[n]; }
        if owed == [0; 2] { self.closes_request(i, request); } else { ask.owed = Some(owed); }
    }
    fn closes_request(&mut self, i: usize, request: Address) {
        self.venues[i].shares.requests.remove(&request);
        self.ended.insert(request, format!("an ended request of pool {i}"));
    }
    fn closes_lot(&mut self, i: usize, lot: Address) {
        self.venues[i].shares.lots.remove(&lot);
        self.ended.insert(lot, format!("an ended lot of pool {i}"));
    }
    /// The asset goes back unchanged.
    fn gives_back(&mut self, sight: &Sight, i: usize, request: Address, to: Option<Address>) {
        let (p, ask) = (self.venues[i].pool, self.venues[i].shares.requests[&request].clone());
        let (from, recorded, mint) = if ask.buys { (p.deposit_escrow, ask.quote_to, quote()) } else { (p.share_escrow, ask.shares_to, p.site.shares(0)) };
        let to = to.unwrap_or(recorded);
        let works = sight.receives(to, mint, ask.user);
        let place = (from, to, works);
        if ask.buys && works { self.user_of(ask.user).returned += ask.amount; }
        self.delivers(i, request, [place, place], if ask.buys { [ask.amount, 0] } else { [0, ask.amount] });
        if let Some(lot) = ask.lot { self.closes_lot(i, lot); }
        self.outcome = Some(LpOutcome::Returned);
    }
    fn executes(&mut self, sight: &Sight, i: usize, request: Address) -> Result<(), Refusal> {
        let (p, ask) = (self.venues[i].pool, self.venues[i].shares.requests[&request].clone());
        assert!(ask.owed.is_none(), "a receipt is not executed");
        if self.venues[i].closed || self.venues[i].status != 0 || sight.slot() - ask.slot >= N::from(EXPIRY) { self.gives_back(sight, i, request, None); return Ok(()); }
        if let Some(l) = self.leg(i, p.portfolio).filter(|l| l.side != FLAT) {
            let v = &self.venues[i];
            wrapper_needs(l.entry == v.sums[at_side(l.side)], 1417)?;
            wrapper_needs(v.mark == sight.round(&p).0, 1418)?;
        }
        self.settles_fees(i);
        let v = self.values(i);
        let outcome = if ask.buys { v.deposit(small(ask.amount), small(ask.min_out)) } else { v.redeem(small(ask.amount), small(ask.min_out), small(ask.max_forfeit), ask.flags) };
        let (pays, holds) = (sight.receives(ask.quote_to, quote(), ask.user), sight.receives(ask.shares_to, p.site.shares(0), ask.user));
        match outcome {
            LpOutcome::Returned => { self.gives_back(sight, i, request, None); return Ok(()); }
            LpOutcome::Deposited { minted, cost } => {
                let (minted, cost, rest) = (N::from(minted), N::from(cost), ask.amount - N::from(cost));
                self.capital(i, p.deposit_escrow, cost);
                self.book(p.portfolio).deposits += cost;
                self.pay(p.share_escrow, minted);
                self.venues[i].shares.supply += minted;
                if pays { self.user_of(ask.user).returned += rest; }
                self.delivers(i, request, [(p.deposit_escrow, ask.quote_to, pays), (p.share_escrow, ask.shares_to, holds)], [rest, minted]);
            }
            LpOutcome::Redeemed { pay, lock, .. } => {
                let (pay, lock) = (N::from(pay), N::from(lock));
                self.pay(p.share_escrow, -ask.amount);
                self.capital(i, p.deposit_escrow, -pay);
                self.book(p.portfolio).withdrawals += pay;
                let s = &mut self.venues[i].shares;
                s.supply -= ask.amount;
                if lock > 0 {
                    let lot = s.lots.get_mut(&ask.lot.unwrap()).unwrap();
                    (lot.epoch, lot.start, lot.shares) = (s.epoch, s.locked, lock);
                    s.locked += lock;
                }
                if pays { self.user_of(ask.user).redeemed += pay; }
                self.delivers(i, request, [(p.deposit_escrow, ask.quote_to, pays); 2], [pay, 0]);
                if let Some(lot) = ask.lot.filter(|_| lock == 0) { self.closes_lot(i, lot); }
            }
        }
        self.outcome = Some(outcome);
        Ok(())
    }
    /// The locked shares receive their part of the equity.
    fn settles_locked(&mut self, i: usize) -> Result<(), Refusal> {
        self.settles_fees(i);
        let (p, v) = (self.venues[i].pool, self.values(i));
        let pay = N::from(v.settle_locked().map_err(|code| ("Wrapper", code))?);
        self.capital(i, p.release_escrow, -pay);
        self.book(p.portfolio).withdrawals += pay;
        let s = &mut self.venues[i].shares;
        s.ends.insert(s.epoch, [s.locked, pay]);
        s.unpaid += pay;
        s.locked = 0;
        s.epoch += 1;
        Ok(())
    }

    fn shares(&mut self, sight: &Sight, data: &[u8], keys: &[Address]) -> Result<(), Refusal> {
        if data[0] == 17 { return self.asserted(data, keys); }
        let i = self.venues.iter().position(|v| keys.contains(&v.pool.key)).expect("a pool the books know");
        let (p, v) = (self.venues[i].pool, |at: usize| N::from(u64_at(data, at)));
        match data[0] {
            7 => {
                self.settles_fees(i);
                let (shares, values) = (v(1), self.values(i));
                wrapper_needs(values.l == 0, 1415)?;
                let pay = N::from(floor(&[small(shares), values.e], &[values.a]).small().unwrap());
                self.pay(keys[14], -shares);
                self.venues[i].shares.supply -= shares;
                self.capital(i, keys[15], -pay);
                self.book(p.portfolio).withdrawals += pay;
                self.user_of(keys[0]).redeemed += pay;
            }
            9 => self.settles_fees(i),
            10 => {
                let s = &mut self.venues[i].shares;
                let held = std::mem::take(&mut s.held);
                s.paid += held;
                self.moves(p.fee_escrow, keys[3], held);
            }
            12 | 16 => {
                let (buys, amount) = (data[0] == 12, v(1));
                let (slot, user) = (sight.slot(), keys[0]);
                let ask = if buys {
                    Ask { user, buys, amount, min_out: v(9), max_forfeit: 0, flags: 0, slot, quote_to: keys[5], shares_to: keys[6], lot: None, owed: None }
                } else {
                    Ask { user, buys, amount, min_out: v(9), max_forfeit: v(26), flags: data[17], slot, quote_to: keys[6], shares_to: keys[5], lot: keys.get(10).copied(), owed: None }
                };
                if buys { self.moves(keys[5], p.deposit_escrow, amount); self.user_of(user).paid_in += amount; } else { self.moves(keys[5], p.share_escrow, amount); }
                let s = &mut self.venues[i].shares;
                s.pending[usize::from(!buys)] += amount;
                if let Some(lot) = ask.lot { s.lots.insert(lot, Lot { user, epoch: s.epoch, start: u32_at(data, 22).into(), shares: 0 }); self.ended.remove(&lot); }
                self.venues[i].shares.requests.insert(keys[4], ask);
                self.ended.remove(&keys[4]);
            }
            13 => self.settles_locked(i)?,
            14 => {
                let s = &mut self.venues[i].shares;
                let lot = s.lots[&keys[2]].clone();
                let [total, payment] = s.ends[&lot.epoch];
                let part = N::from(lot_part(small(lot.start), small(lot.shares), small(total), small(payment)));
                s.unpaid -= part;
                self.moves(p.release_escrow, keys[5], part);
                self.user_of(lot.user).from_locked += part;
                self.closes_lot(i, keys[2]);
            }
            15 => {
                self.settles_fees(i);
                let part = N::from(self.values(i).available());
                self.capital(i, p.fee_escrow, -part);
                self.book(p.portfolio).withdrawals += part;
                self.venues[i].shares.ownerless += part;
                self.treasury_earns(i, part);
            }
            19 => {
                let (reserve, v) = (self.accounts[&p.portfolio].free, &mut self.venues[i]);
                wrapper_needs(!self.accounts[&p.portfolio].legs.contains_key(&i), 1452)?;
                let price = sight.round(&p).0;
                let capacity = Terms { price: small(price), depth: sight.depth, reserve: small(reserve), buffer: 0, slot: 0, market_id: 0 }.capacity();
                v.quotes = Quotes::new(keys[7], &capacity, small(price), small(v.quotes.base));
                v.shares.version += 1;
                v.shares.risk_base = capacity.risk_base.into();
            }
            21 => self.executes(sight, i, keys[14])?,
            22 => self.gives_back(sight, i, keys[5], Some(keys[8])),
            23 => {
                let ask = self.venues[i].shares.requests[&keys[2]].clone();
                let owed = ask.owed.expect("only a receipt is collected");
                for n in 0..2 { self.venues[i].shares.owed[n] -= owed[n]; }
                if owed[0] > 0 {
                    self.moves(p.deposit_escrow, keys[5], owed[0]);
                    let user = self.user_of(ask.user);
                    if ask.buys { user.returned += owed[0]; } else { user.redeemed += owed[0]; }
                }
                if owed[1] > 0 { self.moves(p.share_escrow, keys[6], owed[1]); }
                self.closes_request(i, keys[2]);
            }
            op => panic!("the books do not know instruction {op} of the Wrapper"),
        }
        Ok(())
    }
    /// 11.7 on the numbers of the books, as an owner is shown them.
    fn shown(&self, i: usize, k: Address) -> Claim {
        let (a, l) = (&self.accounts[&k], self.leg(i, k).copied().unwrap_or_default());
        Claim { mask: 255, market: 0, side: l.side as u8, quantity: small(l.raw), profit: small(l.unpaid), capital: small(a.free), backing: small(a.own()), effective: small(self.venues[i].closeable(l.side, l.raw)) }
    }
    fn asserted(&self, data: &[u8], keys: &[Address]) -> Result<(), Refusal> {
        let (is, asked) = (self.shown(self.venue_of(keys[1]), keys[0]), |n: usize| u64_at(data, 11 + 8 * n));
        let conditions = [is.side == data[10] && is.quantity == asked(0), is.effective == 0, is.profit <= asked(1), is.capital >= asked(2), is.profit == asked(1), is.capital == asked(2), is.backing == asked(3), is.effective == asked(4)];
        for (bit, code) in [(0, 1460), (1, 1461), (2, 1462), (3, 1463), (4, 1466), (5, 1467), (6, 1468), (7, 1469)] { wrapper_needs(data[1] >> bit & 1 == 0 || conditions[bit], code)?; }
        Ok(())
    }
}
