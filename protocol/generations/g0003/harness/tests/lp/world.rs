// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP instructions of section 11.1 as a client builds them, and what else a pool's life needs: rounds,
// refreshes of the market, traders. The market comes from a real graduation (tests/graduation/).

/// From this age a request is no longer executed; its asset only goes back.
const EXPIRY: u64 = EXPIRY_AFTER_SLOTS;
const USDC: u64 = 1_000_000;

fn arithmetic() -> Address { named("arithmetic program") }
fn answer() -> Address { named("answer") }
fn stranger() -> Keypair { wallet("stranger") }

/// Fields of PoolV1 (5.4) that the LP lifecycle writes.
mod pol {
    pub const BUFFER_RECORDED: usize = 11; pub const BUFFER_SEED: usize = 488; pub const FEE_CARRY: usize = 496; pub const LOCKED: usize = 504; pub const EPOCH: usize = 512;
    pub const VERSION: usize = 520; pub const RISK_BASE: usize = 528; pub const ACCRUED: usize = 536; pub const PAID: usize = 544; pub const OWNERLESS: usize = 552; pub const PENDING_DEPOSIT: usize = 560;
    pub const PENDING_REDEEM: usize = 568; pub const OWED_QUOTE: usize = 576; pub const OWED_SHARES: usize = 584; pub const BUFFER_RETURNED: usize = 592;
    pub const UNPAID: usize = 608; pub const INCONSISTENT: usize = 616; pub const HELD: usize = 624;
}
/// Fields of LpRequestV2.
mod req {
    pub const KIND: usize = 9; pub const FLAGS: usize = 10; pub const STATE: usize = 11; pub const NONCE: usize = 12; pub const POOL: usize = 16; pub const USER: usize = 48; pub const QUOTE: usize = 80;
    pub const SHARE: usize = 112; pub const AMOUNT: usize = 144; pub const MIN_OUT: usize = 152; pub const SLOT: usize = 160; pub const TIME: usize = 168; pub const LOT: usize = 176;
    pub const OWED_QUOTE: usize = 184; pub const OWED_SHARES: usize = 192; pub const MAX_FORFEIT: usize = 200;
}
/// Fields of Core's market and portfolio at the pin.
mod mkt {
    pub const STATUS: usize = 4; pub const MARK: usize = 80; pub const LAST_ORACLE: usize = 88; pub const MAX_OI: usize = 168; pub const TOTAL_PROFIT: usize = 192; pub const REWARD: usize = 304;
    pub const BUFFER: usize = 400; pub const BAD_DEBT: usize = 456;
}
mod pfl { pub const LOCKED: usize = 16; pub const CAPITAL: usize = 88; pub const MARGIN: usize = 104; pub const LEGS: usize = 144; pub const LEG: usize = 104; }
mod dexf { pub const VAULT: usize = 88; pub const CAPITAL: usize = 96; pub const REWARDS: usize = 120; pub const BUFFER: usize = 128; }

#[derive(Clone, Copy)]
struct Deposit { user: &'static str, amount: u64, min_out: u64, nonce: u32 }
#[derive(Clone, Copy)]
struct Redemption { user: &'static str, shares: u64, min_out: u64, flags: u8, lot: u32, nonce: u32, max_forfeit: u64 }
fn deposit(user: &'static str, amount: u64) -> Deposit { Deposit { user, amount, min_out: 0, nonce: 101 } }
/// A redemption that accepts any result, with a reserved lot of number 7.
fn redemption(user: &'static str, shares: u64) -> Redemption { Redemption { user, shares, min_out: 0, flags: ACCEPT_ZERO, lot: 7, nonce: 1, max_forfeit: MAX } }

fn at(user: &str) -> Address { wallet(user).pubkey() }
fn wrapper_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction { Instruction { program_id: wrapper(), accounts, data } }
fn core_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction { Instruction { program_id: core(), accounts, data } }
/// Seed of a trading account; a client chooses it.
const TRADING_SEED: &str = "perpup-1";
/// The trading account of a user, at the address System `CreateAccountWithSeed` gives it.
fn portfolio_of(user: &str) -> Address { key(sha(&[at(user).as_ref(), TRADING_SEED.as_bytes(), core().as_ref()])) }

impl Pool {
    fn request(&self, user: Address, nonce: u32) -> (Address, u8) { pda(wrapper(), &[b"lprq", self.key.as_ref(), user.as_ref(), &nonce.to_le_bytes()]) }
    fn lot(&self, user: Address, number: u32) -> (Address, u8) { pda(wrapper(), &[b"lot_", self.key.as_ref(), user.as_ref(), &number.to_le_bytes()]) }
    fn epoch_end(&self, epoch: u64) -> Address { pda(wrapper(), &[b"lend", self.key.as_ref(), &epoch.to_le_bytes()]).0 }
    fn context(&self, version: u32) -> Address { pda(wrapper(), &[b"mctx", self.key.as_ref(), &version.to_le_bytes()]).0 }
    fn price(&self) -> Address { price_key(self.site.mint, self.unit) }
    fn reference(&self) -> Address { ref_key(self.site.mint) }
}

/// A position of a portfolio, as Core stores it.
#[derive(Clone, Copy)]
struct Position { offset: usize, long: bool, raw: u64, profit: u64 }

impl World {
    /// The programs without a market, and the test program around the arithmetic.
    fn with_arithmetic() -> Self {
        let mut sim = Sim::new(&std::env::var("HARNESS_PROFILE").expect("HARNESS_PROFILE"));
        sim.set_clock(1, 1);
        sim.add_program(arithmetic(), &elf("LP_ARITHMETIC"));
        sim.airdrop(&keeper().pubkey(), 100_000_000_000);
        let lamports = sim.minimum_balance_for_rent_exemption(24);
        sim.set_account(answer(), Account { lamports, data: vec![0; 24], owner: arithmetic(), executable: false, rent_epoch: 0 });
        Self { sim }
    }
    fn u(&self, k: Address, at: usize) -> u64 { u64_at(&self.data(k), at) }
    fn share_mint(&self, p: &Pool) -> Address { key_at(&self.data(p.key), 80) }
    fn shares(&self, p: &Pool, user: &str) -> Address { shares_of(user, self.share_mint(p)) }
    fn status(&self, p: &Pool) -> u8 { self.data(p.market)[mkt::STATUS] }

    // Instructions

    fn block(&self, p: &Pool) -> Vec<AccountMeta> {
        vec![w(p.key), w(self.share_mint(p)), w(p.market), w(p.portfolio), r(p.price()), r(p.reward), w(p.fee_escrow), w(dex()), w(vault()), r(quote()), r(TOKEN), r(core()), r(p.reference())]
    }
    fn ix_request_deposit(&self, p: &Pool, d: &Deposit) -> Instruction {
        let user = at(d.user);
        let mut data = vec![12u8];
        for v in [d.amount, d.min_out] { data.extend(v.to_le_bytes()); }
        data.extend(d.nonce.to_le_bytes());
        data.extend(self.rent(208).to_le_bytes());
        wrapper_ix(data, vec![ws(user), w(p.key), r(p.market), w(p.deposit_escrow), w(p.request(user, d.nonce).0), w(quote_of(d.user)), r(self.shares(p, d.user)), r(self.share_mint(p)),
            r(quote()), r(TOKEN), r(SYSTEM)])
    }
    fn ix_request_redeem(&self, p: &Pool, q: &Redemption) -> Instruction {
        let user = at(q.user);
        let (base, per_byte) = self.rent_terms();
        let mut data = vec![16u8];
        for v in [q.shares, q.min_out] { data.extend(v.to_le_bytes()); }
        data.push(q.flags);
        for v in [q.lot, q.nonce] { data.extend(v.to_le_bytes()); }
        for v in [q.max_forfeit, base, per_byte] { data.extend(v.to_le_bytes()); }
        let mut accounts = vec![ws(user), w(p.key), r(p.market), w(p.share_escrow), w(p.request(user, q.nonce).0), w(self.shares(p, q.user)), r(quote_of(q.user)), r(self.share_mint(p)),
            r(TOKEN), r(SYSTEM)];
        if q.flags & NO_LOCK == 0 { accounts.push(w(p.lot(user, q.lot).0)); }
        wrapper_ix(data, accounts)
    }
    /// The lot a pending request reserved.
    fn reserved(&self, p: &Pool, request: Address) -> Option<Address> {
        let d = self.data(request);
        if d[req::KIND] == 0 || d[req::FLAGS] & NO_LOCK != 0 { return None; }
        let number = u32::from_le_bytes(d[req::LOT..req::LOT + 4].try_into().unwrap());
        let nonce = u32::from_le_bytes(d[req::NONCE..req::NONCE + 4].try_into().unwrap());
        Some(p.lot(key_at(&d, req::USER), number).0)
            .filter(|k| { let lot = self.data(*k); lot.len() == 104 && u64_at(&lot, 96) == 0 && u64_at(&lot, 88) == u64::from(nonce) })
    }
    fn ix_execute(&self, p: &Pool, payer: Address, request: Address) -> Instruction {
        let d = self.data(request);
        let mut accounts = vec![ws(payer)];
        accounts.extend(self.block(p));
        accounts.extend([w(request), w(key_at(&d, req::USER)), w(key_at(&d, req::QUOTE)), w(key_at(&d, req::SHARE)), w(p.deposit_escrow), w(p.share_escrow)]);
        accounts.extend(self.reserved(p, request).map(w));
        wrapper_ix(vec![21], accounts)
    }
    /// `destination` is the recorded account unless the owner names another.
    fn ix_cancel(&self, p: &Pool, caller: Address, request: Address, destination: Option<Address>) -> Instruction {
        let d = self.data(request);
        let (escrow, recorded, mint) = if d[req::KIND] == 0 { (p.deposit_escrow, key_at(&d, req::QUOTE), quote()) } else { (p.share_escrow, key_at(&d, req::SHARE), self.share_mint(p)) };
        let mut accounts = vec![rs(caller), w(p.key), r(p.market), r(p.price()), r(p.reference()), w(request), w(key_at(&d, req::USER)), w(escrow), w(destination.unwrap_or(recorded)), r(mint), r(TOKEN)];
        accounts.extend(self.reserved(p, request).map(w));
        wrapper_ix(vec![22], accounts)
    }
    fn ix_collect_request(&self, p: &Pool, user: Address, request: Address, quote_account: Address, share_account: Address) -> Instruction {
        let place = |k: Address| if k == quote() || k == self.share_mint(p) { r(k) } else { w(k) };
        wrapper_ix(vec![23], vec![ws(user), w(p.key), w(request), w(p.deposit_escrow), w(p.share_escrow), place(quote_account), place(share_account), r(quote()), r(self.share_mint(p)), r(TOKEN)])
    }
    fn ix_settle_locked(&self, p: &Pool) -> Instruction {
        let mut accounts = vec![ws(opener().pubkey())];
        accounts.extend(self.block(p));
        accounts.extend([w(p.release_escrow), w(p.epoch_end(self.u(p.key, pol::EPOCH))), r(SYSTEM)]);
        wrapper_ix([&[13][..], &self.rent(32).to_le_bytes()].concat(), accounts)
    }
    fn ix_collect_locked(&self, p: &Pool, user: &str, epoch: u64, number: u32) -> Instruction {
        wrapper_ix(vec![14], vec![ws(at(user)), w(p.key), w(p.lot(at(user), number).0), r(p.epoch_end(epoch)), w(p.release_escrow), w(quote_of(user)), r(quote()), r(TOKEN)])
    }
    fn ix_settle_fees(&self, p: &Pool) -> Instruction {
        wrapper_ix(vec![9], vec![w(p.key), w(p.market), w(p.portfolio), r(p.reward), w(p.fee_escrow), w(dex()), w(vault()), r(quote()), r(TOKEN), r(core())])
    }
    fn ix_claim_fees(&self, p: &Pool) -> Instruction { wrapper_ix(vec![10], vec![w(p.key), w(p.fee_escrow), r(quote()), w(treasury()), r(TOKEN)]) }
    /// Core CloseMarket: anyone, once nothing is left in a resolved market. The lamports go to `to`.
    fn ix_close_market(&self, p: &Pool, to: Address) -> Instruction { core_ix(vec![19], vec![w(p.market), rs(keeper().pubkey()), w(to)]) }
    fn ix_redeem_resolved(&self, p: &Pool, user: &str, shares: u64, min_out: u64, flags: u8) -> Instruction {
        let mut accounts = vec![ws(at(user))];
        accounts.extend(self.block(p));
        accounts.extend([w(self.shares(p, user)), w(quote_of(user))]);
        wrapper_ix([&[7][..], &shares.to_le_bytes(), &min_out.to_le_bytes(), &[flags]].concat(), accounts)
    }
    fn ix_recover_orphan(&self, p: &Pool) -> Instruction { wrapper_ix(vec![15], self.block(p)) }
    fn ix_refresh_capacity(&self, p: &Pool) -> Instruction {
        let next = u32_at(&self.data(p.key), pol::VERSION).wrapping_add(1);
        wrapper_ix([&[19][..], &self.rent(1_856).to_le_bytes()].concat(), vec![ws(opener().pubkey()), w(p.key), r(p.market), w(p.portfolio), r(p.adapter), r(p.price()), r(p.reference()),
            w(p.context(next)), r(core()), r(matcher_program()), r(SYSTEM)])
    }

    // Steps that must succeed

    fn deposits(&mut self, p: &Pool, d: &Deposit) -> Address {
        self.share_account(d.user, self.share_mint(p));
        self.must(&[self.ix_request_deposit(p, d)], &[&wallet(d.user)]);
        p.request(at(d.user), d.nonce).0
    }
    fn redeems(&mut self, p: &Pool, q: &Redemption) -> Address {
        self.must(&[self.ix_request_redeem(p, q)], &[&wallet(q.user)]);
        p.request(at(q.user), q.nonce).0
    }
    fn executes(&mut self, p: &Pool, request: Address) { self.must(&[self.ix_execute(p, keeper().pubkey(), request)], &[]); }

    // Rounds and the market

    /// Both venues report `price` in the pool's unit, and the price account shows it. This takes ten
    /// slots; another price than before takes a minute, so that the FEED accepts the movement at once.
    fn next_round(&mut self, p: &Pool, price: u64) {
        self.pass(if price == self.u(p.reference(), 48) { 4 } else { 61 });
        self.accept_round(p, price);
        self.must(&[ix_publish(p.site.mint, p.unit)], &[]);
    }
    /// The round is accepted and not published.
    #[track_caller]
    fn accept_round(&mut self, p: &Pool, price: u64) {
        let round = Round { unit: p.unit, ..self.round(p.site.mint, p.unit, price) };
        self.deliver(&round);
        assert_eq!(u64_at(&self.data(p.reference()), 64) as i64, round.time, "the round at {price} was accepted");
    }
    fn mark(&self, p: &Pool) -> u64 { self.u(p.market, mkt::MARK) }
    fn shown(&self, p: &Pool) -> u64 { self.u(p.price(), 73) }
    fn ix_crank(&self, p: &Pool) -> Instruction {
        Instruction { program_id: adapter_program(), data: vec![1], accounts: vec![r(p.adapter), w(p.market), r(p.price()), r(p.oracle), r(core())] }
    }
    fn crank(&mut self, p: &Pool) {
        if self.u(p.market, mkt::LAST_ORACLE) != self.now().0 { self.must(&[self.ix_crank(p)], &[]); }
    }
    fn ix_refresh(&self, p: &Pool, portfolio: Address) -> Instruction { core_ix(vec![10, 0], vec![w(dex()), w(p.market), w(portfolio)]) }
    fn refresh(&mut self, p: &Pool, portfolio: Address) {
        if self.position(p, portfolio).is_some() { self.must(&[self.ix_refresh(p, portfolio)], &[]); }
    }
    /// Rounds at `price` until the market's mark is there, with the pool's position settled at it.
    fn market_at(&mut self, p: &Pool, price: u64) {
        loop {
            self.next_round(p, price);
            self.crank(p);
            if self.mark(p) == price { break; }
        }
        self.refresh(p, p.portfolio);
    }
    fn position(&self, p: &Pool, portfolio: Address) -> Option<Position> {
        let d = self.data(portfolio);
        (0..8).map(|i| pfl::LEGS + i * pfl::LEG).find(|o| d.len() == 976 && d[*o] != 0 && key_at(&d, o + 16) == p.market)
            .map(|offset| Position { offset, long: d[offset + 1] == 1, raw: u64_at(&d, offset + 48), profit: u64_at(&d, offset + 64) })
    }
    fn open_position(&self, p: &Pool, portfolio: Address) -> Option<Position> { self.position(p, portfolio).filter(|l| l.raw > 0) }

    /// A trader with `amount` of collateral in Core.
    fn trader(&mut self, user: &str, amount: u64) {
        self.sim.airdrop(&at(user), 1_000_000_000);
        self.seed(quote_of(user), token_bytes(quote(), at(user), WALLET_QUOTE));
        let lamports = self.rent(976);
        self.sim.set_account(portfolio_of(user), Account { lamports, data: vec![0; 976], owner: core(), executable: false, rent_epoch: 0 });
        self.must(&[core_ix(vec![5], vec![w(dex()), w(portfolio_of(user)), rs(at(user))]), ix_collateral(user, 6, amount)], &[&wallet(user)]);
    }
    /// A trade against the pool, in as many fills as it needs, at the current mark.
    fn trade(&mut self, p: &Pool, user: &str, buy: bool, mut quantity: u64) {
        let own = portfolio_of(user);
        while quantity > 0 {
            self.crank(p);
            for k in [p.portfolio, own] { self.refresh(p, k); }
            let (mine, pool) = (self.open_position(p, own), self.open_position(p, p.portfolio));
            let closes = mine.is_some_and(|l| l.long != buy);
            let reduces = pool.is_some_and(|l| l.long == buy);
            let mut fill = quantity.min(self.u(key_at(&self.data(p.portfolio), 112), 400));
            if let Some(l) = pool.filter(|_| reduces) { fill = fill.min(l.raw); }
            let (mode, side) = if closes && reduces { (1, !buy) } else if closes || reduces { (4, buy) } else { (0, buy) };
            let mark = self.mark(p);
            let limit = if buy { mark + mark / 20 } else { mark - mark / 20 };
            let data = [&[23, 1, mode, u8::from(side)][..], &fill.to_le_bytes(), &limit.to_le_bytes()].concat();
            let accounts = vec![w(dex()), w(own), rs(at(user)), w(p.portfolio), r(matcher_program()), w(key_at(&self.data(p.portfolio), 112)), w(p.market), r(p.price())];
            self.must(&[compute_limit(1_400_000), core_ix(data, accounts)], &[&wallet(user)]);
            quantity -= fill;
            let mark = self.shown(p);
            self.next_round(p, mark);
        }
        self.market_at(p, self.shown(p));
    }
    /// Anyone starts the wind-down of a market whose price is old.
    fn wind_down(&mut self, p: &Pool) {
        let (slot, now) = self.now();
        self.clock(slot + STALE_SLOTS, now + 3_601);
        self.must(&[core_ix(vec![14], vec![w(p.market), rs(keeper().pubkey())])], &[]);
    }
    /// Anyone clears the remaining legs and resolves the market.
    fn resolve(&mut self, p: &Pool, portfolios: &[Address]) {
        for k in portfolios { self.must(&[core_ix(vec![13], vec![w(dex()), w(p.market), w(*k)])], &[]); }
        self.must(&[core_ix(vec![16], vec![w(dex()), w(p.market)])], &[]);
    }
    fn claim(&mut self, p: &Pool, portfolio: Address) { self.must(&[core_ix(vec![17], vec![w(dex()), w(p.market), w(portfolio)])], &[]); }

    /// The holder's token account is closed by its owner; it is empty first.
    fn close_tokens(&mut self, user: &str, account: Address, to: Address) {
        let amount = self.tokens(account);
        let owner = wallet(user);
        self.must(&[ix_token_transfer(user, account, to, amount), Instruction { program_id: TOKEN, accounts: vec![w(account), w(owner.pubkey()), rs(owner.pubkey())], data: vec![9] }], &[&owner]);
    }
}
/// Core DepositCollateral (6) or WithdrawCollateral (7) of a trader.
fn ix_collateral(user: &str, op: u8, amount: u64) -> Instruction {
    core_ix([&[op][..], &amount.to_le_bytes()].concat(), vec![w(dex()), w(portfolio_of(user)), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)])
}
fn u32_at(d: &[u8], o: usize) -> u32 { u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) }
