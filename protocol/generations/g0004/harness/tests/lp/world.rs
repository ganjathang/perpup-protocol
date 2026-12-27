// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The depositor's instructions as a client builds them, and what else a pool's life needs: rounds, traders
// and the Core calls anyone may send. The market comes from a real graduation.

const USDC: u64 = 1_000_000;
/// Core refuses to wind a market down before its price is older than this many slots.
const STALE_SLOTS: u64 = 9_001;
const ACCEPT_ZERO: u8 = 1;
const NO_LOCK: u8 = 4;
const MAX: u64 = u64::MAX;

/// The pool record.
mod pol {
    pub const SHARE_MINT: usize = 80; pub const FEE_CARRY: usize = 496; pub const LOCKED: usize = 504; pub const EPOCH: usize = 512;
    pub const ACCRUED: usize = 536; pub const PAID: usize = 544; pub const OWNERLESS: usize = 552; pub const PENDING_DEPOSIT: usize = 560;
    pub const PENDING_REDEEM: usize = 568; pub const OWED_QUOTE: usize = 576; pub const OWED_SHARES: usize = 584; pub const UNPAID: usize = 608;
    pub const HELD: usize = 624; pub const MARKET_ID: usize = 464;
}
/// A request.
mod req {
    pub const KIND: usize = 9; pub const FLAGS: usize = 10; pub const NONCE: usize = 12; pub const USER: usize = 48; pub const QUOTE: usize = 80;
    pub const SHARE: usize = 112; pub const LOT: usize = 176;
}
/// Core's market and portfolio.
mod mkt {
    pub const STATUS: usize = 4; pub const INSURANCE: usize = 368; pub const MARK: usize = 280; pub const LAST_ORACLE: usize = 288;
    pub const TOTAL_PROFIT: usize = 376; pub const BUFFER: usize = 392; pub const REWARD: usize = 400; pub const RES_NUM: usize = 408;
    pub const RES_DEN: usize = 416; pub const ID: usize = 8;
}
mod pfl { pub const CAPITAL: usize = 104; pub const LOCKED: usize = 112; pub const IM: usize = 128; pub const LEGS: usize = 136; pub const LEG: usize = 96; }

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
fn trading(user: &str) -> Keypair { wallet(&format!("portfolio of {user}")) }
fn portfolio_of(user: &str) -> Address { trading(user).pubkey() }
/// floor(a x b / c) without loss.
fn part(a: u64, b: u64, c: u64) -> u64 { if c == 0 { 0 } else { u64::try_from(u128::from(a) * u128::from(b) / u128::from(c)).unwrap() } }

impl Pool {
    fn request(&self, user: Address, nonce: u32) -> Address { pda(wrapper(), &[b"lprq", self.key.as_ref(), user.as_ref(), &nonce.to_le_bytes()]).0 }
    fn lot(&self, user: Address, number: u32) -> Address { pda(wrapper(), &[b"lot_", self.key.as_ref(), user.as_ref(), &number.to_le_bytes()]).0 }
    fn epoch_end(&self, epoch: u64) -> Address { pda(wrapper(), &[b"lend", self.key.as_ref(), &epoch.to_le_bytes()]).0 }
    fn price(&self) -> Address { price_key(self.site.mint, self.unit) }
    fn reference(&self) -> Address { ref_key(self.site.mint) }
}

/// A position of a portfolio, as Core stores it.
#[derive(Clone, Copy, Debug)]
struct Position { place: u8, side: u8, raw: u64, profit: u64 }

/// The pool's money as the Wrapper reads it.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Money { free: u64, locked: u64, profit: u64, buffer: u64, im: u64 }
impl Money {
    fn equity(&self) -> u64 { self.free + self.locked }
    fn available(&self) -> u64 {
        let reserve = self.im * 5;
        if self.equity() < reserve { 0 } else { self.free.min(self.equity() - reserve) }
    }
}

/// `redeems_for` of a pool with the money `m`, `total` shares of which `ordinary` are not locked.
fn redeemed(m: Money, total: u64, ordinary: u64, shares: u64) -> (u64, u64) {
    let cover = u128::from(shares) * u128::from(m.available()) * u128::from(total) / (u128::from(ordinary) * u128::from(m.equity()));
    let paid = u64::try_from(cover.min(u128::from(shares))).unwrap();
    (part(paid, m.equity(), total), shares - paid)
}

impl World {
    /// A pool that this line's graduation made, its market open.
    fn graduated() -> (Self, Pool) { Self::graduated_with(&[]) }
    fn graduated_with(replaced: &[(&str, &str)]) -> (Self, Pool) {
        let mut world = Self::reserved_with(replaced);
        let g = world.graduation();
        world.must(&g.ixs(), &[]);
        (world, g.pool)
    }
    fn u(&self, k: Address, at: usize) -> u64 { u64_at(&self.data(k), at) }
    fn share_mint(&self, p: &Pool) -> Address { key_at(&self.data(p.key), pol::SHARE_MINT) }
    fn shares(&self, p: &Pool, user: &str) -> Address { shares_of(user, self.share_mint(p)) }
    fn held(&self, p: &Pool, user: &str) -> u64 { self.tokens(self.shares(p, user)) }
    fn pool_supply(&self, p: &Pool) -> u64 { u64_at(&self.data(self.share_mint(p)), 36) }
    fn total(&self, p: &Pool) -> u64 { self.pool_supply(p) + self.u(p.key, pol::LOCKED) }
    fn status(&self, p: &Pool) -> u8 { self.data(p.market)[mkt::STATUS] }
    fn capital(&self, p: &Pool) -> u64 { self.u(p.portfolio, pfl::CAPITAL) }
    fn money(&self, p: &Pool) -> Money {
        Money {
            free: self.capital(p), locked: self.u(p.portfolio, pfl::LOCKED), im: self.u(p.portfolio, pfl::IM),
            profit: self.position(p, p.portfolio).map_or(0, |l| l.profit),
            buffer: if self.status(p) == 0 { self.u(p.market, mkt::BUFFER) } else { 0 },
        }
    }
    fn position(&self, p: &Pool, portfolio: Address) -> Option<Position> {
        let d = self.data(portfolio);
        (0u8..8).find_map(|i| {
            let o = pfl::LEGS + usize::from(i) * pfl::LEG;
            (d.len() == 904 && d[o] != 0 && key_at(&d, o + 16) == p.market)
                .then(|| Position { place: i, side: d[o + 1], raw: u64_at(&d, o + 48), profit: u64_at(&d, o + 64) })
        })
    }

    /// What a redemption of `shares` must give, from the values as they stand: cash paid and shares locked.
    fn redeems_for(&self, p: &Pool, shares: u64) -> (u64, u64) { redeemed(self.money(p), self.total(p), self.pool_supply(p), shares) }

    // Instructions of the Wrapper

    fn block(&self, p: &Pool) -> Vec<AccountMeta> {
        vec![w(p.key), w(self.share_mint(p)), w(p.market), w(p.portfolio), r(p.price()), r(p.reward), w(p.fee_escrow), r(dex()), w(vault()), r(quote()), r(TOKEN), r(core()), r(p.reference())]
    }
    fn ix_request_deposit(&self, p: &Pool, d: &Deposit) -> Instruction {
        let user = at(d.user);
        let mut data = vec![12u8];
        for v in [d.amount, d.min_out] { data.extend(v.to_le_bytes()); }
        data.extend(d.nonce.to_le_bytes());
        data.extend(self.rent(208).to_le_bytes());
        wrapper_ix(data, vec![ws(user), w(p.key), r(p.market), w(p.deposit_escrow), w(p.request(user, d.nonce)), w(quote_of(d.user)), r(self.shares(p, d.user)), r(self.share_mint(p)),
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
        let mut accounts = vec![ws(user), w(p.key), r(p.market), w(p.share_escrow), w(p.request(user, q.nonce)), w(self.shares(p, q.user)), r(quote_of(q.user)), r(self.share_mint(p)),
            r(TOKEN), r(SYSTEM)];
        if q.flags & NO_LOCK == 0 { accounts.push(w(p.lot(user, q.lot))); }
        wrapper_ix(data, accounts)
    }
    /// The lot a pending request reserved.
    fn reserved_lot(&self, p: &Pool, request: Address) -> Option<Address> {
        let d = self.data(request);
        if d[req::KIND] == 0 || d[req::FLAGS] & NO_LOCK != 0 { return None; }
        let number = u32::from_le_bytes(d[req::LOT..req::LOT + 4].try_into().unwrap());
        Some(p.lot(key_at(&d, req::USER), number))
    }
    fn ix_execute(&self, p: &Pool, request: Address) -> Instruction {
        let d = self.data(request);
        let mut accounts = vec![ws(keeper().pubkey())];
        accounts.extend(self.block(p));
        accounts.extend([w(request), w(key_at(&d, req::USER)), w(key_at(&d, req::QUOTE)), w(key_at(&d, req::SHARE)), w(p.deposit_escrow), w(p.share_escrow)]);
        accounts.extend(self.reserved_lot(p, request).map(w));
        wrapper_ix(vec![21], accounts)
    }
    fn ix_cancel(&self, p: &Pool, caller: Address, request: Address) -> Instruction {
        let d = self.data(request);
        let (escrow, recorded, mint) = if d[req::KIND] == 0 { (p.deposit_escrow, key_at(&d, req::QUOTE), quote()) } else { (p.share_escrow, key_at(&d, req::SHARE), self.share_mint(p)) };
        let mut accounts = vec![rs(caller), w(p.key), r(p.market), r(p.price()), r(p.reference()), w(request), w(key_at(&d, req::USER)), w(escrow), w(recorded), r(mint), r(TOKEN)];
        accounts.extend(self.reserved_lot(p, request).map(w));
        wrapper_ix(vec![22], accounts)
    }
    fn ix_collect_request(&self, p: &Pool, user: &str, request: Address) -> Instruction {
        let shares = self.shares(p, user);
        wrapper_ix(vec![23], vec![ws(at(user)), w(p.key), w(request), w(p.deposit_escrow), w(p.share_escrow), w(quote_of(user)), w(shares), r(quote()), r(self.share_mint(p)), r(TOKEN)])
    }
    fn ix_settle_locked(&self, p: &Pool) -> Instruction {
        let mut accounts = vec![ws(opener().pubkey())];
        accounts.extend(self.block(p));
        accounts.extend([w(p.release_escrow), w(p.epoch_end(self.u(p.key, pol::EPOCH))), r(SYSTEM)]);
        wrapper_ix([&[13][..], &self.rent(32).to_le_bytes()].concat(), accounts)
    }
    fn ix_collect_locked(&self, p: &Pool, user: &str, epoch: u64, number: u32) -> Instruction {
        wrapper_ix(vec![14], vec![ws(at(user)), w(p.key), w(p.lot(at(user), number)), r(p.epoch_end(epoch)), w(p.release_escrow), w(quote_of(user)), r(quote()), r(TOKEN)])
    }
    fn ix_settle_fees(&self, p: &Pool) -> Instruction {
        wrapper_ix(vec![9], vec![w(p.key), w(p.market), w(p.portfolio), r(p.reward), w(p.fee_escrow), r(dex()), w(vault()), r(quote()), r(TOKEN), r(core())])
    }
    fn ix_claim_fees(&self, p: &Pool) -> Instruction { wrapper_ix(vec![10], vec![w(p.key), w(p.fee_escrow), r(quote()), w(treasury()), r(TOKEN)]) }
    fn ix_redeem_resolved(&self, p: &Pool, user: &str, shares: u64) -> Instruction {
        let mut accounts = vec![ws(at(user))];
        accounts.extend(self.block(p));
        accounts.extend([w(self.shares(p, user)), w(quote_of(user))]);
        wrapper_ix([&[7][..], &shares.to_le_bytes(), &0u64.to_le_bytes(), &[ACCEPT_ZERO]].concat(), accounts)
    }
    fn ix_recover_orphan(&self, p: &Pool) -> Instruction { wrapper_ix(vec![15], self.block(p)) }

    // Transactions that must succeed or be refused

    /// Sends and prints what the instruction cost.
    #[track_caller]
    fn ok(&mut self, label: &str, ix: Instruction, signers: &[&Keypair]) -> Outcome {
        let out = send(self, signers, &[compute_limit(1_400_000), ix]);
        assert!(out.accepted, "{label}: {} from {}", out.error, out.program);
        println!("[measure] {label}: {} CU, {} bytes, depth {}", out.cu, out.bytes, out.max_invoke_depth);
        assert!(out.bytes <= 1_232, "{label}: {} bytes", out.bytes);
        out
    }
    #[track_caller]
    fn refused(&self, label: &str, ix: Instruction, signers: &[&Keypair], program: &'static str, code: u32) {
        let out = send(&mut self.clone(), signers, &[compute_limit(1_400_000), ix]);
        assert!(out.matches(&Expect::Code(program, code)), "{label}: expected {program} {code}, got {} from {}", out.error, out.program);
    }

    fn requests_deposit(&mut self, p: &Pool, d: &Deposit) -> Address {
        self.share_account(d.user, self.share_mint(p));
        self.ok("RequestDeposit", self.ix_request_deposit(p, d), &[&wallet(d.user)]);
        p.request(at(d.user), d.nonce)
    }
    fn requests_redemption(&mut self, p: &Pool, q: &Redemption) -> Address {
        self.ok("RequestRedeem", self.ix_request_redeem(p, q), &[&wallet(q.user)]);
        p.request(at(q.user), q.nonce)
    }
    #[track_caller]
    fn executes(&mut self, p: &Pool, request: Address) -> Outcome { self.ok("ExecuteLpRequest", self.ix_execute(p, request), &[]) }

    // Rounds and the market

    fn ix_record(&self, p: &Pool) -> Instruction { Instruction { program_id: adapter_program(), data: vec![2, 1], accounts: vec![w(p.adapter), r(p.price())] } }
    fn ix_crank(&self, p: &Pool) -> Instruction {
        let oracle = p.oracle;
        Instruction { program_id: adapter_program(), data: vec![1], accounts: vec![r(p.adapter), w(p.market), r(oracle), r(core())] }
    }
    /// Both venues report `price`, and the price account shows it; a movement needs a minute.
    fn next_round(&mut self, p: &Pool, price: u64) {
        self.pass(if price == self.u(p.price(), 73) { 4 } else { 61 });
        let round = Round { unit: p.unit, ..self.round(p.site.mint, p.unit, price) };
        self.deliver(&round);
        self.must(&[ix_publish(p.site.mint, p.unit)], &[]);
    }
    /// The Adapter takes the shown price and moves the mark towards it.
    fn crank(&mut self, p: &Pool) { self.must(&[self.ix_record(p), self.ix_crank(p)], &[]); }
    fn mark(&self, p: &Pool) -> u64 { self.u(p.market, mkt::MARK) }
    /// A fresh round at the mark, so that a request made before it can be priced.
    fn priced_round(&mut self, p: &Pool) {
        let mark = self.mark(p);
        self.next_round(p, mark);
        self.crank(p);
        assert_eq!(self.mark(p), mark);
    }
    /// Rounds until the mark is `price`, with nothing refreshed. The FEED takes a fifth per minute.
    fn mark_to(&mut self, p: &Pool, price: u64) {
        for _ in 0..1_000 {
            let shown = self.u(p.price(), 73);
            self.next_round(p, price.clamp(shown - shown / 5, shown + shown / 5));
            self.crank(p);
            if self.mark(p) == price { return; }
        }
        panic!("the mark did not reach {price}");
    }
    /// Core Refresh (10) of a portfolio that has a position in the pool's market.
    fn ix_refresh(&self, p: &Pool, portfolio: Address) -> Instruction { core_ix(vec![10], vec![r(dex()), w(portfolio), w(p.market)]) }
    fn refresh(&mut self, p: &Pool, portfolio: Address) {
        if self.position(p, portfolio).is_some() { self.must(&[self.ix_refresh(p, portfolio)], &[]); }
    }

    /// A trader with `amount` of collateral in Core.
    fn trader(&mut self, user: &str, amount: u64) {
        self.sim.airdrop(&at(user), 1_000_000_000);
        self.seed(quote_of(user), token_bytes(quote(), at(user), WALLET_QUOTE));
        let create = self.create_account(portfolio_of(user), 904, core());
        let init = core_ix(vec![5], vec![r(dex()), ws(portfolio_of(user)), rs(at(user))]);
        self.must(&[create, init, ix_collateral(user, portfolio_of(user), amount)], &[&trading(user), &wallet(user)]);
    }
    /// One fill of `quantity` against the pool at the current mark.
    fn ix_trade(&self, p: &Pool, user: &str, buys: bool, only_reduces: bool, quantity: u64) -> Instruction {
        let limit: u64 = if buys { 1_000_000_000_000 } else { 1 };
        core_ix([&[23, u8::from(only_reduces), u8::from(buys)][..], &quantity.to_le_bytes(), &limit.to_le_bytes()].concat(),
            vec![r(dex()), w(portfolio_of(user)), rs(at(user)), w(p.portfolio), r(matcher_program()), w(p.matcher), r(INSTRUCTIONS), w(p.market)])
    }
    #[track_caller]
    fn trade(&mut self, p: &Pool, user: &str, buys: bool, only_reduces: bool, quantity: u64) {
        for k in [p.portfolio, portfolio_of(user)] { self.refresh(p, k); }
        let ix = self.ix_trade(p, user, buys, only_reduces, quantity);
        self.must(&[compute_limit(1_400_000), ix], &[&wallet(user)]);
    }
    /// The largest quantity of one opening.
    fn capacity(&self, p: &Pool) -> u64 { self.u(p.matcher, 224) }

    /// Anyone starts the wind-down of a market whose price is old.
    fn wind_down(&mut self, p: &Pool) {
        let (slot, now) = self.now();
        self.clock(slot + STALE_SLOTS, now + 3_601);
        self.must(&[core_ix(vec![14], vec![w(p.market)])], &[]);
    }
    /// Anyone settles and clears the positions and resolves the market.
    fn resolve(&mut self, p: &Pool, traders: &[&str]) {
        let all: Vec<Address> = traders.iter().map(|u| portfolio_of(u)).chain([p.portfolio]).collect();
        for k in &all {
            if self.position(p, *k).is_some_and(|l| l.side != 0) {
                self.must(&[self.ix_refresh(p, *k)], &[]);
                self.must(&[core_ix(vec![13], vec![w(p.market), w(*k)])], &[]);
            }
        }
        self.must(&[core_ix(vec![16], vec![w(p.market)])], &[]);
    }
    fn claim(&mut self, p: &Pool, portfolio: Address) {
        if let Some(l) = self.position(p, portfolio) { self.must(&[core_ix(vec![17, l.place], vec![w(p.market), w(portfolio)])], &[]); }
    }
    /// Anyone adds `amount` to the pool's capital, or to the market's buffer.
    fn donate(&mut self, p: &Pool, user: &str, to_buffer: bool, amount: u64) {
        let ix = if to_buffer {
            core_ix([&[24][..], &amount.to_le_bytes()].concat(), vec![r(dex()), w(p.market), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)])
        } else {
            ix_collateral(user, p.portfolio, amount)
        };
        self.must(&[ix], &[&wallet(user)]);
    }
}
/// Core DepositCollateral (6).
fn ix_collateral(user: &str, portfolio: Address, amount: u64) -> Instruction {
    core_ix([&[6][..], &amount.to_le_bytes()].concat(), vec![r(dex()), w(portfolio), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)])
}
