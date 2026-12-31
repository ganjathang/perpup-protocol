// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The depositor's instructions as a client builds them, and what else a pool's life needs: rounds, traders
// and the Core calls anyone may send. The market comes from a real graduation.

const USDC: u64 = 1_000_000;
/// Core refuses to wind a market down before its price is older than this many slots.
const STALE_SLOTS: u64 = 9_001;
const ACCEPT_ZERO: u8 = 1;
const TAKE_FREE: u8 = 2;
/// The exit fee of a priced redemption, in basis points.
const EXIT_FEE_BPS: u128 = 20;

/// The reserve of the Wrapper under test, in basis points of the position's value: that of the policy, or the one that
/// `HARNESS_RESERVE_BPS` names for a build made with it.
fn reserve_bps() -> u128 { std::env::var("HARNESS_RESERVE_BPS").map_or(33_300, |v| v.parse().expect("HARNESS_RESERVE_BPS is a number")) }
const MAX: u64 = u64::MAX;

/// The pool record.
mod pol {
    pub const SHARE_MINT: usize = 80; pub const FEE_CARRY: usize = 496;
    pub const ACCRUED: usize = 536; pub const PAID: usize = 544; pub const OWNERLESS: usize = 552; pub const PENDING_DEPOSIT: usize = 560;
    pub const PENDING_REDEEM: usize = 568; pub const OWED_QUOTE: usize = 576; pub const OWED_SHARES: usize = 584;
    /// Words that nothing writes.
    pub const RESERVED: [usize; 3] = [504, 512, 608];
    pub const HELD: usize = 624; pub const MARKET_ID: usize = 464;
}
/// A request.
mod req {
    pub const KIND: usize = 9; pub const FLAGS: usize = 10; pub const NONCE: usize = 12; pub const USER: usize = 48; pub const QUOTE: usize = 80;
    pub const SHARE: usize = 112;
}
/// Core's market and portfolio.
mod mkt {
    pub const STATUS: usize = 4; pub const INSURANCE: usize = 368; pub const MARK: usize = 280; pub const LAST_ORACLE: usize = 288;
    pub const TOTAL_PROFIT: usize = 376; pub const BUFFER: usize = 392; pub const REWARD: usize = 400; pub const RES_NUM: usize = 408;
    pub const RES_DEN: usize = 416; pub const ID: usize = 8;
}
mod pfl { pub const CAPITAL: usize = 104; pub const LOCKED: usize = 112; pub const IM: usize = 128; pub const LEGS: usize = 136; pub const LEG: usize = 96; }

#[derive(Clone, Copy)]
/// `max_loss` is the most that leaving at once may cost; 0 refuses every deposit.
struct Deposit { user: &'static str, amount: u64, min_out: u64, nonce: u32, max_loss: u64 }
#[derive(Clone, Copy)]
struct Redemption { user: &'static str, shares: u64, min_out: u64, flags: u8, nonce: u32, max_forfeit: u64 }
/// A deposit that accepts any price.
fn deposit(user: &'static str, amount: u64) -> Deposit { Deposit { user, amount, min_out: 0, nonce: 101, max_loss: MAX } }
/// A redemption that accepts any result: what is free, also nothing.
fn redemption(user: &'static str, shares: u64) -> Redemption { Redemption { user, shares, min_out: 0, flags: ACCEPT_ZERO | TAKE_FREE, nonce: 1, max_forfeit: MAX } }

fn at(user: &str) -> Address { wallet(user).pubkey() }
fn wrapper_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction { Instruction { program_id: wrapper(), accounts, data } }
fn core_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction { Instruction { program_id: core(), accounts, data } }
fn trading(user: &str) -> Keypair { wallet(&format!("portfolio of {user}")) }
fn portfolio_of(user: &str) -> Address { trading(user).pubkey() }
/// floor(a x b / c) without loss.
fn part(a: u64, b: u64, c: u64) -> u64 { if c == 0 { 0 } else { u64::try_from(u128::from(a) * u128::from(b) / u128::from(c)).unwrap() } }

impl Pool {
    fn request(&self, user: Address, nonce: u32) -> Address { pda(wrapper(), &[b"lprq", self.key.as_ref(), user.as_ref(), &nonce.to_le_bytes()]).0 }
    fn price(&self) -> Address { price_key(self.site.mint, self.unit) }
}

/// A position of a portfolio, as Core stores it.
#[derive(Clone, Copy, Debug)]
struct Position { place: u8, side: u8, raw: u64, profit: u64 }

/// The pool's money as the Wrapper reads it, the value of its position at the mark, what the open positions of the market
/// hold back, and what the position gains, or loses below zero, from the mark to the last look.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Money { free: u64, locked: u64, profit: u64, buffer: u64, im: u64, value: u64, open: u64, moves: i128 }
impl Money {
    fn equity(&self) -> u64 { self.free + self.locked }
    /// What stays in the pool: for its own position, or for what is open in the market, whichever is larger.
    fn reserve(&self) -> u64 { u64::try_from((u128::from(self.value) * reserve_bps()).div_ceil(10_000)).unwrap().max(self.open) }
    /// `Q`: the free capital that Core lets leave, above the reserve.
    fn available(&self) -> u64 {
        let free = if self.im > self.equity() { 0 } else { self.free.min(self.equity() - self.im) };
        free.min(self.equity().saturating_sub(self.reserve()))
    }
    /// What the shares are paid from: the equity, less the loss up to the look that the unpaid gain does not cover.
    fn worth(&self) -> u64 { self.worth_with(self.equity()) }
    fn worth_with(&self, equity: u64) -> u64 {
        let all = i128::from(equity) + i128::from(self.profit) + self.moves;
        u64::try_from(all.clamp(0, i128::from(equity))).unwrap()
    }
    /// What a joiner pays for: equity, unpaid gain, buffer and a gain up to the look.
    fn price(&self) -> u64 { self.equity() + self.profit + self.buffer + u64::try_from(self.moves.max(0)).unwrap() }
    /// Whether anybody but its user may execute a deposit or a redemption at this look: what the way from the mark to it
    /// costs the user is at most the exit fee's part of what the shares are priced from at the mark.
    fn near(&self, deposit: bool) -> bool {
        let within = |way: i128, base: u64| way.max(0) * 10_000 <= i128::from(base) * EXIT_FEE_BPS as i128;
        if deposit { within(self.moves, self.equity() + self.profit + self.buffer) } else { within(-self.moves - i128::from(self.profit), self.equity()) }
    }
}

/// What a redemption of `shares` out of `total` gives from the money `m`, if it takes what is free: the payment less the
/// exit fee, and the shares that stay with the holder. A pool with equity at the mark and none at the look ends no share.
fn redeemed(m: Money, total: u64, shares: u64) -> (u64, u64) {
    let burned = if m.equity() == 0 { shares } else { shares.min(part(m.available(), total, m.equity())) };
    if m.equity() > 0 && m.worth() == 0 { return (0, shares); }
    let gross = part(burned, m.worth(), total);
    let fee = if burned == total { 0 } else { u64::try_from((u128::from(gross) * EXIT_FEE_BPS).div_ceil(10_000)).unwrap() };
    (gross - fee, shares - burned)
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
    fn total(&self, p: &Pool) -> u64 { self.pool_supply(p) }
    fn status(&self, p: &Pool) -> u8 { self.data(p.market)[mkt::STATUS] }
    fn capital(&self, p: &Pool) -> u64 { self.u(p.portfolio, pfl::CAPITAL) }
    fn money(&self, p: &Pool) -> Money {
        Money {
            free: self.capital(p), locked: self.u(p.portfolio, pfl::LOCKED), im: self.u(p.portfolio, pfl::IM),
            profit: self.position(p, p.portfolio).map_or(0, |l| l.profit),
            buffer: if self.status(p) == 0 { self.u(p.market, mkt::BUFFER) } else { 0 },
            value: self.position_value(p),
            open: self.open_reserve(p),
            moves: self.moves(p),
        }
    }
    /// What the pool's position gains, or loses below zero, from the mark to the last look, rounded up. A Pyth price has
    /// no looks.
    fn moves(&self, p: &Pool) -> i128 {
        let Some(l) = self.position(p, p.portfolio).filter(|l| l.side != 0) else { return 0 };
        if !self.exists(p.market) || self.data(p.price())[8] == 2 { return 0; }
        let (mark, look) = (self.mark(p), self.u(p.price(), 216));
        let way = (i128::from(self.stands_for(p, p.portfolio)) * i128::from(mark.abs_diff(look)) + 999_999) / 1_000_000;
        if (l.side == 1) == (look >= mark) { way } else { -way }
    }
    /// Stands in for a look of the price program in this slot: `price` is what its pool shows, and nothing is published.
    fn looks_at(&mut self, p: &Pool, price: u64) {
        let slot = self.now().0;
        let mut data = self.data(p.price());
        data[216..224].copy_from_slice(&price.to_le_bytes());
        data[224..232].copy_from_slice(&(slot << 16).to_le_bytes());
        self.put_price(p.price(), data);
    }
    /// A look of this slot at the price of the last one, unless this slot has one or the source has none.
    fn looks_again(&mut self, p: &Pool) {
        let (slot, last) = (self.now().0, self.u(p.price(), 224) >> 16);
        if self.data(p.price())[8] != 2 && last != slot { self.looks_at(p, self.u(p.price(), 216)); }
    }
    /// While anything is open in an Active market: four times the value of the larger open side or two and a half times
    /// that of the ceiling per side, at the mark, each rounded up, and at most the largest word; and at least
    /// Core's least margin with the fee of taking a position over.
    fn open_reserve(&self, p: &Pool) -> u64 {
        if !self.exists(p.market) || self.status(p) != 0 { return 0; }
        let side = self.u(p.market, 320).max(self.u(p.market, 328));
        if side == 0 { return 0; }
        let value = |count: u64| (u128::from(count) * u128::from(self.mark(p))).div_ceil(1_000_000).min(u128::from(MAX));
        let held = (value(side) * 40_000).div_ceil(10_000).max((value(self.u(p.market, 248)) * 25_000).div_ceil(10_000)).max(1_025_642);
        u64::try_from(held).unwrap_or(MAX)
    }
    /// The contracts that the units of the pool's position are worth, times the mark, each rounded up.
    fn position_value(&self, p: &Pool) -> u64 {
        let Some(l) = self.position(p, p.portfolio).filter(|l| l.side != 0) else { return 0 };
        if !self.exists(p.market) { return 0; }
        let side = 8 * usize::from(l.side - 1);
        let (open, units) = (self.u(p.market, 320 + side), self.u(p.market, 336 + side));
        let held = if units <= open { l.raw } else { u64::try_from((u128::from(l.raw) * u128::from(open)).div_ceil(u128::from(units))).unwrap() };
        u64::try_from((u128::from(held) * u128::from(self.mark(p))).div_ceil(1_000_000)).unwrap()
    }
    fn position(&self, p: &Pool, portfolio: Address) -> Option<Position> {
        let d = self.data(portfolio);
        (0u8..8).find_map(|i| {
            let o = pfl::LEGS + usize::from(i) * pfl::LEG;
            (d.len() == 904 && d[o] != 0 && key_at(&d, o + 16) == p.market)
                .then(|| Position { place: i, side: d[o + 1], raw: u64_at(&d, o + 48), profit: u64_at(&d, o + 64) })
        })
    }

    /// The contracts that the units of `portfolio`'s position stand for, rounded up: its side may have been cut.
    fn stands_for(&self, p: &Pool, portfolio: Address) -> u64 {
        let Some(l) = self.position(p, portfolio).filter(|l| l.side != 0) else { return 0 };
        let side = 8 * usize::from(l.side - 1);
        let (open, units) = (self.u(p.market, 320 + side), self.u(p.market, 336 + side));
        if units <= open { l.raw } else { u64::try_from((u128::from(l.raw) * u128::from(open)).div_ceil(u128::from(units))).unwrap() }
    }
    /// The money a priced execution reads, calculated from the accounts as they stand and in the program's order: Core
    /// refreshes the pool's position, then the pool's part of the waiting fees becomes capital. No instruction is sent.
    /// `None` if Core would not refresh: the position's loss is above the pool's money.
    fn expected_money(&self, p: &Pool) -> Option<Money> {
        let mut m = self.money(p);
        let market = |at: usize| u128::from(self.u(p.market, at));
        let status = self.status(p);
        if let Some(l) = self.position(p, p.portfolio).filter(|_| status < 2) {
            const PRICE_UNIT: u128 = 1_000_000 * 10_000;
            let leg = pfl::LEGS + usize::from(l.place) * pfl::LEG;
            let entry = u128::from(self.u(p.portfolio, leg + 56));
            let k = if l.side == 0 { entry } else { market(304 + 8 * usize::from(l.side - 1)) };
            let lock = u128::from(self.u(p.portfolio, leg + 88));
            let (raw, unpaid) = (u128::from(l.raw), u128::from(l.profit));
            // The price since the last settlement. A loss takes unpaid gain first, then the position's lock.
            let won = raw * k.saturating_sub(entry) / PRICE_UNIT;
            let lost = (raw * entry.saturating_sub(k)).div_ceil(PRICE_UNIT);
            let from_gains = lost.min(unpaid + won);
            let from_lock = (lost - from_gains).min(lock);
            let debt = lost - from_gains - from_lock;
            let (cash, unpaid) = (lock - from_lock, unpaid + won - from_gains);
            // What the market can pay of the gain now.
            let owed = market(376) + won - from_gains;
            let (insurance, lent) = (market(368), market(384));
            let repaid = from_lock.min(lent);
            let (pool_cash, insurance, lent) = (market(360) + from_lock - repaid, insurance + repaid, lent - repaid);
            let lend_bps = u128::from(u16::from_le_bytes(self.data(p.market)[6..8].try_into().unwrap()));
            let funds = pool_cash + insurance.min(((insurance + lent) * lend_bps / 10_000).saturating_sub(lent));
            let paid = if status != 0 { 0 } else if owed <= funds { unpaid } else { pool_cash.saturating_sub(owed.saturating_sub(unpaid)) };
            // The margins of the contracts at the mark.
            let contracts = u128::from(self.stands_for(p, p.portfolio));
            let side = 8 * usize::from(l.side.saturating_sub(1));
            let cut = l.side != 0 && market(336 + side) > market(320 + side) && contracts > 0;
            let extra = if cut { (contracts - 1) / 2_000_000 + 1 } else { 0 };
            let value = (contracts * u128::from(self.mark(p))).div_ceil(1_000_000);
            let margin = |bps: usize| if raw == 0 { 0 } else { ((value * market(bps)).div_ceil(10_000) + extra).max(market(256)) };
            let (mm, im) = (margin(216), margin(208));
            let locked = cash.min(mm);
            let spare = (u128::from(m.free) + cash - locked + paid).checked_sub(debt)?;
            let more = spare.min(mm - locked);
            let atoms = |found: u128| u64::try_from(found).unwrap();
            (m.free, m.locked, m.im) = (atoms(spare - more), atoms(locked + more), atoms(im));
            (m.profit, m.value) = (atoms(unpaid - paid), if l.side == 0 { 0 } else { atoms(value) });
        }
        m.free += u64::try_from((market(mkt::REWARD) * 8_000 + u128::from(self.u(p.key, pol::FEE_CARRY))) / 10_000).unwrap();
        Some(m)
    }
    /// What a redemption of `shares` executed now must give: cash paid and shares that stay.
    #[track_caller]
    fn redeems_for(&self, p: &Pool, shares: u64) -> (u64, u64) { redeemed(self.expected_money(p).expect("a refresh"), self.total(p), shares) }

    // Instructions of the Wrapper

    fn block(&self, p: &Pool) -> Vec<AccountMeta> {
        vec![w(p.key), w(self.share_mint(p)), w(p.market), w(p.portfolio), r(p.price()), r(p.reward), w(p.fee_escrow), r(dex()), w(vault()), r(quote()), r(TOKEN), r(core())]
    }
    fn ix_request_deposit(&self, p: &Pool, d: &Deposit) -> Instruction {
        let user = at(d.user);
        let mut data = vec![12u8];
        for v in [d.amount, d.min_out] { data.extend(v.to_le_bytes()); }
        data.extend(d.nonce.to_le_bytes());
        for v in [self.rent(208), d.max_loss] { data.extend(v.to_le_bytes()); }
        wrapper_ix(data, vec![ws(user), w(p.key), r(p.market), w(p.deposit_escrow), w(p.request(user, d.nonce)), w(quote_of(d.user)), r(self.shares(p, d.user)), r(self.share_mint(p)),
            r(quote()), r(TOKEN), r(SYSTEM)])
    }
    fn ix_request_redeem(&self, p: &Pool, q: &Redemption) -> Instruction {
        let user = at(q.user);
        let mut data = vec![16u8];
        for v in [q.shares, q.min_out] { data.extend(v.to_le_bytes()); }
        data.push(q.flags);
        data.extend(q.nonce.to_le_bytes());
        for v in [q.max_forfeit, self.rent(208)] { data.extend(v.to_le_bytes()); }
        wrapper_ix(data, vec![ws(user), w(p.key), r(p.market), w(p.share_escrow), w(p.request(user, q.nonce)), w(self.shares(p, q.user)), r(quote_of(q.user)), r(self.share_mint(p)),
            r(TOKEN), r(SYSTEM)])
    }
    fn ix_execute(&self, p: &Pool, request: Address) -> Instruction {
        let d = self.data(request);
        let mut accounts = vec![ws(keeper().pubkey())];
        accounts.extend(self.block(p));
        accounts.extend([w(request), w(key_at(&d, req::USER)), w(key_at(&d, req::QUOTE)), w(key_at(&d, req::SHARE)), w(p.deposit_escrow), w(p.share_escrow)]);
        wrapper_ix(vec![21], accounts)
    }
    /// The same with `user` as the one who executes, who has to sign.
    fn ix_execute_by(&self, p: &Pool, user: &str, request: Address) -> Instruction {
        let mut ix = self.ix_execute(p, request);
        ix.accounts[0].pubkey = at(user);
        ix
    }
    fn ix_cancel(&self, p: &Pool, caller: Address, request: Address) -> Instruction {
        let d = self.data(request);
        let (escrow, recorded, mint) = if d[req::KIND] == 0 { (p.deposit_escrow, key_at(&d, req::QUOTE), quote()) } else { (p.share_escrow, key_at(&d, req::SHARE), self.share_mint(p)) };
        wrapper_ix(vec![22], vec![rs(caller), w(p.key), r(p.market), r(p.price()), w(request), w(key_at(&d, req::USER)), w(escrow), w(recorded), r(mint), r(TOKEN)])
    }
    fn ix_collect_request(&self, p: &Pool, user: &str, request: Address) -> Instruction {
        let shares = self.shares(p, user);
        wrapper_ix(vec![23], vec![ws(at(user)), w(p.key), w(request), w(p.deposit_escrow), w(p.share_escrow), w(quote_of(user)), w(shares), r(quote()), r(self.share_mint(p)), r(TOKEN)])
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
    /// Whose request it is.
    fn user_of(&self, request: Address) -> &'static str {
        let user = key_at(&self.data(request), req::USER);
        ["alice", "bob", "carol", "uma", "tom", "una", "sue", "ida", "vera", "mallory"].into_iter().find(|n| at(n) == user).expect("a known holder")
    }
    #[track_caller]
    fn executes(&mut self, p: &Pool, request: Address) -> Outcome {
        self.looks_again(p);
        // The keeper first; what it cannot fill as signed the holder ends.
        let ix = self.ix_execute(p, request);
        let tried = send(&mut self.clone(), &[], &[compute_limit(1_400_000), ix.clone()]);
        if !tried.matches(&Expect::Code("Wrapper", 1473)) { return self.ok("ExecuteLpRequest", ix, &[]); }
        let name = self.user_of(request);
        let ix = self.ix_execute_by(p, name, request);
        self.ok("ExecuteLpRequest", ix, &[&wallet(name)])
    }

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
        self.publish_round(p.site.mint, p.unit);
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
    /// Rounds until the mark is `price`, with nothing refreshed, in steps of at most a fifth.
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
        // every fill behind the check of its slot: an adding one needs it, a reducing one takes its look
        self.checked(p);
        for k in [p.portfolio, portfolio_of(user)] { self.refresh(p, k); }
        let trade = self.ix_trade(p, user, buys, only_reduces, quantity);
        self.must(&[compute_limit(1_400_000), trade], &[&wallet(user)]);
    }
    /// The matcher's `CheckMark`, which a fill that adds needs in its slot, and a reducing one after a recent look.
    fn ix_check(&self, p: &Pool) -> Instruction {
        Instruction { program_id: matcher_program(), data: vec![3], accounts: vec![w(p.matcher), r(p.portfolio), r(p.market), r(p.adapter), r(p.price())] }
    }
    /// Stands in for `CheckMark` where a test builds its own trades: the context gets this slot, the mark and a follower
    /// on it, and no price, clock or random sequence moves.
    fn mark_checked(&mut self, p: &Pool) {
        let mut account = self.sim.get_account(&p.matcher).expect("matcher context");
        account.data[32..40].copy_from_slice(&self.now().0.to_le_bytes());
        account.data[40..48].copy_from_slice(&self.mark(p).to_le_bytes());
        account.data[104..112].copy_from_slice(&self.mark(p).to_le_bytes());
        self.sim.set_constructed(p.matcher, account);
    }
    /// Sends the check ahead of an adding fill of this slot.
    fn checked(&mut self, p: &Pool) {
        let ixs = self.checks_mark(p);
        self.must(&ixs, &[]);
    }
    /// What goes before an adding fill: the price account looks in this slot (here: a round at the shown price if the
    /// last is older than half a minute, and the look's word), the Adapter records, the market cranks and the check.
    fn checks_mark(&mut self, p: &Pool) -> Vec<Instruction> {
        let (slot, now) = self.now();
        if now - self.u(p.price(), 93) as i64 > 30 {
            let shown = self.u(p.price(), 73);
            let round = Round { unit: p.unit, ..self.round(p.site.mint, p.unit, shown) };
            self.deliver(&round);
            self.publish_round(p.site.mint, p.unit);
        }
        let mut data = self.data(p.price());
        data[224..232].copy_from_slice(&(slot << 16).to_le_bytes());
        self.put_price(p.price(), data);
        // Core takes one price of a market per slot.
        let priced = self.u(p.market, 288) == slot;
        (!priced).then(|| [self.ix_record(p), self.ix_crank(p)]).into_iter().flatten().chain([self.ix_check(p)]).collect()
    }
    /// The largest quantity of one opening.
    fn capacity(&self, p: &Pool) -> u64 { self.u(p.matcher, 224) }

    /// Anyone starts the wind-down of a market whose price is old.
    fn wind_down(&mut self, p: &Pool) {
        let (slot, now) = self.now();
        self.clock(slot + STALE_SLOTS, now + generation_4_harness::seconds_of(STALE_SLOTS));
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
