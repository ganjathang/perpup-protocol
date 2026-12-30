// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A market on a price that the price program makes itself: it opens the price account from a pool, every price is a
// look of it, and the matcher's check is its own instruction. Nothing here writes a price or a matcher context. Raydium
// is not run: a swap moves the two vaults by its constant product and fee.

/// The accounts of the pool behind a price account.
#[derive(Clone, Copy)]
struct RealPool { pool: Address, coin_vault: Address, pc_vault: Address, lp_mint: Address, price: Address }

const RAYDIUM: Address = Address::from_str_const("675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8");
const USDC_MINT: Address = Address::from_str_const("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
/// A million coins against five million USDC: ten coins are 50 USDC, the price of the written records.
const COIN_RESERVE: u64 = 1_000_000_000_000;
const PC_RESERVE: u64 = 5_000_000_000_000;

fn measured_real(label: &str, out: &Outcome) {
    assert!(out.accepted, "{label}: {} from {}", out.error, out.program);
    println!("[real] {label}: {} CU, {} bytes", out.cu, out.bytes);
    assert!(out.bytes <= 1_232, "{label}: {} bytes", out.bytes);
}

/// The seconds from a look to the next that is a sample: 7, or longer where 16 slots take that long.
fn between_looks() -> i64 { 7.max(generation_4_harness::seconds_of(16) + 1) }

impl World {
    fn put_input(&mut self, at: Address, owner: Address, data: Vec<u8>) {
        self.sim.set_constructed(at, Account { lamports: self.rent(data.len()), data, owner, executable: false, rent_epoch: 0 });
    }
    fn reserves(&mut self, rp: &RealPool) -> (u64, u64) { (u64_at(&self.data(rp.coin_vault), 64), u64_at(&self.data(rp.pc_vault), 64)) }
    fn set_vaults(&mut self, rp: &RealPool, mint: Address, coin: u64, pc: u64) {
        self.put_input(rp.coin_vault, TOKEN, token_bytes(mint, RAYDIUM, coin));
        self.put_input(rp.pc_vault, TOKEN, token_bytes(USDC_MINT, RAYDIUM, pc));
    }
    /// Somebody sells coins into the pool until its price is `bps` lower: the constant product, less Raydium's fee.
    fn dump(&mut self, rp: &RealPool, mint: Address, bps: u64) {
        let (coin, pc) = self.reserves(rp);
        let paid = ((coin as f64) * (1.0 / (1.0 - bps as f64 / 10_000.0).sqrt() - 1.0)) as u64;
        let net = u128::from(paid) * 9_975 / 10_000;
        let out = u64::try_from(u128::from(pc) * net / (u128::from(coin) + net)).unwrap();
        self.set_vaults(rp, mint, coin + paid, pc - out);
    }
    /// The pool's price for ten coins, in USDC millionths.
    fn spot(&mut self, rp: &RealPool) -> u64 {
        let (coin, pc) = self.reserves(rp);
        u64::try_from(u128::from(pc) * 10_000_000 / u128::from(coin)).unwrap()
    }
    /// The pool of `mint` against USDC, and the price account that the price program opens on it: the first look.
    fn open_real_price(&mut self, mint: Address) -> RealPool {
        let named = |what: &str| Address::new_from_array(sha(&[b"real pool", mint.as_ref(), what.as_bytes()]));
        let account = wallet("real price account");
        let rp = RealPool { pool: named("pool"), coin_vault: named("coins"), pc_vault: named("usdc"), lp_mint: named("lp"), price: account.pubkey() };
        self.put_input(USDC_MINT, TOKEN, mint_bytes(rp.pool, u64::MAX));
        let mut pool = vec![0u8; 752];
        let decimals = u64::from(self.data(mint)[44]);
        for (at, value) in [(0, 6), (32, decimals), (40, 6), (720, 1_000_000)] { pool[at..at + 8].copy_from_slice(&u64::to_le_bytes(value)); }
        for (at, key) in [(336, rp.coin_vault), (368, rp.pc_vault), (400, mint), (432, USDC_MINT), (464, rp.lp_mint)] {
            pool[at..at + 32].copy_from_slice(key.as_ref());
        }
        self.put_input(rp.pool, RAYDIUM, pool);
        self.put_input(rp.lp_mint, TOKEN, mint_bytes(rp.pool, 1_000_000));
        self.set_vaults(&rp, mint, COIN_RESERVE, PC_RESERVE);
        // `Init` in unit 1 with the compiled parameters
        let mut data = vec![0u8, 1, 0, 0, 0, 0, 0, 0];
        for value in PRICE_TIMING.iter().chain(&PRICE_COUNTS) { data.extend(value.to_le_bytes()); }
        let accounts = vec![ws(rp.price), r(rp.pool), r(rp.coin_vault), r(rp.pc_vault), r(rp.lp_mint), r(feed()), r(mint)];
        let create = self.create_account(rp.price, PRICE_SIZE, feed());
        self.must(&[create, Instruction { program_id: feed(), data, accounts }], &[&account]);
        OPENED.with_borrow_mut(|opened| { opened.retain(|(m, u, _)| (*m, *u) != (mint, 1)); opened.push((mint, 1, rp.price)) });
        rp
    }
    /// The price program's `Refresh`, which anyone sends. Its fifth place is shared by the pools and filled by the program.
    fn ix_look(&self, rp: &RealPool) -> Instruction {
        Instruction { program_id: feed(), data: vec![2], accounts: vec![w(rp.price), r(rp.pool), r(rp.coin_vault), r(rp.pc_vault), r(rp.lp_mint), r(feed())] }
    }
    /// `count` looks, each a full interval after the one before.
    #[track_caller]
    fn looks(&mut self, rp: &RealPool, count: u32) {
        for _ in 0..count {
            self.pass(between_looks());
            let look = self.ix_look(rp);
            self.must(&[look], &[]);
        }
    }
    /// The Wrapper's `RefreshIfStale`: the market at the recorded price of this slot.
    fn ix_bring(&self, p: &Pool) -> Instruction {
        wrapper_ix(vec![25], vec![w(p.market), r(core()), r(p.adapter), r(adapter_program()), r(p.oracle)])
    }
    /// A look, the record and the crank: a market at a current price.
    fn current(&self, p: &Pool, rp: &RealPool) -> [Instruction; 3] { [self.ix_look(rp), self.ix_record(p), self.ix_bring(p)] }
    /// A market whose price account is the program's from the first look on: opened while the curve sells, seeded by
    /// its own looks, then reserved and graduated.
    fn real_graduated() -> (Self, Pool, RealPool) {
        // the offer names the price account, which the price program opens later
        let (coin, account) = (named("mint A"), wallet("real price account").pubkey());
        OPENED.with_borrow_mut(|opened| { opened.retain(|(m, u, _)| (*m, *u) != (coin, 1)); opened.push((coin, 1, account)) });
        let mut world = Self::with_head(&[]);
        let site = site_a();
        world.run(|w| step_open_at(w, &site));
        world.run(|w| step_buy(w, &site, "alice", 10_000_000));
        let rp = world.open_real_price(site.mint);
        // nInit is 90 spaced samples
        world.looks(&rp, 95);
        assert_eq!(world.u(rp.price, 73), 50_000_000, "the program published");
        world.complete(&site);
        let reserve = world.ix_reserve(&site, 7);
        world.must(&[reserve], &[]);
        world.pass(1);
        let g = world.graduation();
        let out = send(&mut world, &[], &g.ixs());
        measured_real("market start on a pool price", &out);
        (world, g.pool, rp)
    }
    /// One fill in one transaction with what goes ahead of it: the look, record and crank, the matcher's check where
    /// the fill adds to the pool, and Core's refresh of the portfolios that hold a position.
    fn real_fill(&mut self, p: &Pool, rp: &RealPool, user: &str, buys: bool, quantity: u64, adds: bool) -> Outcome {
        self.pass(1);
        let mut ixs = vec![compute_limit(1_400_000)];
        ixs.extend(self.current(p, rp));
        if adds { ixs.push(self.ix_check(p)); }
        for k in [p.portfolio, portfolio_of(user)] {
            if self.position(p, k).is_some() { ixs.push(self.ix_refresh(p, k)); }
        }
        ixs.push(self.ix_trade(p, user, buys, false, quantity));
        send(self, &[&wallet(user)], &ixs)
    }
}
