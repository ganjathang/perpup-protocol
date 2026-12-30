// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A market on a price that the price program makes itself: it opens the price account from a pool, every price is a
// look of it, and the matcher's check is its own instruction. Nothing here writes a price or a matcher context. Raydium
// is not run: a swap moves the two vaults by its constant product and fee.

/// The accounts of the pool behind a price account, and those of the second pool where the first one is against wSOL.
#[derive(Clone, Copy)]
struct RealPool { pool: Address, coin_vault: Address, pc_vault: Address, lp_mint: Address, price: Address, hop: Option<[Address; 4]> }

const RAYDIUM: Address = Address::from_str_const("675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8");
const USDC_MINT: Address = Address::from_str_const("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
/// A million coins against five million USDC: ten coins are 50 USDC, the price of the written records.
const COIN_RESERVE: u64 = 1_000_000_000_000;
const PC_RESERVE: u64 = 5_000_000_000_000;
const WSOL_MINT: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
/// Worth as much where wSOL is at 100 USDC.
const SOL_RESERVE: u64 = 50_000_000_000_000;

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
    /// A pool of `coin` against `pc`, each a mint with its decimals and the balance of its vault.
    fn open_real_pool(&mut self, name: &str, coin: (Address, u64, u64), pc: (Address, u64, u64)) -> [Address; 4] {
        let named = |what: &str| Address::new_from_array(sha(&[name.as_bytes(), coin.0.as_ref(), what.as_bytes()]));
        let [mut at, coin_vault, pc_vault, lp_mint] = ["pool", "coins", "usdc", "lp"].map(named);
        // the price program takes a listed wSOL / USDC pool as the second pool: here the one of AMM v4
        if name == "real hop" { at = "58oQChx4yWmvKdwLLZzBi4ChoCc2fqCUWBkwMihLYQo2".parse().unwrap(); }
        let mut pool = vec![0u8; 752];
        for (at, value) in [(0, 6), (32, coin.1), (40, pc.1), (720, 1_000_000)] { pool[at..at + 8].copy_from_slice(&u64::to_le_bytes(value)); }
        for (at, key) in [(336, coin_vault), (368, pc_vault), (400, coin.0), (432, pc.0), (464, lp_mint)] {
            pool[at..at + 32].copy_from_slice(key.as_ref());
        }
        self.put_input(at, RAYDIUM, pool);
        self.put_input(lp_mint, TOKEN, mint_bytes(at, 1_000_000));
        self.put_input(coin_vault, TOKEN, token_bytes(coin.0, RAYDIUM, coin.2));
        self.put_input(pc_vault, TOKEN, token_bytes(pc.0, RAYDIUM, pc.2));
        [at, coin_vault, pc_vault, lp_mint]
    }
    /// The pool of `mint` against USDC, or against wSOL and a second one of wSOL against USDC, and the price account that
    /// the price program opens on them: the first look.
    fn open_real_price(&mut self, mint: Address, two: bool) -> RealPool {
        let account = wallet("real price account");
        let coins = (mint, u64::from(self.data(mint)[44]), COIN_RESERVE);
        let first = self.open_real_pool("real pool", coins, if two { (WSOL_MINT, 9, SOL_RESERVE) } else { (USDC_MINT, 6, PC_RESERVE) });
        self.put_input(USDC_MINT, TOKEN, mint_bytes(first[0], u64::MAX));
        let hop = two.then(|| self.open_real_pool("real hop", (WSOL_MINT, 9, 2 * SOL_RESERVE), (USDC_MINT, 6, 2 * PC_RESERVE)));
        let [pool, coin_vault, pc_vault, lp_mint] = first;
        let rp = RealPool { pool, coin_vault, pc_vault, lp_mint, price: account.pubkey(), hop };
        // `Init` or `InitHop` in unit 1 with the compiled parameters
        let mut data = vec![u8::from(two), 1, 0, 0, 0, 0, 0, 0];
        for value in PRICE_TIMING.iter().chain(&PRICE_COUNTS) { data.extend(value.to_le_bytes()); }
        let mut accounts = vec![ws(rp.price), r(rp.pool), r(rp.coin_vault), r(rp.pc_vault), r(rp.lp_mint)];
        accounts.extend(hop.into_iter().flatten().map(r));
        accounts.extend([r(feed()), r(mint)]);
        let create = self.create_account(rp.price, PRICE_SIZE, feed());
        self.must(&[create, Instruction { program_id: feed(), data, accounts }], &[&account]);
        OPENED.with_borrow_mut(|opened| { opened.retain(|(m, u, _)| (*m, *u) != (mint, 1)); opened.push((mint, 1, rp.price)) });
        rp
    }
    /// The price program's `Refresh`, or its `RefreshHop` for two pools, which anyone sends. The last place is shared by
    /// the pools and filled by the program.
    fn ix_look(&self, rp: &RealPool) -> Instruction {
        let mut accounts = vec![w(rp.price), r(rp.pool), r(rp.coin_vault), r(rp.pc_vault), r(rp.lp_mint)];
        accounts.extend(rp.hop.into_iter().flatten().map(r));
        accounts.push(r(feed()));
        Instruction { program_id: feed(), data: vec![if rp.hop.is_some() { 3 } else { 2 }], accounts }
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
    fn real_graduated() -> (Self, Pool, RealPool) { Self::real_graduated_on(false) }
    fn real_graduated_on(two: bool) -> (Self, Pool, RealPool) {
        // the offer names the price account, which the price program starts before the curve opens
        let (coin, account) = (named("mint A"), wallet("real price account").pubkey());
        OPENED.with_borrow_mut(|opened| { opened.retain(|(m, u, _)| (*m, *u) != (coin, 1)); opened.push((coin, 1, account)) });
        let mut world = Self::with_head(&[]);
        let site = site_a();
        let rp = world.open_real_price(site.mint, two);
        world.run(|w| step_open_at(w, &site));
        world.run(|w| step_buy(w, &site, "alice", 10_000_000));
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
