// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! One dex with two markets from creation to close: the first priced by the adapter, the second by a key. Accounts
//! follow the account lists in upstream's `Percolator/Core/Audit/` and `Percolator/Oracles/Audit/`.

use solana_address::Address;
use solana_instruction::AccountMeta;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::expected;
use crate::lean;
use crate::record::{Recording, Snapshot};
use crate::world::{keypair, read, sign, write, World, ADAPTER, CORE, FEED_PROGRAM, MINT, NOW, SYSTEM, TOKEN};

pub const BASE_FEED: Address = Address::new_from_array([0x31; 32]);
pub const QUOTE_FEED: Address = Address::new_from_array([0x32; 32]);

pub struct Trader {
    pub key: Keypair,
    pub portfolio: Keypair,
    pub token: Address,
}

pub struct Scene {
    pub w: World,
    pub dex: Keypair,
    pub vault: Address,
    pub first: Keypair,
    pub second: Keypair,
    pub adapter: Keypair,
    pub authority: Address,
    pub oracle: Keypair,
    pub reward: Keypair,
    pub insurance: Keypair,
    pub buffer: Keypair,
    pub rent: Keypair,
    pub traders: Vec<Trader>,
    pub snapshots: Vec<Snapshot>,
}

impl Scene {
    fn new(profile: &str) -> Self {
        let w = World::new(profile);
        let dex = keypair(10);
        let tag = (lean::constant("core", "TAG_DEX_VAULT") as u32).to_le_bytes();
        let vault = Address::find_program_address(&[&tag, dex.pubkey().as_ref()], &CORE).0;
        let adapter = keypair(13);
        let tag = (lean::constant("adapter", "TAG_ORAC_AUTH") as u32).to_le_bytes();
        let authority = Address::find_program_address(&[&tag, adapter.pubkey().as_ref()], &ADAPTER).0;
        let traders = (20..26).map(|seed| Trader {
            key: keypair(seed), portfolio: keypair(seed + 20), token: Address::new_from_array([seed + 40; 32]),
        }).collect();
        Scene {
            w, dex, vault, first: keypair(11), second: keypair(12), adapter, authority, oracle: keypair(14),
            reward: keypair(1), insurance: keypair(2), buffer: keypair(3), rent: keypair(4), traders, snapshots: vec![],
        }
    }

    pub fn snapshot(&mut self, name: &'static str, record: &'static str, key: Address, at: usize,
        expected: std::collections::BTreeMap<String, String>) {
        let account = self.w.svm.get_account(&key).unwrap();
        if let Some(marker) = lean::marker(record) {
            assert_eq!(account.data[..4], marker.to_le_bytes(), "{name}: marker");
        }
        let fields = lean::fields(&account.data, at, record);
        assert_eq!(fields, expected, "{name}: every field of {record} as the program wrote it");
        self.snapshots.push(Snapshot { name, record, at, key, owner: account.owner, data: account.data, expected });
    }

    fn markets(&mut self) {
        let dex = self.dex.insecure_clone();
        let payer = self.w.payer.pubkey();
        let create = self.w.create(dex.pubkey(), lean::size("dex"), CORE);
        self.w.call_after(&[create], CORE, "initDex", vec![
            AccountMeta::new(dex.pubkey(), true), AccountMeta::new(payer, true), read(MINT), write(self.vault),
            read(TOKEN), read(SYSTEM),
        ], &[&dex]);
        let new_dex = expected::dex(self, 1);
        self.snapshot("dex", "dex", dex.pubkey(), 0, new_dex);
        assert_eq!(self.w.data(self.vault).len(), lean::size("tokenAccount"));
        self.snapshot("vault", "tokenAccount", self.vault, 0, expected::new_vault(self));
        self.snapshot("mint", "mint", MINT, 0, expected::mint());

        for (name, market, oracle) in [
            ("createFirstMarket", self.first.insecure_clone(), self.authority),
            ("createSecondMarket", self.second.insecure_clone(), self.oracle.pubkey()),
        ] {
            let create = self.w.create(market.pubkey(), lean::size("market"), CORE);
            self.w.call_after(&[create], CORE, name, vec![
                write(dex.pubkey()), AccountMeta::new(market.pubkey(), true), read(MINT), read(oracle),
            ], &[&market]);
        }
        let created = expected::created_market(self);
        self.snapshot("marketCreated", "market", self.first.pubkey(), 0, created);
    }

    /// A price account in the layout the adapter reads for `FEED_PYTH_V2`.
    fn feed(&mut self, at: Address, feed_id: Address, price: u64, age: i64) {
        let off = |name| lean::constant("price", name) as usize;
        let mut data = vec![0; 304];
        data[..8].copy_from_slice(&lean::constant("adapter", "DISC_PYTH_V2").to_le_bytes());
        data[off("verLevel")] = 1;
        data[off("feedId")..][..32].copy_from_slice(feed_id.as_ref());
        data[off("price")..][..8].copy_from_slice(&price.to_le_bytes());
        data[off("conf")..][..8].copy_from_slice(&(price / 100).to_le_bytes());
        data[off("expo")..][..4].copy_from_slice(&(-6i32).to_le_bytes());
        data[off("publishTime")..][..8].copy_from_slice(&(NOW - age).to_le_bytes());
        data[off("postedSlot")..][..8].copy_from_slice(&(self.w.slot - age as u64).to_le_bytes());
        self.w.put(at, FEED_PROGRAM, data);
    }

    fn prices(&mut self) {
        let adapter = self.adapter.insecure_clone();
        let market = self.first.pubkey();
        let base = lean::key_argument("adapterInit", "feedId");
        let quote = lean::key_argument("adapterInit", "quoteFeedId");
        self.feed(BASE_FEED, base, expected::FIRST_PRICE, 1);
        self.feed(QUOTE_FEED, quote, expected::QUOTE_PRICE, 2);
        let create = self.w.create(adapter.pubkey(), lean::size("adapter"), ADAPTER);
        self.w.call_after(&[create], ADAPTER, "adapterInit", vec![
            AccountMeta::new(adapter.pubkey(), true), read(self.authority), read(CORE), read(market), read(BASE_FEED),
            read(QUOTE_FEED),
        ], &[&adapter]);
        self.w.wait(1);
        for (name, feed) in [("recordBase", BASE_FEED), ("recordQuote", QUOTE_FEED)] {
            self.w.call_after(&[], ADAPTER, name, vec![write(adapter.pubkey()), read(feed)], &[]);
        }
        self.w.call_after(&[], ADAPTER, "crank", vec![
            read(adapter.pubkey()), write(market), read(self.authority), read(CORE),
        ], &[]);
        let priced = expected::priced_market(self);
        self.snapshot("marketPriced", "market", market, 0, priced);
        let record = expected::adapter(self);
        self.snapshot("adapterPriced", "adapter", adapter.pubkey(), 0, record);
        self.price("price0");
    }

    /// Op 4 on the second market.
    fn price(&mut self, name: &str) {
        let oracle = self.oracle.insecure_clone();
        self.w.call(name, vec![write(self.second.pubkey()), sign(oracle.pubkey())], &[&oracle]);
    }

    fn portfolios(&mut self) {
        for i in 0..self.traders.len() {
            let (portfolio, owner) = (self.traders[i].portfolio.insecure_clone(), self.traders[i].key.insecure_clone());
            let size = lean::constant("portfolio", "accountSize") as usize;
            let create = self.w.create(portfolio.pubkey(), size, CORE);
            self.w.call_after(&[create], CORE, "initPortfolio", vec![
                read(self.dex.pubkey()), AccountMeta::new(portfolio.pubkey(), true), sign(owner.pubkey()),
            ], &[&portfolio, &owner]);
            let token = self.traders[i].token;
            self.w.token_account(token, owner.pubkey(), 10_000_000_000);
        }
        for (i, name) in [(A, "depositLarge"), (B, "depositLarge"), (D, "depositLarge"), (C, "depositSmall"), (E, "depositSmall")] {
            let portfolio = self.traders[i].portfolio.pubkey();
            self.pay_in(name, portfolio, i);
        }
    }

    fn pay_in(&mut self, name: &str, goal: Address, payer: usize) {
        let owner = self.traders[payer].key.insecure_clone();
        let source = self.traders[payer].token;
        self.w.call(name, vec![
            read(self.dex.pubkey()), write(goal), sign(owner.pubkey()), write(source), read(MINT), write(self.vault),
            read(TOKEN),
        ], &[&owner]);
    }

    fn pay_out(&mut self, name: &str, market: Address, key: &Keypair) {
        let destination = self.traders[A].token;
        self.w.call(name, vec![
            read(self.dex.pubkey()), write(market), sign(key.pubkey()), write(destination), read(MINT), write(self.vault),
            read(TOKEN),
        ], &[key]);
    }

    fn trade(&mut self, name: &str, buyer: usize, seller: usize, markets: &[Address]) {
        let (a, b) = (&self.traders[buyer], &self.traders[seller]);
        let (buyer_key, seller_key) = (a.key.insecure_clone(), b.key.insecure_clone());
        let mut accounts = vec![
            read(self.dex.pubkey()), write(a.portfolio.pubkey()), write(b.portfolio.pubkey()),
            sign(buyer_key.pubkey()), sign(seller_key.pubkey()),
        ];
        accounts.extend(markets.iter().map(|m| write(*m)));
        self.w.call(name, accounts, &[&buyer_key, &seller_key]);
    }

    /// The markets in which a portfolio holds a position, in the order of their numbers.
    fn held(&self, trader: usize) -> Vec<Address> {
        let data = self.w.data(self.traders[trader].portfolio.pubkey());
        [self.first.pubkey(), self.second.pubkey()].into_iter().filter(|market| {
            places().any(|at| {
                lean::number(&data, at, "leg", "active") != 0
                    && data[at + lean::offset("leg", "market")..][..32] == *market.as_ref()
            })
        }).collect()
    }

    fn walk(&mut self, name: &str, trader: usize) {
        let mut accounts = vec![read(self.dex.pubkey()), write(self.traders[trader].portfolio.pubkey())];
        accounts.extend(self.held(trader).into_iter().map(write));
        self.w.call(name, accounts, &[]);
    }

    fn money(&mut self) {
        let (first, second) = (self.first.pubkey(), self.second.pubkey());
        self.trade("openFirst", A, B, &[first]);
        let open = expected::open_portfolio(self);
        let portfolio = self.traders[A].portfolio.pubkey();
        self.snapshot("portfolioOpen", "portfolio", portfolio, 0, open);
        let position = expected::open_position(self);
        self.snapshot("positionOpen", "leg", portfolio, lean::size("portfolio"), position);
        self.trade("openSecond", C, B, &[first, second]);
        self.trade("openSecond", E, B, &[first, second]);

        self.pay_in("depositInsurance", first, A);
        self.pay_in("depositBuffer", first, A);
        let (insurance, buffer, reward) =
            (self.insurance.insecure_clone(), self.buffer.insecure_clone(), self.reward.insecure_clone());
        self.pay_out("withdrawInsurance", first, &insurance);
        self.pay_out("withdrawBuffer", first, &buffer);
        self.pay_out("claimReward", first, &reward);

        let a = self.traders[A].key.insecure_clone();
        let (portfolio, destination) = (self.traders[A].portfolio.pubkey(), self.traders[A].token);
        self.w.call("withdrawCollateral", vec![
            read(self.dex.pubkey()), write(portfolio), sign(a.pubkey()), write(destination), read(MINT),
            write(self.vault), read(TOKEN), read(first),
        ], &[&a]);
        self.walk("refresh", A);
        self.w.call("setMatcher", vec![write(portfolio), sign(a.pubkey()), read(FEED_PROGRAM)], &[&a]);
    }

    /// The price of the second market falls by the largest step each time.
    fn fall_to(&mut self, steps: std::ops::RangeInclusive<u32>) {
        for step in steps {
            self.w.wait(2);
            self.price(&format!("price{step}"));
        }
    }

    /// The two small longs fall below maintenance, one is taken over, and later the other cannot pay its loss.
    fn fall(&mut self) {
        self.fall_to(1..=6);
        // Op 15 takes over only from a portfolio that is up to date.
        self.walk("refresh", E);
        let taker = self.traders[D].key.insecure_clone();
        let second = self.second.pubkey();
        self.w.call("takeover", vec![
            read(self.dex.pubkey()), write(self.traders[E].portfolio.pubkey()),
            write(self.traders[D].portfolio.pubkey()), sign(taker.pubkey()), write(second),
        ], &[&taker]);
        self.fall_to(7..=12);
        self.walk("liquidate", C);
    }

    fn end(&mut self) {
        let second = self.second.pubkey();
        let empty = self.traders[F].portfolio.pubkey();
        let owner = self.traders[F].key.insecure_clone();
        self.w.call("closePortfolio", vec![write(empty), AccountMeta::new(owner.pubkey(), true)], &[&owner]);

        self.w.wait(lean::argument("createSecondMarket", "maxStaleness") + 1);
        // The loss that nobody could pay has already wound the second market down. Op 14 winds down a market whose
        // price is too old, as the first one now is.
        assert_eq!(self.status(second), lean::constant("core", "STATUS_WINDDOWN"));
        let first = self.first.pubkey();
        self.w.call("startWindDown", vec![write(first)], &[]);
        assert_eq!(self.status(first), lean::constant("core", "STATUS_WINDDOWN"));
        for i in [A, B, C, D, E] {
            if self.held(i).contains(&second) {
                self.walk("refresh", i);
            }
        }
        for i in [A, B, C, D, E] {
            if self.held(i).contains(&second) {
                let portfolio = self.traders[i].portfolio.pubkey();
                self.w.call("clearPosition", vec![write(second), write(portfolio)], &[]);
            }
        }
        self.w.call("resolve", vec![write(second)], &[]);
        self.w.call("claimResolved", vec![write(second), write(self.traders[B].portfolio.pubkey())], &[]);
        let reward = self.reward.insecure_clone();
        self.pay_out("claimReward", second, &reward);
        self.w.call("closeMarket", vec![write(second), write(self.rent.pubkey())], &[]);
    }

    fn status(&self, market: Address) -> u64 {
        lean::number(&self.w.data(market), 0, "market", "status")
    }

    fn keys(&self) -> Vec<(&'static str, Address)> {
        vec![
            ("core", CORE), ("adapterProgram", ADAPTER), ("feedProgram", FEED_PROGRAM), ("mint", MINT),
            ("dex", self.dex.pubkey()), ("vault", self.vault), ("payer", self.w.payer.pubkey()),
            ("firstMarket", self.first.pubkey()), ("secondMarket", self.second.pubkey()),
            ("adapter", self.adapter.pubkey()), ("oracleAuthority", self.authority), ("oracle", self.oracle.pubkey()),
            ("baseFeed", BASE_FEED), ("quoteFeed", QUOTE_FEED), ("reward", self.reward.pubkey()),
            ("insurance", self.insurance.pubkey()), ("buffer", self.buffer.pubkey()), ("rent", self.rent.pubkey()),
            ("ownerA", self.traders[A].key.pubkey()), ("portfolioA", self.traders[A].portfolio.pubkey()),
            ("tokenA", self.traders[A].token), ("ownerB", self.traders[B].key.pubkey()),
            ("portfolioB", self.traders[B].portfolio.pubkey()), ("ownerC", self.traders[C].key.pubkey()),
            ("portfolioC", self.traders[C].portfolio.pubkey()), ("tokenC", self.traders[C].token),
            ("ownerD", self.traders[D].key.pubkey()), ("portfolioD", self.traders[D].portfolio.pubkey()),
            ("portfolioE", self.traders[E].portfolio.pubkey()), ("ownerF", self.traders[F].key.pubkey()),
            ("portfolioF", self.traders[F].portfolio.pubkey()), ("tokenB", self.traders[B].token),
        ]
    }
}

pub const A: usize = 0;
pub const B: usize = 1;
pub const C: usize = 2;
pub const D: usize = 3;
pub const E: usize = 4;
pub const F: usize = 5;

/// Where the places for positions start in a portfolio.
pub fn places() -> impl Iterator<Item = usize> {
    (0..lean::constant("core", "MAX_LEGS") as usize).map(|j| lean::size("portfolio") + j * lean::size("leg"))
}

pub fn run(profile: &str) -> Recording {
    let mut scene = Scene::new(profile);
    let named = [("reward", &scene.reward), ("insurance", &scene.insurance), ("buffer", &scene.buffer)];
    for (name, key) in named {
        let field = match name { "reward" => "rewardRecipient", "insurance" => "insuranceAuth", _ => "bufferAuth" };
        assert_eq!(lean::key_argument("createFirstMarket", field), key.pubkey(), "client/fixtures/keys.json: {name}");
    }
    assert_eq!(lean::key_argument("createFirstMarket", "rentTo"), scene.rent.pubkey(), "keys.json: rent");
    scene.markets();
    scene.prices();
    scene.portfolios();
    scene.money();
    scene.fall();
    scene.end();
    let keys = scene.keys();
    Recording { keys, calls: scene.w.calls, snapshots: scene.snapshots }
}
