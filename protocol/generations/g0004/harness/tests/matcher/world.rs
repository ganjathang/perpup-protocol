// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! One dex of the pinned Core with one market, a pool whose matcher is the program under test, and traders.
//! Money and contracts are in millionths; a mark of 1.000000 makes a basis point 100 price ticks.

use generation_4_harness::{pinned_elf, runtime, TRADING_FEE_BPS};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
use solana_signer::Signer;
use solana_transaction::Transaction;

use crate::compiled;
use crate::lean;
use crate::wallet::profile;

pub const ONE: u64 = 1_000_000;
pub const MARK: u64 = ONE;
pub const MAX_MOVE_BPS: u64 = 75;
pub const STALENESS: u64 = 50;
pub const CORE: Address = Address::new_from_array([0xC0; 32]);
pub const MATCHER: Address = Address::new_from_array([0x3A; 32]);
/// Another program that passes a request on to the matcher.
pub const FORWARD: Address = Address::new_from_array([0xF0; 32]);
const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
pub const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const INSTRUCTIONS: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
pub const MINT: Address = Address::new_from_array([0x30; 32]);

// Accounts: the matcher, the request, the matcher's context, the maker's portfolio, the instructions sysvar.
solana_program_runtime::declare_process_instruction!(Forward, 100, |invoke_context| {
    let (program_id, accounts, data) = {
        let tc = &invoke_context.transaction_context;
        let ic = tc.get_current_instruction_context()?;
        let program_id = *ic.get_key_of_instruction_account(0)?;
        let data = ic.try_borrow_instruction_account(1)?.get_data().to_vec();
        let mut accounts = vec![];
        for i in 2..ic.get_number_of_instruction_accounts() {
            accounts.push(AccountMeta {
                pubkey: *ic.get_key_of_instruction_account(i)?,
                is_signer: ic.is_instruction_account_signer(i)?,
                is_writable: ic.is_instruction_account_writable(i)?,
            });
        }
        (program_id, accounts, data)
    };
    invoke_context.native_invoke_signed(Instruction { program_id, accounts, data }, &[])
});

pub fn simulator(profile: &str) -> LiteSVM {
    let mut svm = runtime(profile);
    svm.add_program(CORE, &pinned_elf("PERPUP_CORE_ELF")).unwrap();
    let path = std::env::var("PERPUP_MATCHER_ELF").unwrap_or_else(|_| panic!("PERPUP_MATCHER_ELF names no program"));
    svm.add_program(MATCHER, &std::fs::read(path).unwrap()).unwrap();
    let wallet = std::env::var("PERPUP_WALLET_ELF").unwrap_or_else(|_| panic!("PERPUP_WALLET_ELF names no program"));
    svm.add_program(compiled::WALLET, &std::fs::read(wallet).unwrap()).unwrap();
    svm.add_builtin(FORWARD, Forward::register);
    svm
}

pub fn put(svm: &mut LiteSVM, at: Address, owner: Address, data: Vec<u8>) {
    let lamports = svm.minimum_balance_for_rent_exemption(data.len());
    svm.set_account(at, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

/// The settings of `Init` after the pool's portfolio and market number.
#[derive(Clone, Copy)]
pub struct Settings {
    pub depth: u64,
    pub half_spread: u64,
    pub skew: u64,
    pub slope: u64,
    pub max_oi: u64,
    pub base_capacity: u64,
    /// Of the market, in basis points; the matcher is not told it.
    pub trading_fee: u64,
}

/// The working values of the client, for a pool that starts with a capacity of 100 contracts.
pub const WORKING: Settings = Settings {
    depth: u64::MAX,
    half_spread: 30,
    skew: 3,
    slope: 800,
    max_oi: 200 * ONE,
    base_capacity: 100 * ONE,
    trading_fee: TRADING_FEE_BPS,
};

/// The same in a market with the lowest trading fee. A pool pays the fee on what it opens and gets its part of the fees back
/// with a settlement, which this world does not have. So a test that names the prices of several fills in a row, for
/// money that hardly changes between them, uses this fee. What the matcher answers depends on the money and not on the fee.
pub const LOWEST_FEE: Settings = Settings { trading_fee: 10, ..WORKING };

pub fn init_data(portfolio: Address, market_id: u64, s: Settings) -> Vec<u8> {
    let mut data = vec![0; 8];
    data.extend_from_slice(portfolio.as_ref());
    for number in [market_id, s.depth, s.half_spread, s.skew, s.slope, s.max_oi, s.base_capacity] {
        data.extend_from_slice(&number.to_le_bytes());
    }
    // the market's Adapter, which only `CheckMark` reads; this world has none
    data.extend_from_slice(&[0; 32]);
    data
}

#[derive(Clone, Copy)]
pub struct Ask {
    pub buys: bool,
    pub units: u64,
    pub only_reduces: bool,
    /// The taker's price limit; any price where none is named.
    pub limit: Option<u64>,
}

pub fn buy(units: u64) -> Ask {
    Ask { buys: true, units, only_reduces: false, limit: None }
}

pub fn sell(units: u64) -> Ask {
    Ask { buys: false, units, only_reduces: false, limit: None }
}

impl Ask {
    /// The same, with Core holding the taker to a fill that only reduces.
    pub fn closing(self) -> Self {
        Ask { only_reduces: true, ..self }
    }

    pub fn limited(self, limit: u64) -> Self {
        Ask { limit: Some(limit), ..self }
    }
}

pub struct Owner {
    pub key: Keypair,
    pub portfolio: Address,
    pub token: Address,
}

pub struct World {
    pub svm: LiteSVM,
    pub payer: Keypair,
    admin: Keypair,
    pub dex: Address,
    vault: Address,
    pub markets: Vec<Address>,
    pub context: Address,
    pub pool: Owner,
    pub slot: u64,
    /// The log of the last transaction.
    pub logs: Vec<String>,
    /// The serialized bytes of the last transaction.
    pub size: usize,
    first_price: u64,
    trading_fee: u64,
}

/// Compute, call depth and serialized bytes of one transaction, and the wallet program's own compute if it was in it.
#[derive(Debug, Clone, Copy)]
pub struct Cost {
    pub units: u64,
    pub depth: u32,
    pub size: usize,
    pub own: Option<u64>,
}

/// Upper bounds of what the wallet adds: bytes, its own compute and the whole transaction's.
const MOST_BYTES: usize = 70;
const MOST_OWN_UNITS: u64 = 2_500;
const MOST_UNITS: u64 = 2_500;

/// The same trade by a plain key and by the compiled wallet: one level more of calls, and both within a packet. Prints
/// the numbers and holds them to upper bounds.
#[track_caller]
pub fn beside(label: &str, key: Cost, wallet: Cost) {
    let own = wallet.own.expect("the wallet's share");
    println!("[cost] {label} | CU {} and {} (+{}, wallet's own {own}) | depth {} and {} | bytes {} and {} (+{})",
        key.units, wallet.units, wallet.units as i64 - key.units as i64, key.depth, wallet.depth, key.size, wallet.size,
        wallet.size as i64 - key.size as i64);
    assert_eq!((wallet.depth, key.own), (key.depth + 1, None), "{label}: depth");
    assert!(wallet.size <= compiled::PACKET && wallet.size <= key.size + MOST_BYTES, "{label}: {} bytes", wallet.size);
    assert!(own <= MOST_OWN_UNITS && wallet.units <= key.units + MOST_UNITS, "{label}: compute");
}

/// The price and quantity of a quote.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Quote {
    pub price: u64,
    pub qty: u64,
}

pub fn word(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(data[at..at + 8].try_into().unwrap())
}

impl World {
    /// A market at a mark of 1 with the trading fee of `settings`, and a pool of `money` with these settings.
    pub fn new(money: u64, settings: Settings) -> Self {
        Self::at(MARK, money, settings)
    }

    /// The same, with `mark` as the market's first price. Both run under the profile that `HARNESS_PROFILE` names.
    pub fn at(mark: u64, money: u64, settings: Settings) -> Self {
        Self::under(&profile(), mark, money, settings)
    }

    /// The same under a runtime profile.
    pub fn under(profile: &str, mark: u64, money: u64, settings: Settings) -> Self {
        let mut svm = simulator(profile);
        let payer = Keypair::new();
        let admin = Keypair::new();
        svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        let mut mint = vec![0; lean::size("mint")];
        mint[0] = 1;
        mint[4..36].copy_from_slice(admin.pubkey().as_ref());
        mint[lean::offset("mint", "supply")..][..8].copy_from_slice(&u64::MAX.to_le_bytes());
        mint[lean::offset("mint", "decimals")] = 6;
        mint[lean::offset("mint", "initialized")] = 1;
        put(&mut svm, MINT, TOKEN, mint);
        let dex = Keypair::new();
        let tag = (lean::constant("core", "TAG_DEX_VAULT") as u32).to_le_bytes();
        let vault = Address::find_program_address(&[&tag, dex.pubkey().as_ref()], &CORE).0;
        let pool = Owner { key: Keypair::new(), portfolio: Address::default(), token: Address::default() };
        let mut w = World {
            svm, payer, admin, dex: dex.pubkey(), vault, markets: vec![], context: Address::default(), pool, slot: 0,
            logs: vec![], size: 0,
            first_price: mark,
            trading_fee: settings.trading_fee,
        };
        w.wait(100);
        let create = w.create(dex.pubkey(), lean::size("dex"), CORE);
        let init = w.core(vec![0, 0], vec![
            AccountMeta::new(w.dex, true), AccountMeta::new(w.payer.pubkey(), true),
            AccountMeta::new_readonly(MINT, false), AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN, false), AccountMeta::new_readonly(SYSTEM, false),
        ]);
        w.send(&[create, init], &[&dex]).unwrap();
        w.market();
        w.pool = w.owner(money);
        w.context = w.matcher_account(settings, w.pool.portfolio, w.number(0));
        let set = w.core(vec![22], vec![
            AccountMeta::new(w.pool.portfolio, false), AccountMeta::new_readonly(w.pool.key.pubkey(), true),
            AccountMeta::new_readonly(w.context, false),
        ]);
        let key = w.pool.key.insecure_clone();
        w.send(&[set], &[&key]).unwrap();
        w
    }

    pub fn create(&self, new: Address, size: usize, owner: Address) -> Instruction {
        let lamports = self.svm.minimum_balance_for_rent_exemption(size);
        let data = [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &(size as u64).to_le_bytes(), owner.as_ref()].concat();
        Instruction::new_with_bytes(SYSTEM, &data,
            vec![AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(new, true)])
    }

    /// A new account of the matcher, set up with `Init`.
    pub fn matcher_account(&mut self, settings: Settings, portfolio: Address, market_id: u64) -> Address {
        let context = Keypair::new();
        let create = self.create(context.pubkey(), 232, MATCHER);
        let init = Instruction { program_id: MATCHER, accounts: vec![AccountMeta::new(context.pubkey(), true)],
            data: init_data(portfolio, market_id, settings) };
        self.send(&[create, init], &[&context]).unwrap();
        context.pubkey()
    }

    pub fn core(&self, data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
        Instruction { program_id: CORE, accounts, data }
    }

    /// One transaction. The error names the instruction that failed.
    pub fn send(&mut self, instructions: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        self.check_marks(instructions);
        self.svm.expire_blockhash();
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let message = Message::new(instructions, Some(&self.payer.pubkey()));
        let transaction = Transaction::new(&all, message, self.svm.latest_blockhash());
        self.size = wincode::serialize(&transaction).unwrap().len();
        match self.svm.send_transaction(transaction) {
            Ok(meta) => {
                self.logs = meta.logs;
                Ok(meta.compute_units_consumed)
            }
            Err(e) => {
                self.logs = e.meta.logs;
                Err(format!("{:?}", e.err))
            }
        }
    }

    /// Stands in for `CheckMark` of this slot, which `marked.rs` of the LP suite runs for real: a world without a price
    /// account. Every matcher context that an instruction names gets the mark of the market it names.
    fn check_marks(&mut self, instructions: &[Instruction]) {
        for ix in instructions {
            let owned = |k: &Address, owner: Address, size: usize| {
                self.svm.get_account(k).filter(|a| a.owner == owner && a.data.len() == size && a.data[..4] != [0; 4])
            };
            let Some(mark) = ix.accounts.iter().find_map(|m| owned(&m.pubkey, CORE, 456)).map(|a| word(&a.data, 280)) else { continue };
            let contexts: Vec<(Address, Account)> = ix.accounts.iter().filter_map(|m| Some((m.pubkey, owned(&m.pubkey, MATCHER, 232)?))).collect();
            for (key, mut account) in contexts {
                account.data[32..40].copy_from_slice(&self.slot.to_le_bytes());
                account.data[40..48].copy_from_slice(&mark.to_le_bytes());
                self.svm.set_account(key, account).unwrap();
            }
        }
    }

    /// What the last transaction, which used `units` of compute, cost.
    pub fn cost(&self, units: u64) -> Cost {
        let depth = self.logs.iter().filter_map(|l| l.split_once(" invoke [")?.1.strip_suffix(']')?.parse().ok()).max();
        let consumed = |id: Address| {
            let name = format!("Program {id} consumed ");
            self.logs.iter().rev().find_map(|l| l.strip_prefix(&name)?.split(' ').next()?.parse::<u64>().ok())
        };
        // what the wallet used without the program that it called
        let own = consumed(compiled::WALLET).map(|all| all - consumed(CORE).expect("the wallet calls Core"));
        Cost { units, depth: depth.expect("an invocation"), size: self.size, own }
    }

    pub fn wait(&mut self, slots: u64) {
        self.slot += slots;
        self.svm.set_sysvar(&Clock { slot: self.slot, unix_timestamp: 1_760_000_000, ..Clock::default() });
    }

    /// A further market at the first price.
    pub fn market(&mut self) -> Address {
        let market = Keypair::new();
        let mut data = vec![2u8];
        // initial and maintenance margin, liquidation and trade fee, largest step and position, age limit,
        // smallest margin, funding, front limit
        for number in [3_334, 1_667, 50, self.trading_fee, MAX_MOVE_BPS, 10_000_000 * ONE, STALENESS, 1, 0, 5_000u64] {
            data.extend_from_slice(&number.to_le_bytes());
        }
        let admin = self.admin.pubkey();
        for key in [admin, admin, admin, admin] {
            data.extend_from_slice(key.as_ref());
        }
        let create = self.create(market.pubkey(), lean::size("market"), CORE);
        let init = self.core(data, vec![
            AccountMeta::new(self.dex, false), AccountMeta::new(market.pubkey(), true),
            AccountMeta::new_readonly(MINT, false), AccountMeta::new_readonly(admin, false),
        ]);
        self.send(&[create, init], &[&market]).unwrap();
        self.markets.push(market.pubkey());
        self.wait(1);
        self.price(market.pubkey(), self.first_price);
        market.pubkey()
    }

    pub fn price(&mut self, market: Address, price: u64) {
        let data = [&[4u8][..], &price.to_le_bytes()].concat();
        let admin = self.admin.insecure_clone();
        let ix = self.core(data, vec![AccountMeta::new(market, false), AccountMeta::new_readonly(admin.pubkey(), true)]);
        self.send(&[ix], &[&admin]).unwrap();
    }

    /// Steps the first market to `target`, one update every two slots.
    pub fn move_to(&mut self, target: u64) {
        loop {
            let old = self.mark();
            if old == target {
                return;
            }
            self.wait(2);
            let most = old * MAX_MOVE_BPS / 10_000;
            self.price(self.markets[0], target.clamp(old - most, old + most));
        }
    }

    pub fn of_market(&self, name: &str) -> u64 {
        lean::number(&self.data(self.markets[0]), 0, "market", name)
    }

    pub fn mark(&self) -> u64 {
        self.of_market("markPrice")
    }

    pub fn number(&self, market: usize) -> u64 {
        lean::number(&self.data(self.markets[market]), 0, "market", "marketId")
    }

    pub fn data(&self, account: Address) -> Vec<u8> {
        self.svm.get_account(&account).unwrap().data
    }

    pub fn owner(&mut self, money: u64) -> Owner {
        let key = Keypair::new();
        let portfolio = Keypair::new();
        self.svm.airdrop(&key.pubkey(), 1_000_000_000).unwrap();
        let token = Address::new_unique();
        let mut data = vec![0; lean::size("tokenAccount")];
        data[lean::offset("tokenAccount", "mint")..][..32].copy_from_slice(MINT.as_ref());
        data[lean::offset("tokenAccount", "owner")..][..32].copy_from_slice(key.pubkey().as_ref());
        data[lean::offset("tokenAccount", "amount")..][..8].copy_from_slice(&(1u64 << 50).to_le_bytes());
        data[lean::offset("tokenAccount", "state")] = 1;
        put(&mut self.svm, token, TOKEN, data);
        let size = lean::constant("portfolio", "accountSize") as usize;
        let create = self.create(portfolio.pubkey(), size, CORE);
        let init = self.core(vec![5], vec![
            AccountMeta::new_readonly(self.dex, false), AccountMeta::new(portfolio.pubkey(), true),
            AccountMeta::new_readonly(key.pubkey(), true),
        ]);
        self.send(&[create, init], &[&portfolio, &key]).unwrap();
        let owner = Owner { key, portfolio: portfolio.pubkey(), token };
        if money > 0 {
            self.deposit(&owner, money);
        }
        owner
    }

    pub fn token_accounts(&self, owner: &Owner) -> Vec<AccountMeta> {
        vec![
            AccountMeta::new_readonly(self.dex, false), AccountMeta::new(owner.portfolio, false),
            AccountMeta::new_readonly(owner.key.pubkey(), true), AccountMeta::new(owner.token, false),
            AccountMeta::new_readonly(MINT, false), AccountMeta::new(self.vault, false),
            AccountMeta::new_readonly(TOKEN, false),
        ]
    }

    pub fn deposit(&mut self, owner: &Owner, amount: u64) {
        let ix = self.core([&[6u8][..], &amount.to_le_bytes()].concat(), self.token_accounts(owner));
        let key = owner.key.insecure_clone();
        self.send(&[ix], &[&key]).unwrap();
    }

    pub fn withdraw(&mut self, owner: &Owner, amount: u64) {
        let mut accounts = self.token_accounts(owner);
        accounts.extend(self.held(owner.portfolio).into_iter().map(|m| AccountMeta::new_readonly(m, false)));
        let ix = self.core([&[7u8][..], &amount.to_le_bytes()].concat(), accounts);
        let key = owner.key.insecure_clone();
        self.send(&[ix], &[&key]).unwrap();
    }

    pub fn places(&self, portfolio: Address, market: Address) -> Option<Vec<u8>> {
        let data = self.data(portfolio);
        data[lean::size("portfolio")..].chunks(lean::size("leg")).find(|leg| {
            lean::number(leg, 0, "leg", "active") != 0 && leg[lean::offset("leg", "market")..][..32] == *market.as_ref()
        }).map(<[u8]>::to_vec)
    }

    pub fn held(&self, portfolio: Address) -> Vec<Address> {
        self.markets.iter().copied().filter(|m| self.places(portfolio, *m).is_some()).collect()
    }

    /// The position in the first market, long above 0.
    pub fn position(&self, portfolio: Address) -> i64 {
        self.places(portfolio, self.markets[0]).map_or(0, |leg| {
            let units = lean::number(&leg, 0, "leg", "rawBasis") as i64;
            if lean::number(&leg, 0, "leg", "side") == lean::constant("core", "SIDE_LONG") { units } else { -units }
        })
    }

    /// Booked capital plus locked margin: what the matcher reads as the pool's money.
    pub fn money(&self, portfolio: Address) -> u64 {
        let data = self.data(portfolio);
        lean::number(&data, 0, "portfolio", "capital") + lean::number(&data, 0, "portfolio", "totalLockedMm")
    }

    /// Free and locked money plus gains that are not yet paid out.
    pub fn worth(&self, portfolio: Address) -> u64 {
        self.money(portfolio)
            + self.places(portfolio, self.markets[0]).map_or(0, |leg| lean::number(&leg, 0, "leg", "posPnl"))
    }

    pub fn refresh_ix(&self, portfolio: Address) -> Instruction {
        let mut accounts = vec![AccountMeta::new_readonly(self.dex, false), AccountMeta::new(portfolio, false)];
        accounts.extend(self.held(portfolio).into_iter().map(|m| AccountMeta::new(m, false)));
        self.core(vec![10], accounts)
    }

    pub fn refresh(&mut self, portfolio: Address) {
        let ix = self.refresh_ix(portfolio);
        self.send(&[ix], &[]).unwrap();
    }

    /// Op 11 between two traders, at the mark.
    pub fn trade_ix(&self, buyer: &Owner, seller: &Owner, units: u64) -> Instruction {
        let mut data = vec![11, 0, 0];
        data.extend_from_slice(&units.to_le_bytes());
        data.extend_from_slice(&0u64.to_le_bytes());
        self.core(data, vec![
            AccountMeta::new_readonly(self.dex, false), AccountMeta::new(buyer.portfolio, false),
            AccountMeta::new(seller.portfolio, false), AccountMeta::new_readonly(buyer.key.pubkey(), true),
            AccountMeta::new_readonly(seller.key.pubkey(), true), AccountMeta::new(self.markets[0], false),
        ])
    }

    /// Op 11 between two traders in any one market. Markets that they hold besides are passed, asking for nothing.
    pub fn trade_in(&self, market: Address, buyer: &Owner, seller: &Owner, units: u64) -> Instruction {
        let theirs = [self.held(buyer.portfolio), self.held(seller.portfolio)].concat();
        let mut accounts = vec![
            AccountMeta::new_readonly(self.dex, false), AccountMeta::new(buyer.portfolio, false),
            AccountMeta::new(seller.portfolio, false), AccountMeta::new_readonly(buyer.key.pubkey(), true),
            AccountMeta::new_readonly(seller.key.pubkey(), true),
        ];
        let mut data = vec![11];
        for m in self.markets.iter().filter(|m| **m == market || theirs.contains(m)) {
            data.extend([0, 0]);
            data.extend_from_slice(&(if *m == market { units } else { 0 }).to_le_bytes());
            data.extend_from_slice(&0u64.to_le_bytes());
            accounts.push(AccountMeta::new(*m, false));
        }
        self.core(data, accounts)
    }

    /// Money of `from` for a market's insurance (`op` 8) or buffer (`op` 24).
    pub fn donate(&mut self, op: u8, from: &Owner, amount: u64) {
        let mut accounts = self.token_accounts(from);
        accounts[1] = AccountMeta::new(self.markets[0], false);
        let ix = self.core([&[op][..], &amount.to_le_bytes()].concat(), accounts);
        let key = from.key.insecure_clone();
        self.send(&[ix], &[&key]).unwrap();
    }

    /// A request sent to the matcher without Core.
    pub fn direct(&mut self, context: Address, portfolio: Address, data: Vec<u8>) -> Result<u64, String> {
        let accounts = vec![
            AccountMeta::new(context, false), AccountMeta::new_readonly(portfolio, false),
            AccountMeta::new_readonly(INSTRUCTIONS, false),
        ];
        self.send(&[Instruction { program_id: MATCHER, accounts, data }], &[])
    }

    /// Op 23 in the first market against the maker whose matcher account is `context`. The limit takes any price.
    pub fn fill_with(&self, taker: &Owner, maker: Address, context: Address, ask: Ask) -> Instruction {
        let market = self.markets[0];
        let mut accounts = vec![
            AccountMeta::new_readonly(self.dex, false), AccountMeta::new(taker.portfolio, false),
            AccountMeta::new_readonly(taker.key.pubkey(), true), AccountMeta::new(maker, false),
            AccountMeta::new_readonly(MATCHER, false), AccountMeta::new(context, false),
            AccountMeta::new_readonly(INSTRUCTIONS, false),
        ];
        let theirs = [self.held(taker.portfolio), self.held(maker)].concat();
        let mut data = vec![23];
        // every market that one of the two holds is passed, in the order of its number
        for m in self.markets.iter().filter(|m| **m == market || theirs.contains(m)) {
            let asked = *m == market;
            let limit: u64 = ask.limit.filter(|_| asked).unwrap_or(if ask.buys { 1_000_000_000_000 } else { 1 });
            data.extend([(asked && ask.only_reduces) as u8, ask.buys as u8]);
            data.extend_from_slice(&(if asked { ask.units } else { 0 }).to_le_bytes());
            data.extend_from_slice(&limit.to_le_bytes());
            accounts.push(AccountMeta::new(*m, false));
        }
        self.core(data, accounts)
    }

    pub fn fill_ix(&self, taker: &Owner, ask: Ask) -> Instruction {
        self.fill_with(taker, self.pool.portfolio, self.context, ask)
    }

    /// The answer that stands in the pool's matcher account.
    pub fn answer(&self) -> Quote {
        let data = self.data(self.context);
        Quote { price: word(&data, 16), qty: word(&data, 24) }
    }

    /// One trade with the pool. All portfolios that hold a position are settled first.
    pub fn fill(&mut self, taker: &Owner, ask: Ask) -> Result<Quote, String> {
        let mut instructions = vec![];
        for portfolio in [taker.portfolio, self.pool.portfolio] {
            if !self.held(portfolio).is_empty() {
                instructions.push(self.refresh_ix(portfolio));
            }
        }
        instructions.push(self.fill_ix(taker, ask));
        let key = taker.key.insecure_clone();
        self.send(&instructions, &[&key])?;
        Ok(self.answer())
    }

    /// Units of compute that the matcher used in the last transaction.
    pub fn matcher_units(&self) -> Vec<u64> {
        let name = format!("Program {MATCHER} consumed ");
        self.logs.iter().filter_map(|l| l.strip_prefix(&name)?.split(' ').next()?.parse().ok()).collect()
    }
}

impl World {
    /// Stands in for the look of a `CheckMark`: the pool price `price`, read `ago` slots before this one.
    pub fn look(&mut self, price: u64, ago: u64) {
        let mut account = self.svm.get_account(&self.context).unwrap();
        account.data[88..96].copy_from_slice(&price.to_le_bytes());
        account.data[96..104].copy_from_slice(&(self.slot - ago).to_le_bytes());
        self.svm.set_account(self.context, account).unwrap();
    }

    /// Stands in for the highest and lowest look that the window holds of the bucket of the last recorded look.
    pub fn window(&mut self, high: u64, low: u64) {
        let mut account = self.svm.get_account(&self.context).unwrap();
        account.data[112..120].copy_from_slice(&high.to_le_bytes());
        account.data[120..128].copy_from_slice(&low.to_le_bytes());
        self.svm.set_account(self.context, account).unwrap();
    }

    /// Stands in for the follower `M` that a `CheckMark` records.
    pub fn follow(&mut self, price: u64) {
        let mut account = self.svm.get_account(&self.context).unwrap();
        account.data[104..112].copy_from_slice(&price.to_le_bytes());
        self.svm.set_account(self.context, account).unwrap();
    }

    /// The price of this fill, or the error. Nothing is kept of it.
    pub fn quoted(&mut self, taker: &Owner, ask: Ask) -> Result<u64, String> {
        let before = self.svm.clone();
        let got = self.fill(taker, ask).map(|quote| quote.price);
        self.svm = before;
        got
    }

    /// A market in which the pool is short 100 of a taker, with more than 150 slots behind it.
    pub fn with_a_position() -> (Self, Owner) {
        let mut w = Self::new(1_500 * ONE, WORKING);
        let taker = w.owner(5_000 * ONE);
        w.wait(200);
        w.price(w.markets[0], MARK);
        w.fill(&taker, buy(100 * ONE)).unwrap();
        (w, taker)
    }

    /// The price of a sale of 10 that reduces the pool, or the matcher's error. Nothing is kept of the fill.
    pub fn closing_price(&mut self, taker: &Owner) -> Result<u64, String> {
        let before = self.svm.clone();
        let got = self.fill(taker, sell(10 * ONE).closing()).map(|quote| quote.price);
        self.svm = before;
        got
    }
}
