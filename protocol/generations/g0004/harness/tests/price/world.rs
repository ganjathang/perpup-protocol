// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Accounts of pools, mints and price updates, the price account's fields, and the program's instructions.

use generation_4_harness::{runtime, seconds_of, slots_in};
use litesvm::LiteSVM;
use serde_json::Value;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

pub const PRICE: Address = Address::new_from_array([0x9C; 32]);
pub const RAYDIUM: Address = Address::from_str_const("675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8");
pub const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const USDC: Address = Address::from_str_const("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
pub const WSOL: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
pub const PYTH: Address = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
pub const SIZE: usize = 304;

pub fn word(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(data[at..at + 8].try_into().unwrap())
}

pub fn set(data: &mut [u8], at: usize, value: u64) {
    data[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

pub fn fixture(name: &str) -> Value {
    let path = format!("{}/fixtures/{name}", env!("CARGO_MANIFEST_DIR"));
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect()
}

/// One pool's words, for accounts that the test writes itself.
#[derive(Debug, Clone, Copy)]
pub struct Reserves {
    pub coin: u64,
    pub pc: u64,
    pub owed_coin: u64,
    pub owed_pc: u64,
    pub lp: u64,
    pub supply: u64,
}

impl Reserves {
    pub fn of(coin: u64, pc: u64) -> Self {
        Reserves { coin, pc, owed_coin: 0, owed_pc: 0, lp: 1_000_000, supply: 1_000_000 }
    }
}

/// The addresses of one pool and what belongs to it.
#[derive(Debug, Clone, Copy)]
pub struct Pool {
    pub pool: Address,
    pub coin_vault: Address,
    pub pc_vault: Address,
    pub lp_mint: Address,
    pub coin_mint: Address,
    pub pc_mint: Address,
}

impl Pool {
    pub fn metas(&self) -> Vec<AccountMeta> {
        [self.pool, self.coin_vault, self.pc_vault, self.lp_mint].map(|k| AccountMeta::new_readonly(k, false)).to_vec()
    }
}

/// The parameters in the order of the two words.
#[derive(Debug, Clone, Copy)]
pub struct Params {
    pub rest_slots: u16,
    pub rest_seconds: u16,
    pub gap_slots: u16,
    pub cap_bps: u16,
    pub n_min: u16,
    pub n_init: u16,
    pub floor_bps: u16,
    pub conf_cap_bps: u16,
}

/// The design's working values, not final numbers.
pub const WORKING: Params = Params {
    rest_slots: 16, rest_seconds: 4, gap_slots: 150, cap_bps: 50, n_min: 4, n_init: 90, floor_bps: 5, conf_cap_bps: 500,
};

impl Params {
    pub fn words(&self) -> [u64; 2] {
        let pack = |w: [u16; 4]| w.iter().rev().fold(0u64, |a, &b| (a << 16) | b as u64);
        [pack([self.rest_slots, self.rest_seconds, self.gap_slots, self.cap_bps]),
         pack([self.n_min, self.n_init, self.floor_bps, self.conf_cap_bps])]
    }

    pub fn data(&self, op: u8, unit: i8) -> Vec<u8> {
        let mut data = vec![op, unit as u8, 0, 0, 0, 0, 0, 0];
        for w in self.words() {
            data.extend_from_slice(&w.to_le_bytes());
        }
        data
    }
}

/// The price account's fields.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Seen {
    pub seeded: bool,
    pub run: u32,
    pub mark: u64,
    pub pending: u64,
    pub pending_slot: u64,
    pub pending_time: u64,
    pub price: u64,
    pub conf: u64,
    pub publish_time: u64,
    pub posted_slot: u64,
    pub gap: u64,
    pub span: u64,
    pub reserve: u64,
    pub hop_reserve: u64,
    pub burned: u16,
    pub burned_hop: u16,
    pub calm: u64,
    pub settled: u64,
}

pub fn seen(d: &[u8]) -> Seen {
    Seen {
        seeded: d[11] != 0,
        run: u32::from_le_bytes(d[12..16].try_into().unwrap()),
        mark: word(d, 16),
        pending: word(d, 24),
        pending_slot: word(d, 32),
        pending_time: word(d, 101),
        price: word(d, 73),
        conf: word(d, 81),
        publish_time: word(d, 93),
        posted_slot: word(d, 125),
        gap: word(d, 240),
        span: word(d, 248),
        reserve: word(d, 256),
        hop_reserve: word(d, 264),
        burned: u16::from_le_bytes(d[272..274].try_into().unwrap()),
        burned_hop: u16::from_le_bytes(d[274..276].try_into().unwrap()),
        calm: word(d, 280),
        settled: word(d, 296),
    }
}

pub struct World {
    pub svm: LiteSVM,
    pub payer: Keypair,
    pub slot: u64,
    pub time: i64,
    /// Compute and serialized bytes of the last transaction.
    pub units: u64,
    pub bytes: usize,
}

impl World {
    pub fn new() -> Self {
        let profile = std::env::var("HARNESS_PROFILE").unwrap_or_else(|_| "baseline".into());
        let mut svm = runtime(&profile);
        let path = std::env::var("PERPUP_PRICE_ELF").unwrap_or_else(|_| panic!("PERPUP_PRICE_ELF names no program"));
        svm.add_program(PRICE, &std::fs::read(path).unwrap()).unwrap();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        let mut w = World { svm, payer, slot: 0, time: 0, units: 0, bytes: 0 };
        w.clock(1_000, 1_760_000_000);
        w
    }

    pub fn clock(&mut self, slot: u64, time: i64) {
        (self.slot, self.time) = (slot, time);
        self.svm.set_sysvar(&Clock { slot, unix_timestamp: time, ..Clock::default() });
    }

    /// Advances the clock by `slots` and by the whole seconds that pass in them.
    pub fn wait(&mut self, slots: u64) {
        let time = self.time + seconds_of(self.slot + slots) - seconds_of(self.slot);
        self.clock(self.slot + slots, time);
    }

    /// Waits until a look can be a sample: the slots and the seconds of the working rest have both passed.
    pub fn rest(&mut self) {
        self.wait(u64::from(WORKING.rest_slots).max(slots_in(WORKING.rest_seconds.into())));
    }

    pub fn put(&mut self, at: Address, owner: Address, data: Vec<u8>) {
        let lamports = self.svm.minimum_balance_for_rent_exemption(data.len());
        self.svm.set_account(at, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    }

    pub fn data(&self, at: Address) -> Vec<u8> {
        self.svm.get_account(&at).unwrap().data
    }

    pub fn seen(&self, price: Address) -> Seen {
        seen(&self.data(price))
    }

    pub fn change(&mut self, at: Address, f: impl FnOnce(&mut Account)) {
        let mut account = self.svm.get_account(&at).unwrap();
        f(&mut account);
        self.svm.set_account(at, account).unwrap();
    }

    pub fn mint(&mut self, at: Address, supply: u64, decimals: u8) {
        let mut data = vec![0; 82];
        set(&mut data, 36, supply);
        data[44] = decimals;
        data[45] = 1;
        self.put(at, TOKEN, data);
    }

    pub fn vault(&mut self, at: Address, mint: Address, amount: u64) {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(mint.as_ref());
        set(&mut data, 64, amount);
        data[108] = 1;
        self.put(at, TOKEN, data);
    }

    /// A pool of status 6 of these mints, with its vaults, LP mint and both mints.
    pub fn pool(&mut self, coin: (Address, u8), pc: (Address, u8), r: Reserves) -> Pool {
        let pool = Pool {
            pool: Address::new_unique(), coin_vault: Address::new_unique(), pc_vault: Address::new_unique(),
            lp_mint: Address::new_unique(), coin_mint: coin.0, pc_mint: pc.0,
        };
        let mut data = vec![0; 752];
        set(&mut data, 0, 6);
        set(&mut data, 32, coin.1 as u64);
        set(&mut data, 40, pc.1 as u64);
        for (at, key) in [(336, pool.coin_vault), (368, pool.pc_vault), (400, coin.0), (432, pc.0), (464, pool.lp_mint)] {
            data[at..at + 32].copy_from_slice(key.as_ref());
        }
        self.put(pool.pool, RAYDIUM, data);
        self.mint(coin.0, u64::MAX, coin.1);
        self.mint(pc.0, u64::MAX, pc.1);
        self.reserves(&pool, r);
        pool
    }

    pub fn reserves(&mut self, pool: &Pool, r: Reserves) {
        self.change(pool.pool, |a| {
            set(&mut a.data, 192, r.owed_coin);
            set(&mut a.data, 200, r.owed_pc);
            set(&mut a.data, 720, r.lp);
        });
        self.vault(pool.coin_vault, pool.coin_mint, r.coin);
        self.vault(pool.pc_vault, pool.pc_mint, r.pc);
        self.mint(pool.lp_mint, r.supply, 6);
    }

    pub fn send(&mut self, instructions: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
        self.svm.expire_blockhash();
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let message = Message::new(instructions, Some(&self.payer.pubkey()));
        let transaction = Transaction::new(&all, message, self.svm.latest_blockhash());
        self.bytes = wincode::serialize(&transaction).unwrap().len();
        match self.svm.send_transaction(transaction) {
            Ok(meta) => {
                self.units = meta.compute_units_consumed;
                Ok(())
            }
            Err(e) => Err(format!("{:?}", e.err)),
        }
    }

    pub fn create(&self, new: Address, size: usize, owner: Address) -> Instruction {
        let lamports = self.svm.minimum_balance_for_rent_exemption(size);
        let data = [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &(size as u64).to_le_bytes(), owner.as_ref()].concat();
        Instruction::new_with_bytes(SYSTEM, &data,
            vec![AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(new, true)])
    }

    pub fn ix(data: Vec<u8>, price: Address, signs: bool, rest: Vec<AccountMeta>) -> Instruction {
        let mut accounts = vec![AccountMeta::new(price, signs)];
        accounts.extend(rest);
        Instruction { program_id: PRICE, accounts, data }
    }

    /// Creates the price account and runs one of the three initializations in the same transaction.
    pub fn create_and(&mut self, data: Vec<u8>, rest: Vec<AccountMeta>) -> Result<Address, String> {
        let key = Keypair::new();
        let create = self.create(key.pubkey(), SIZE, PRICE);
        let init = Self::ix(data, key.pubkey(), true, rest);
        self.send(&[create, init], &[&key])?;
        Ok(key.pubkey())
    }

    pub fn init_accounts(pool: &Pool, base: Address) -> Vec<AccountMeta> {
        let mut rest = pool.metas();
        rest.push(AccountMeta::new_readonly(base, false));
        rest
    }

    /// `Init` of one pool, whose base is the side that is not USDC.
    pub fn init(&mut self, pool: &Pool, unit: i8, params: Params) -> Result<Address, String> {
        let base = if pool.pc_mint == USDC { pool.coin_mint } else { pool.pc_mint };
        self.create_and(params.data(0, unit), Self::init_accounts(pool, base))
    }

    /// `InitHop`: the first pool against wSOL, then the wSOL / USDC pool.
    pub fn init_hop(&mut self, pool: &Pool, hop: &Pool, unit: i8, params: Params) -> Result<Address, String> {
        let base = if pool.pc_mint == WSOL { pool.coin_mint } else { pool.pc_mint };
        let mut rest = Self::init_accounts(pool, base);
        rest.extend(hop.metas());
        self.create_and(params.data(1, unit), rest)
    }

    pub fn refresh_ix(price: Address, pool: &Pool, hop: Option<&Pool>) -> Instruction {
        let mut rest = pool.metas();
        if let Some(hop) = hop {
            rest.extend(hop.metas());
        }
        Self::ix(vec![if hop.is_some() { 3 } else { 2 }], price, false, rest)
    }

    pub fn refresh(&mut self, price: Address, pool: &Pool, hop: Option<&Pool>) -> Result<(), String> {
        self.send(&[Self::refresh_ix(price, pool, hop)], &[])
    }

    /// The accounts of `fixtures/price_accounts.json` whose names start with one of `names`, at their own addresses.
    pub fn load(&mut self, names: &[&str]) {
        let all = fixture("price_accounts.json");
        for (name, account) in all.as_object().unwrap() {
            if names.iter().any(|n| name.starts_with(n)) && !name.starts_with("clock") {
                let at = account["address"].as_str().unwrap().parse().unwrap();
                let owner = account["owner"].as_str().unwrap().parse().unwrap();
                self.put(at, owner, unhex(account["data"].as_str().unwrap()));
            }
        }
    }

    /// The pool `pool.<name>` of the fixtures, loaded.
    pub fn real(&mut self, name: &str) -> Pool {
        self.load(&[&format!("pool.{name}"), &format!("{name}.")]);
        let all = fixture("price_accounts.json");
        let at: Address = all[format!("pool.{name}")]["address"].as_str().unwrap().parse().unwrap();
        let data = self.data(at);
        let key = |off: usize| Address::try_from(&data[off..off + 32]).unwrap();
        Pool {
            pool: at, coin_vault: key(336), pc_vault: key(368), lp_mint: key(464), coin_mint: key(400),
            pc_mint: key(432),
        }
    }
}
