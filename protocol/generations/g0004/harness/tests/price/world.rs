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
pub const CPMM: Address = Address::from_str_const("CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C");
pub const TOKEN_2022: Address = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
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

/// The venue tags of the program (`Layout.lean`); the price account keeps them at 233 and 234.
pub const V4: u8 = 0;
pub const RAYDIUM_CPMM: u8 = 1;
pub const ORCA_WHIRLPOOL: u8 = 2;
pub const PUMP_SWAP: u8 = 3;
pub const METEORA_DLMM: u8 = 4;
pub const RAYDIUM_CLMM: u8 = 5;
pub const METEORA_DAMM: u8 = 6;

/// A slot and a time after the opening of every recorded DAMM v2 pool.
pub const AFTER_DAMM: (u64, i64) = (460_000_000, 1_800_000_000);

/// One thing wrong with an account of a pool: its name, which account, and what is done to it.
pub type Case = (&'static str, fn(&Pool) -> Address, fn(&mut Account));
pub const PUMPSWAP: Address = Address::from_str_const("pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA");
pub const PUMP_CONFIG: Address = Address::from_str_const("ADyA8hdefvWN2dbGGWFotbzWxrAvLW83WG6QCVXvJKqw");
pub const WHIRLPOOL: Address = Address::from_str_const("whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc");

/// The first eight bytes of a CPMM pool, `account:PoolState`.
pub const POOL_STATE: [u8; 8] = [0xf7, 0xed, 0xe3, 0xf5, 0xd7, 0xc3, 0xde, 0x46];

/// The addresses of one pool and what belongs to it. "coin" and "pc" are tokens 0 and 1 of a CPMM pool.
#[derive(Debug, Clone, Copy)]
pub struct Pool {
    pub pool: Address,
    pub coin_vault: Address,
    pub pc_vault: Address,
    pub lp_mint: Address,
    pub coin_mint: Address,
    pub pc_mint: Address,
    pub venue: u8,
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
        let path = std::env::var("PERPUP_PRICE_ELF").unwrap_or_else(|_| panic!("PERPUP_PRICE_ELF names no program"));
        Self::with(&path)
    }

    /// The simulator with the program of this file.
    pub fn with(path: &str) -> Self {
        let profile = std::env::var("HARNESS_PROFILE").unwrap_or_else(|_| "baseline".into());
        let mut svm = runtime(&profile);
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
        self.vault_of(TOKEN, at, mint, amount);
    }

    pub fn vault_of(&mut self, program: Address, at: Address, mint: Address, amount: u64) {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(mint.as_ref());
        set(&mut data, 64, amount);
        data[108] = 1;
        self.put(at, program, data);
    }

    /// A pool of status 6 of these mints, with its vaults, LP mint and both mints.
    pub fn pool(&mut self, coin: (Address, u8), pc: (Address, u8), r: Reserves) -> Pool {
        self.pool_at(Address::new_unique(), coin, pc, r)
    }

    /// A wSOL / USDC pool of AMM v4 at the listed address, which is what `InitHop` takes as its second pool.
    pub fn hop_pool(&mut self, coin: (Address, u8), pc: (Address, u8), r: Reserves) -> Pool {
        let listed = fixture("price_accounts.json")["pool.solusdc"]["address"].as_str().unwrap().parse().unwrap();
        self.pool_at(listed, coin, pc, r)
    }

    fn pool_at(&mut self, at: Address, coin: (Address, u8), pc: (Address, u8), r: Reserves) -> Pool {
        let pool = Pool {
            pool: at, coin_vault: Address::new_unique(), pc_vault: Address::new_unique(),
            lp_mint: Address::new_unique(), coin_mint: coin.0, pc_mint: pc.0, venue: V4,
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

    /// A CPMM pool with swaps allowed, of these mints and their token programs.
    pub fn cpmm(&mut self, coin: (Address, u8), pc: (Address, u8), r: Reserves) -> Pool {
        self.cpmm_of(coin, TOKEN, pc, TOKEN, r)
    }

    pub fn cpmm_of(&mut self, coin: (Address, u8), coin_program: Address, pc: (Address, u8), pc_program: Address,
        r: Reserves) -> Pool {
        let pool = Pool {
            pool: Address::new_unique(), coin_vault: Address::new_unique(), pc_vault: Address::new_unique(),
            lp_mint: Address::new_unique(), coin_mint: coin.0, pc_mint: pc.0, venue: RAYDIUM_CPMM,
        };
        let mut data = vec![0; 637];
        data[..8].copy_from_slice(&POOL_STATE);
        for (at, key) in [(72, pool.coin_vault), (104, pool.pc_vault), (136, pool.lp_mint), (168, coin.0), (200, pc.0),
            (232, coin_program), (264, pc_program)] {
            data[at..at + 32].copy_from_slice(key.as_ref());
        }
        (data[331], data[332]) = (coin.1, pc.1);
        self.put(pool.pool, CPMM, data);
        self.mint(coin.0, u64::MAX, coin.1);
        self.mint(pc.0, u64::MAX, pc.1);
        for (mint, program) in [(coin.0, coin_program), (pc.0, pc_program)] {
            self.change(mint, |a| a.owner = program);
        }
        self.vault_of(coin_program, pool.coin_vault, coin.0, 0);
        self.vault_of(pc_program, pool.pc_vault, pc.0, 0);
        self.reserves(&pool, r);
        pool
    }

    /// The vaults' amounts, what the pool holds for others and the two LP counts. A CPMM pool keeps what is owed in
    /// three fields a side, which get a third each and the rest.
    pub fn reserves(&mut self, pool: &Pool, r: Reserves) {
        if pool.venue == RAYDIUM_CPMM {
            self.change(pool.pool, |a| {
                for (at, owed) in [(341, r.owed_coin), (349, r.owed_pc)] {
                    set(&mut a.data, at, owed / 3);
                    set(&mut a.data, at + 16, owed / 3);
                    set(&mut a.data, at + 56, owed - owed / 3 * 2);
                }
                set(&mut a.data, 333, r.lp);
            });
            for (at, amount) in [(pool.coin_vault, r.coin), (pool.pc_vault, r.pc)] {
                self.change(at, |a| set(&mut a.data, 64, amount));
            }
            self.mint(pool.lp_mint, r.supply, 9);
            return;
        }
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

    /// The places of the pools and the shared one: PumpSwap's configuration where a pool is one of its, and otherwise
    /// the price program, which the packet names anyway.
    pub fn places(pool: &Pool, hop: Option<&Pool>) -> Vec<AccountMeta> {
        let mut rest = pool.metas();
        if let Some(hop) = hop {
            rest.extend(hop.metas());
        }
        let pump = [Some(pool), hop].iter().flatten().any(|p| p.venue == PUMP_SWAP);
        rest.push(AccountMeta::new_readonly(if pump { PUMP_CONFIG } else { PRICE }, false));
        rest
    }

    pub fn init_accounts(pool: &Pool, hop: Option<&Pool>, base: Address) -> Vec<AccountMeta> {
        let mut rest = Self::places(pool, hop);
        rest.push(AccountMeta::new_readonly(base, false));
        rest
    }

    /// The data of `Init` or `InitHop` with the venues of the pools.
    pub fn venue_data(params: Params, unit: i8, pool: &Pool, hop: Option<&Pool>) -> Vec<u8> {
        let mut data = params.data(hop.is_some() as u8, unit);
        data[2] = pool.venue;
        data[3] = hop.map_or(0, |h| h.venue);
        data
    }

    /// `Init` of one pool, whose base is the side that is not USDC.
    pub fn init(&mut self, pool: &Pool, unit: i8, params: Params) -> Result<Address, String> {
        let base = if pool.pc_mint == USDC { pool.coin_mint } else { pool.pc_mint };
        self.create_and(Self::venue_data(params, unit, pool, None), Self::init_accounts(pool, None, base))
    }

    /// `InitHop`: the first pool against wSOL, then the wSOL / USDC pool.
    pub fn init_hop(&mut self, pool: &Pool, hop: &Pool, unit: i8, params: Params) -> Result<Address, String> {
        let base = if pool.pc_mint == WSOL { pool.coin_mint } else { pool.pc_mint };
        self.create_and(Self::venue_data(params, unit, pool, Some(hop)), Self::init_accounts(pool, Some(hop), base))
    }

    pub fn refresh_ix(price: Address, pool: &Pool, hop: Option<&Pool>) -> Instruction {
        Self::ix(vec![if hop.is_some() { 3 } else { 2 }], price, false, Self::places(pool, hop))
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

    /// The CPMM pool `pool.<name>` of the fixtures, loaded.
    pub fn real_cpmm(&mut self, name: &str) -> Pool {
        self.load(&[&format!("pool.{name}"), &format!("{name}.")]);
        let all = fixture("price_accounts.json");
        let at: Address = all[format!("pool.{name}")]["address"].as_str().unwrap().parse().unwrap();
        let data = self.data(at);
        let key = |off: usize| Address::try_from(&data[off..off + 32]).unwrap();
        Pool {
            pool: at, coin_vault: key(72), pc_vault: key(104), lp_mint: key(136), coin_mint: key(168),
            pc_mint: key(200), venue: RAYDIUM_CPMM,
        }
    }

    /// The Whirlpool `whirl.<name>` of the fixtures, loaded, with its vaults, mints and, where it has one, its
    /// `Oracle`. `coin` and `pc` are its sides A and B. Its fourth place is not read: `filler` stands there, or the
    /// `Oracle`, which `Init` asks for.
    pub fn whirl(&mut self, name: &str, filler: Address) -> Pool {
        let prefix = format!("whirl.{name}");
        self.load(&[&prefix]);
        let all = fixture("price_accounts.json");
        let at: Address = all[&prefix]["address"].as_str().unwrap().parse().unwrap();
        let oracle = all[format!("{prefix}.oracle")]["address"].as_str().map(|a| a.parse().unwrap());
        let data = self.data(at);
        let key = |off: usize| Address::try_from(&data[off..off + 32]).unwrap();
        Pool {
            pool: at, coin_vault: key(133), pc_vault: key(213), lp_mint: oracle.unwrap_or(filler), coin_mint: key(101),
            pc_mint: key(181), venue: ORCA_WHIRLPOOL,
        }
    }

    /// The PumpSwap pool `pump.<name>` of the fixtures, loaded, with its vaults, mints and LP mint, and the
    /// configuration. `coin` is its base and `pc` its quote.
    pub fn pump(&mut self, name: &str) -> Pool {
        let prefix = format!("pump.{name}");
        self.load(&[&prefix, "pump.config"]);
        let all = fixture("price_accounts.json");
        let at: Address = all[&prefix]["address"].as_str().unwrap().parse().unwrap();
        let data = self.data(at);
        let key = |off: usize| Address::try_from(&data[off..off + 32]).unwrap();
        Pool {
            pool: at, coin_vault: key(139), pc_vault: key(171), lp_mint: key(107), coin_mint: key(43),
            pc_mint: key(75), venue: PUMP_SWAP,
        }
    }

    /// The DLMM pool `dlmm.<name>` of the fixtures, loaded, with its reserves, mints and the bin array of its active
    /// bin, which stands in the fourth place. `coin` is its token X and `pc` its token Y.
    pub fn dlmm(&mut self, name: &str) -> Pool {
        let prefix = format!("dlmm.{name}");
        self.load(&[&prefix]);
        let all = fixture("price_accounts.json");
        let at = |field: &str| -> Address { all[format!("{prefix}{field}")]["address"].as_str().unwrap().parse().unwrap() };
        Pool {
            pool: at(""), coin_vault: at(".reserveX"), pc_vault: at(".reserveY"), lp_mint: at(".bins"),
            coin_mint: at(".mintX"), pc_mint: at(".mintY"), venue: METEORA_DLMM,
        }
    }

    /// The CLMM pool `clmm.<name>` of the fixtures, loaded, with its vaults and mints. `coin` and `pc` are its tokens 0
    /// and 1. Its fourth place is not read: `filler` stands there.
    pub fn clmm(&mut self, name: &str, filler: Address) -> Pool {
        let prefix = format!("clmm.{name}");
        self.load(&[&prefix]);
        let all = fixture("price_accounts.json");
        let at: Address = all[&prefix]["address"].as_str().unwrap().parse().unwrap();
        let data = self.data(at);
        let key = |off: usize| Address::try_from(&data[off..off + 32]).unwrap();
        Pool {
            pool: at, coin_vault: key(137), pc_vault: key(169), lp_mint: filler, coin_mint: key(73),
            pc_mint: key(105), venue: RAYDIUM_CLMM,
        }
    }

    /// The DAMM v2 pool `dammv2.<name>` of the fixtures, loaded, with its vaults and mints. `coin` and `pc` are its
    /// tokens A and B. Its fourth place is not read: `filler` stands there. The clock moves past every pool's opening.
    pub fn damm(&mut self, name: &str, filler: Address) -> Pool {
        let prefix = format!("dammv2.{name}");
        self.load(&[&prefix]);
        let all = fixture("price_accounts.json");
        let at: Address = all[&prefix]["address"].as_str().unwrap().parse().unwrap();
        let data = self.data(at);
        let key = |off: usize| Address::try_from(&data[off..off + 32]).unwrap();
        if self.time < AFTER_DAMM.1 {
            self.clock(AFTER_DAMM.0, AFTER_DAMM.1);
        }
        Pool {
            pool: at, coin_vault: key(232), pc_vault: key(264), lp_mint: filler, coin_mint: key(168),
            pc_mint: key(200), venue: METEORA_DAMM,
        }
    }

    /// `Init`, or with `hop` `InitHop`, with these least depths.
    pub fn init_deep(&mut self, pool: &Pool, hop: Option<&Pool>, unit: i8, depths: (u8, u8)) -> Result<Address, String> {
        let quote = if hop.is_some() { WSOL } else { USDC };
        let base = if pool.pc_mint == quote { pool.coin_mint } else { pool.pc_mint };
        let mut data = Self::venue_data(WORKING, unit, pool, hop);
        (data[4], data[5]) = depths;
        self.create_and(data, Self::init_accounts(pool, hop, base))
    }

    /// A price account whose record holds these least depths, and the answer of one look at it. `Init` records 0 only,
    /// so the exponents are written into the record here: what a look compares is what stands there.
    pub fn init_least(&mut self, pool: &Pool, hop: Option<&Pool>, unit: i8, depths: (u8, u8)) -> Result<Address, String> {
        let price = self.init_deep(pool, hop, unit, (0, 0))?;
        self.change(price, |a| (a.data[235], a.data[236]) = depths);
        self.refresh(price, pool, hop).map(|_| price)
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
            pc_mint: key(432), venue: V4,
        }
    }
}
