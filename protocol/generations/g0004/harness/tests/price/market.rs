// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The price account as the source of the pinned OracleAdapter: a market of the pinned Core takes its mark from a
//! real pool, and two traders trade at it. `CheckMark` is not part of this; see the README of the program.

use generation_4_harness::{pinned_elf, TRADING_FEE_BPS};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::lean;
use super::world::*;

const CORE: Address = Address::new_from_array([0xC0; 32]);
const ADAPTER: Address = Address::new_from_array([0xAD; 32]);
const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
const MINT: Address = Address::new_from_array([0x30; 32]);
const ONE: u64 = 1_000_000;

fn core(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: CORE, accounts, data }
}

struct Trader {
    key: Keypair,
    portfolio: Address,
}

struct Market {
    w: World,
    dex: Address,
    market: Address,
    adapter: Address,
    authority: Address,
    price: Address,
    pool: Pool,
    hop: Option<Pool>,
    long: Trader,
    short: Trader,
}

fn record(m_adapter: Address, price: Address) -> Instruction {
    // Record of the base side in the Pyth format
    Instruction { program_id: ADAPTER, data: vec![2, 1],
        accounts: vec![AccountMeta::new(m_adapter, false), AccountMeta::new_readonly(price, false)] }
}

impl Market {
    fn crank(&self) -> Instruction {
        Instruction { program_id: ADAPTER, data: vec![1], accounts: vec![
            AccountMeta::new_readonly(self.adapter, false), AccountMeta::new(self.market, false),
            AccountMeta::new_readonly(self.authority, false), AccountMeta::new_readonly(CORE, false),
        ] }
    }

    fn trade(&self, units: u64) -> Instruction {
        let mut data = vec![11, 0, 0];
        data.extend_from_slice(&units.to_le_bytes());
        data.extend_from_slice(&0u64.to_le_bytes());
        core(data, vec![
            AccountMeta::new_readonly(self.dex, false), AccountMeta::new(self.long.portfolio, false),
            AccountMeta::new(self.short.portfolio, false), AccountMeta::new_readonly(self.long.key.pubkey(), true),
            AccountMeta::new_readonly(self.short.key.pubkey(), true), AccountMeta::new(self.market, false),
        ])
    }

    fn refresh(&self) -> Instruction {
        World::refresh_ix(self.price, &self.pool, self.hop.as_ref())
    }

    fn mark(&self) -> u64 {
        lean::number(&self.w.data(self.market), 0, "market", "markPrice")
    }

    fn looks(&mut self, count: u32) {
        for _ in 0..count {
            self.w.wait(16);
            let ix = self.refresh();
            self.w.send(&[ix], &[]).unwrap();
        }
    }

    fn new(mut w: World, pool: Pool, hop: Option<Pool>) -> Self {
        w.svm.add_program(CORE, &pinned_elf("PERPUP_CORE_ELF")).unwrap();
        w.svm.add_program(ADAPTER, &pinned_elf("PERPUP_ADAPTER_ELF")).unwrap();
        let price = match &hop {
            Some(hop) => w.init_hop(&pool, hop, 0, WORKING),
            None => w.init(&pool, 0, WORKING),
        }.unwrap();
        let admin = w.payer.pubkey();
        let mut mint = vec![0; lean::size("mint")];
        mint[0] = 1;
        mint[4..36].copy_from_slice(admin.as_ref());
        set(&mut mint, lean::offset("mint", "supply"), u64::MAX);
        mint[lean::offset("mint", "decimals")] = 6;
        mint[lean::offset("mint", "initialized")] = 1;
        w.put(MINT, TOKEN, mint);

        let dex = Keypair::new();
        let tag = (lean::constant("core", "TAG_DEX_VAULT") as u32).to_le_bytes();
        let vault = Address::find_program_address(&[&tag, dex.pubkey().as_ref()], &CORE).0;
        let create = w.create(dex.pubkey(), lean::size("dex"), CORE);
        let init = core(vec![0, 0], vec![
            AccountMeta::new(dex.pubkey(), true), AccountMeta::new(admin, true), AccountMeta::new_readonly(MINT, false),
            AccountMeta::new(vault, false), AccountMeta::new_readonly(TOKEN, false),
            AccountMeta::new_readonly(SYSTEM, false),
        ]);
        w.send(&[create, init], &[&dex]).unwrap();

        // the market names the adapter's one address as its oracle authority
        let (market, adapter) = (Keypair::new(), Keypair::new());
        let tag = (lean::constant("adapter", "TAG_ORAC_AUTH") as u32).to_le_bytes();
        let authority = Address::find_program_address(&[&tag, adapter.pubkey().as_ref()], &ADAPTER).0;
        let mut data = vec![2u8];
        for number in [3_334, 1_667, 50, TRADING_FEE_BPS, 75, 10_000_000 * ONE, 150, 1, 0, 5_000u64] {
            data.extend_from_slice(&number.to_le_bytes());
        }
        for _ in 0..4 {
            data.extend_from_slice(admin.as_ref());
        }
        let create = w.create(market.pubkey(), lean::size("market"), CORE);
        let init = core(data, vec![
            AccountMeta::new(dex.pubkey(), false), AccountMeta::new(market.pubkey(), true),
            AccountMeta::new_readonly(MINT, false), AccountMeta::new_readonly(authority, false),
        ]);
        w.send(&[create, init], &[&market]).unwrap();

        // InitAdapter: a Pyth source with no quote side, price age 60 s, confidence 5%, feed id the base mint
        let mut data = vec![0u8, 0, 1, 0];
        data.extend_from_slice(&60u64.to_le_bytes());
        data.extend_from_slice(&500u64.to_le_bytes());
        data.extend_from_slice(&w.data(price)[41..73]);
        data.extend_from_slice(&[0; 32 + 1 + 8 + 8]);
        let create = w.create(adapter.pubkey(), lean::size("adapter"), ADAPTER);
        let init = Instruction { program_id: ADAPTER, data, accounts: vec![
            AccountMeta::new(adapter.pubkey(), true), AccountMeta::new_readonly(authority, false),
            AccountMeta::new_readonly(CORE, false), AccountMeta::new_readonly(market.pubkey(), false),
            AccountMeta::new_readonly(price, false),
        ] };
        w.send(&[create, init], &[&adapter]).unwrap();

        let mut trader = || {
            let (key, portfolio) = (Keypair::new(), Keypair::new());
            let token = Address::new_unique();
            let mut data = vec![0; lean::size("tokenAccount")];
            data[lean::offset("tokenAccount", "mint")..][..32].copy_from_slice(MINT.as_ref());
            data[lean::offset("tokenAccount", "owner")..][..32].copy_from_slice(key.pubkey().as_ref());
            set(&mut data, lean::offset("tokenAccount", "amount"), 1 << 50);
            data[lean::offset("tokenAccount", "state")] = 1;
            w.put(token, TOKEN, data);
            let size = lean::constant("portfolio", "accountSize") as usize;
            let create = w.create(portfolio.pubkey(), size, CORE);
            let init = core(vec![5], vec![
                AccountMeta::new_readonly(dex.pubkey(), false), AccountMeta::new(portfolio.pubkey(), true),
                AccountMeta::new_readonly(key.pubkey(), true),
            ]);
            w.send(&[create, init], &[&portfolio, &key]).unwrap();
            let deposit = core([&[6u8][..], &(1_000 * ONE).to_le_bytes()].concat(), vec![
                AccountMeta::new_readonly(dex.pubkey(), false), AccountMeta::new(portfolio.pubkey(), false),
                AccountMeta::new_readonly(key.pubkey(), true), AccountMeta::new(token, false),
                AccountMeta::new_readonly(MINT, false), AccountMeta::new(vault, false),
                AccountMeta::new_readonly(TOKEN, false),
            ]);
            w.send(&[deposit], &[&key]).unwrap();
            Trader { key, portfolio: portfolio.pubkey() }
        };
        let (long, short) = (trader(), trader());
        Market { w, dex: dex.pubkey(), market: market.pubkey(), adapter: adapter.pubkey(), authority, price, pool, hop,
            long, short }
    }
}

/// Warm up, Record, crank and a trade; then one transaction with all four.
fn runs(label: &str, mut m: Market, units: u64) {
    // before the first publication there is nothing to record
    let ix = record(m.adapter, m.price);
    let early = m.w.send(&[ix, m.crank()], &[]);
    assert!(early.is_err() || m.mark() == 0, "{label}: a mark before a price");
    m.looks(91);
    let s = m.w.seen(m.price);
    assert!(s.seeded && s.price == s.mark, "{label}: {s:?}");
    let (record_ix, crank) = (record(m.adapter, m.price), m.crank());
    m.w.send(&[record_ix], &[]).unwrap();
    let recorded = m.w.units;
    m.w.send(&[crank], &[]).unwrap();
    let cranked = m.w.units;
    assert_eq!(m.mark(), s.price, "{label}: the mark is the published price");
    let (long, short) = (m.long.key.insecure_clone(), m.short.key.insecure_clone());
    let trade = m.trade(units);
    m.w.send(&[trade], &[&long, &short]).unwrap();
    println!("[cost] {label}: Record {recorded} CU, crank {cranked} CU, trade {} CU", m.w.units);

    m.w.wait(16);
    let all = [m.refresh(), record(m.adapter, m.price), m.crank(), m.trade(units)];
    m.w.send(&all, &[&long, &short]).unwrap();
    println!("[cost] {label}: Refresh, Record, crank and trade in one transaction: {} CU, {} bytes", m.w.units,
        m.w.bytes);
    assert!(m.w.bytes <= 1_232, "{label}: {} bytes", m.w.bytes);
}

#[test]
fn a_market_on_a_real_sol_usdc_pool() {
    let mut w = World::new();
    let pool = w.real("solusdc");
    runs("one pool", Market::new(w, pool, None), ONE);
}

#[test]
fn a_market_on_a_real_hop() {
    let mut w = World::new();
    let pool = w.real("fart");
    let hop = w.real("solusdc");
    // 100 tokens at about 7 cents
    runs("two pools", Market::new(w, pool, Some(hop)), 100 * ONE);
}
