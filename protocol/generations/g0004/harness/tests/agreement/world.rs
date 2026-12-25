// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The accounts of one run, the transactions, and what the programs accepted.

use std::collections::BTreeMap;

use generation_4_harness::runtime;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

use crate::lean;

pub const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
pub const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const CORE: Address = Address::new_from_array([0xC0; 32]);
pub const ADAPTER: Address = Address::new_from_array([0xAD; 32]);
pub const FEED_PROGRAM: Address = Address::new_from_array([0xFE; 32]);
pub const MINT: Address = Address::new_from_array([0x30; 32]);
pub const NOW: i64 = 1_760_000_000;
pub const DECIMALS: u8 = 6;
const FIRST_SLOT: u64 = 100;

pub fn keypair(seed: u8) -> Keypair {
    Keypair::new_from_array([seed; 32])
}

pub fn read(pubkey: Address) -> AccountMeta {
    AccountMeta::new_readonly(pubkey, false)
}

pub fn write(pubkey: Address) -> AccountMeta {
    AccountMeta::new(pubkey, false)
}

pub fn sign(pubkey: Address) -> AccountMeta {
    AccountMeta::new_readonly(pubkey, true)
}

pub struct World {
    pub svm: LiteSVM,
    pub payer: Keypair,
    pub slot: u64,
    /// The first accepted account list of each instruction that Lean wrote.
    pub calls: BTreeMap<String, Vec<AccountMeta>>,
}

impl World {
    pub fn new(profile: &str) -> Self {
        let mut svm = runtime(profile);
        for (id, variable) in [(CORE, "PERPUP_CORE_ELF"), (ADAPTER, "PERPUP_ADAPTER_ELF")] {
            let path = std::env::var(variable).unwrap_or_else(|_| panic!("{variable} names no program"));
            svm.add_program(id, &std::fs::read(path).unwrap()).unwrap();
        }
        let payer = keypair(9);
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        let mut world = World { svm, payer, slot: 0, calls: BTreeMap::new() };
        world.wait(FIRST_SLOT);
        let mut mint = vec![0; lean::size("mint")];
        mint[0] = 1;
        mint[4..36].copy_from_slice(world.payer.pubkey().as_ref());
        mint[lean::offset("mint", "supply")..][..8].copy_from_slice(&u64::MAX.to_le_bytes());
        mint[lean::offset("mint", "decimals")] = DECIMALS;
        mint[lean::offset("mint", "initialized")] = 1;
        world.put(MINT, TOKEN, mint);
        world
    }

    pub fn wait(&mut self, slots: u64) {
        self.slot += slots;
        self.svm.set_sysvar(&Clock { slot: self.slot, unix_timestamp: NOW, ..Clock::default() });
    }

    pub fn put(&mut self, at: Address, owner: Address, data: Vec<u8>) {
        let lamports = self.svm.minimum_balance_for_rent_exemption(data.len());
        self.svm.set_account(at, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    }

    pub fn data(&self, at: Address) -> Vec<u8> {
        self.svm.get_account(&at).unwrap().data
    }

    pub fn token_account(&mut self, at: Address, owner: Address, amount: u64) {
        let offset = |name| lean::offset("tokenAccount", name);
        let mut data = vec![0; lean::size("tokenAccount")];
        data[offset("mint")..][..32].copy_from_slice(MINT.as_ref());
        data[offset("owner")..][..32].copy_from_slice(owner.as_ref());
        data[offset("amount")..][..8].copy_from_slice(&amount.to_le_bytes());
        data[offset("state")] = 1;
        self.put(at, TOKEN, data);
    }

    /// System `CreateAccount`, paid by the payer.
    pub fn create(&self, new: Address, size: usize, owner: Address) -> Instruction {
        let lamports = self.svm.minimum_balance_for_rent_exemption(size);
        let data = [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &(size as u64).to_le_bytes(), owner.as_ref()].concat();
        Instruction::new_with_bytes(SYSTEM, &data, vec![
            AccountMeta::new(self.payer.pubkey(), true),
            AccountMeta::new(new, true),
        ])
    }

    fn transact(&mut self, instructions: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
        self.svm.expire_blockhash();
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let message = Message::new(instructions, Some(&self.payer.pubkey()));
        let transaction = Transaction::new(&all, message, self.svm.latest_blockhash());
        self.svm.send_transaction(transaction).map(drop).map_err(|e| format!("{:?}\n{}", e.err, e.meta.logs.join("\n")))
    }

    /// Sends the data Lean wrote under `name`, after `before`, and keeps the account list.
    pub fn call_after(&mut self, before: &[Instruction], program: Address, name: &str, accounts: Vec<AccountMeta>,
        signers: &[&Keypair]) {
        let call = Instruction { program_id: program, accounts: accounts.clone(), data: lean::data(name) };
        let instructions = [before, &[call]].concat();
        self.transact(&instructions, signers).unwrap_or_else(|e| panic!("{name}: {e}"));
        self.calls.entry(name.to_string()).or_insert(accounts);
    }

    pub fn call(&mut self, name: &str, accounts: Vec<AccountMeta>, signers: &[&Keypair]) {
        self.call_after(&[], CORE, name, accounts, signers);
    }
}
