// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The accounts of one run, the transactions, and what the programs accepted.

use std::collections::BTreeMap;

use generation_4_harness::{pinned_elf, runtime};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{error::InstructionError, AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_rent::Rent;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;

use crate::lean;
use crate::matcher;

pub const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
pub const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const CORE: Address = Address::new_from_array([0xC0; 32]);
pub const ADAPTER: Address = Address::new_from_array([0xAD; 32]);
pub const FEED_PROGRAM: Address = Address::new_from_array([0xFE; 32]);
pub const QUOTE_FEED_PROGRAM: Address = Address::new_from_array([0xFD; 32]);
const MINT_SEED: u8 = 30;
pub const NOW: i64 = 1_760_000_000;
pub const NATIVE_MINT: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
pub const DECIMALS: u8 = 6;
/// The sizes SPL Token gives its accounts.
pub const TOKEN_ACCOUNT_SIZE: usize = 165;
pub const MINT_SIZE: usize = 82;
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
    /// How each of them was refused without one of its grants: the account's place, the grant and the error.
    pub refusals: BTreeMap<String, Vec<String>>,
}

impl World {
    pub fn new(profile: &str) -> Self {
        let mut svm = runtime(profile);
        for (id, variable) in [(CORE, "PERPUP_CORE_ELF"), (ADAPTER, "PERPUP_ADAPTER_ELF")] {
            svm.add_program(id, &pinned_elf(variable)).unwrap();
        }
        matcher::add(&mut svm);
        // One rent for both profiles: the Token program writes the reserve of a wrapped SOL account into the account.
        svm.set_sysvar(&Rent::default());
        let payer = keypair(9);
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        let mut world = World { svm, payer, slot: 0, calls: BTreeMap::new(), refusals: BTreeMap::new() };
        world.wait(FIRST_SLOT);
        world.make_mint();
        world
    }

    /// The mint, made by the Token program. The payer mints and may freeze.
    fn make_mint(&mut self) {
        let mint = keypair(MINT_SEED);
        assert_eq!(mint.pubkey(), self.mint());
        let create = self.create(mint.pubkey(), MINT_SIZE, TOKEN);
        let payer = self.payer.pubkey();
        let data = [&[20, DECIMALS][..], payer.as_ref(), &[1], payer.as_ref()].concat();
        let init = Instruction::new_with_bytes(TOKEN, &data, vec![write(mint.pubkey())]);
        self.send(&[create, init], &[&mint]);
    }

    pub fn mint(&self) -> Address {
        keypair(MINT_SEED).pubkey()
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

    /// A token account of the mint, made and filled by the Token program.
    pub fn token_account(&mut self, account: &Keypair, owner: Address, amount: u64) {
        let at = account.pubkey();
        let create = self.create(at, TOKEN_ACCOUNT_SIZE, TOKEN);
        let init = Instruction::new_with_bytes(TOKEN, &[&[18][..], owner.as_ref()].concat(), vec![write(at), read(self.mint())]);
        let fill = Instruction::new_with_bytes(TOKEN, &[&[7][..], &amount.to_le_bytes()].concat(), vec![
            write(self.mint()), write(at), sign(self.payer.pubkey()),
        ]);
        self.send(&[create, init, fill], &[account]);
    }

    /// A wrapped SOL account with a delegate and a close authority: every optional field of a token account is set.
    pub fn native_account(&mut self, account: &Keypair, owner: &Keypair, amount: u64, delegated: u64,
        delegate: Address, close: Address) {
        let at = account.pubkey();
        let mut create = self.create(at, TOKEN_ACCOUNT_SIZE, TOKEN);
        let lamports = self.svm.minimum_balance_for_rent_exemption(TOKEN_ACCOUNT_SIZE) + amount;
        create.data[4..12].copy_from_slice(&lamports.to_le_bytes());
        let init = Instruction::new_with_bytes(TOKEN, &[&[18][..], owner.pubkey().as_ref()].concat(),
            vec![write(at), read(NATIVE_MINT)]);
        let approve = Instruction::new_with_bytes(TOKEN, &[&[4][..], &delegated.to_le_bytes()].concat(),
            vec![write(at), read(delegate), sign(owner.pubkey())]);
        // SetAuthority of the kind CloseAccount.
        let authority = Instruction::new_with_bytes(TOKEN, &[&[6, 3, 1][..], close.as_ref()].concat(),
            vec![write(at), sign(owner.pubkey())]);
        self.send(&[create, init, approve, authority], &[account, owner]);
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

    /// Signed by the payer and by whoever of `signers` the instructions ask.
    fn transaction(&self, instructions: &[Instruction], signers: &[&Keypair]) -> Transaction {
        let message = Message::new(instructions, Some(&self.payer.pubkey()));
        let asked = message.signer_keys().into_iter().copied().collect::<Vec<_>>();
        let mut all = vec![&self.payer];
        all.extend(signers.iter().filter(|k| asked.contains(&k.pubkey())));
        Transaction::new(&all, message, self.svm.latest_blockhash())
    }

    fn transact(&mut self, instructions: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
        self.svm.expire_blockhash();
        let transaction = self.transaction(instructions, signers);
        self.svm.send_transaction(transaction).map(drop).map_err(|e| format!("{:?}\n{}", e.err, e.meta.logs.join("\n")))
    }

    pub fn send(&mut self, instructions: &[Instruction], signers: &[&Keypair]) {
        self.transact(instructions, signers).unwrap_or_else(|e| panic!("{e}"));
    }

    /// The program asks for every signature and write that Lean lists: without any one of them it refuses the call, and
    /// for that reason. A missing signature is `MissingRequiredSignature`. A missing write is `InvalidAccountData` from
    /// the upstream program, or `PrivilegeEscalation` when it is a token account that only the Token program writes.
    /// The fee payer signs and is written in every transaction, so it is left out.
    fn needs_every_grant(&mut self, call: &Instruction, name: &str, signers: &[&Keypair]) -> Vec<String> {
        self.svm.expire_blockhash();
        let whole = self.transaction(std::slice::from_ref(call), signers);
        assert!(self.svm.simulate_transaction(whole).is_ok(), "{name}: the whole call");
        let mut refusals = vec![];
        for (i, meta) in call.accounts.iter().enumerate() {
            if meta.pubkey == self.payer.pubkey() {
                continue;
            }
            let token = self.svm.get_account(&meta.pubkey).is_some_and(|a| a.owner == TOKEN && a.data.len() == TOKEN_ACCOUNT_SIZE);
            for (needed, drop_signature) in [(meta.is_signer, true), (meta.is_writable, false)] {
                if !needed {
                    continue;
                }
                let mut less = call.clone();
                let (grant, reason) = if drop_signature {
                    less.accounts[i].is_signer = false;
                    ("signature", InstructionError::MissingRequiredSignature)
                } else {
                    less.accounts[i].is_writable = false;
                    let reason =
                        if token { InstructionError::PrivilegeEscalation } else { InstructionError::InvalidAccountData };
                    ("write", reason)
                };
                let transaction = self.transaction(&[less], signers);
                let refused = self.svm.simulate_transaction(transaction).err().map(|failed| failed.err);
                assert_eq!(refused, Some(TransactionError::InstructionError(0, reason.clone())), "{name}: {i} without {grant}");
                refusals.push(format!("{i} {grant} {reason:?}"));
            }
        }
        refusals
    }

    /// Sends the data Lean wrote under `name`, after `before`, and keeps the account list.
    pub fn call_after(&mut self, before: &[Instruction], program: Address, name: &str, accounts: Vec<AccountMeta>,
        signers: &[&Keypair]) {
        // The first use of a name has the markets that Lean listed it with; later ones may hold more.
        if !self.calls.contains_key(name) {
            let granted: Vec<(bool, bool)> = accounts.iter().map(|a| (a.is_signer, a.is_writable)).collect();
            let listed: Vec<(bool, bool)> = lean::accounts(name).into_iter().map(|a| (a.1, a.2)).collect();
            assert_eq!(granted, listed, "{name}: the accounts that Lean lists");
        }
        // Apart from the call, so that nothing grants the call more than it asks itself.
        if !before.is_empty() {
            self.send(before, signers);
        }
        let call = Instruction { program_id: program, accounts: accounts.clone(), data: lean::data(name) };
        let refusals = self.needs_every_grant(&call, name, signers);
        self.refusals.entry(name.to_string()).or_insert(refusals);
        self.transact(&[call], signers).unwrap_or_else(|e| panic!("{name}: {e}"));
        self.calls.entry(name.to_string()).or_insert(accounts);
    }

    pub fn call(&mut self, name: &str, accounts: Vec<AccountMeta>, signers: &[&Keypair]) {
        self.call_after(&[], CORE, name, accounts, signers);
    }
}
