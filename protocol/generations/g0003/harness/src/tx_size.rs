// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Builds, signs and measures a real v0 transaction from an account list in JSON.
//!
//! Lookup tables are created, extended and warmed up through the address lookup table program in
//! the simulator, and the runtime then loads the signed transaction, so a list that cannot be
//! resolved on chain fails here instead of producing a size.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;

use crate::Sim;

/// Largest serialized transaction a cluster accepts.
pub const MAX_TRANSACTION_BYTES: usize = 1_232;
const MAX_COMPUTE_UNITS: u32 = 1_400_000;
const MAX_TABLE_ACCOUNTS: usize = 256;
/// Addresses per extend instruction that fit one legacy transaction.
const EXTEND_CHUNK: usize = 20;
const START_SLOT: u64 = 1_000;
const START_TIME: i64 = 1_760_000_000;

const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const TABLE_PROGRAM: Address = Address::from_str_const("AddressLookupTab1e1111111111111111111111111");
const SYSTEM_PROGRAM: Address = Address::from_str_const("11111111111111111111111111111111");
const SLOT_HASHES: Address = Address::from_str_const("SysvarS1otHashes111111111111111111111111111");

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AccountList {
    pub name: String,
    /// Fee payer; signs even when no instruction lists it.
    pub payer: String,
    pub compute_budget: ComputeBudget,
    #[serde(default)]
    pub lookup_tables: Vec<LookupTable>,
    /// Instructions after the two compute budget instructions, in order.
    pub instructions: Vec<PlannedInstruction>,
    /// Known addresses by account name. Every other name gets an address derived from it.
    #[serde(default)]
    pub addresses: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ComputeBudget {
    pub unit_limit: u32,
    pub unit_price_micro_lamports: u64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LookupTable {
    pub name: String,
    pub accounts: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PlannedInstruction {
    pub name: String,
    pub program: String,
    /// Length of the instruction data including its discriminator.
    pub data_bytes: usize,
    pub accounts: Vec<PlannedAccount>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PlannedAccount {
    pub account: String,
    #[serde(default)]
    pub signer: bool,
    #[serde(default)]
    pub writable: bool,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Measurement {
    pub name: String,
    pub bytes: usize,
    pub limit: usize,
    pub margin: i64,
    pub fits: bool,
    pub signatures: usize,
    pub instructions: usize,
    pub accounts: usize,
    pub static_accounts: usize,
    pub lookup_accounts: usize,
    pub writable_accounts: usize,
    pub lookup_tables: usize,
    /// Table entries that the transaction does not load from a table.
    pub unused_table_accounts: Vec<String>,
}

fn label(kind: &str, name: &str) -> [u8; 32] {
    Sha256::digest(format!("tx-size {kind}: {name}")).into()
}

struct Resolver<'a> {
    list: &'a AccountList,
    signers: BTreeMap<String, Keypair>,
}

impl<'a> Resolver<'a> {
    fn new(list: &'a AccountList) -> Result<Self, String> {
        let names = list.instructions.iter().flat_map(|i| &i.accounts).filter(|a| a.signer).map(|a| &a.account);
        let signers: BTreeMap<String, Keypair> = names.chain([&list.payer])
            .map(|n| (n.clone(), Keypair::new_from_array(label("signer", n)))).collect();
        if let Some(n) = signers.keys().find(|n| list.addresses.contains_key(*n)) {
            return Err(format!("signer {n:?} has a fixed address; its key is needed to sign, so leave it out of `addresses`"));
        }
        let resolver = Self { list, signers };
        let mut seen = BTreeMap::new();
        for name in list.addresses.keys() {
            if let Some(other) = seen.insert(resolver.address(name)?, name) {
                return Err(format!("{other:?} and {name:?} have the same address; use one name per account"));
            }
        }
        Ok(resolver)
    }

    fn address(&self, name: &str) -> Result<Address, String> {
        if let Some(k) = self.signers.get(name) {
            return Ok(k.pubkey());
        }
        match self.list.addresses.get(name) {
            Some(a) => a.parse().map_err(|_| format!("address of {name:?} is not a public key: {a}")),
            None => Ok(Address::new_from_array(label("account", name))),
        }
    }

    fn instructions(&self) -> Result<Vec<Instruction>, String> {
        let budget = &self.list.compute_budget;
        if budget.unit_limit == 0 || budget.unit_limit > MAX_COMPUTE_UNITS {
            return Err(format!("unitLimit {} is outside 1..={MAX_COMPUTE_UNITS}", budget.unit_limit));
        }
        if self.list.instructions.is_empty() {
            return Err("the list has no instructions".into());
        }
        let with_tag = |tag: u8, value: &[u8]| [&[tag], value].concat();
        let mut out = vec![
            Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: with_tag(2, &budget.unit_limit.to_le_bytes()) },
            Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: with_tag(3, &budget.unit_price_micro_lamports.to_le_bytes()) },
        ];
        for i in &self.list.instructions {
            let accounts = i.accounts.iter()
                .map(|a| Ok(AccountMeta { pubkey: self.address(&a.account)?, is_signer: a.signer, is_writable: a.writable }))
                .collect::<Result<_, String>>()?;
            out.push(Instruction { program_id: self.address(&i.program)?, accounts, data: vec![0; i.data_bytes] });
        }
        Ok(out)
    }
}

fn send(sim: &mut Sim, payer: &Keypair, other: &Keypair, instruction: Instruction) -> Result<(), String> {
    sim.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(&[instruction], Some(&payer.pubkey()), &[payer, other], sim.latest_blockhash());
    sim.send_transaction(tx).map(|_| ()).map_err(|e| format!("lookup table setup failed: {:?}", e.err))
}

/// Creates and extends a lookup table on chain. Its entries can be loaded from the next slot on.
fn create_table(sim: &mut Sim, payer: &Keypair, table: &str, addresses: Vec<Address>) -> Result<AddressLookupTableAccount, String> {
    let hashes = sim.get_account(&SLOT_HASHES).ok_or("SlotHashes sysvar is missing")?.data;
    let slot: [u8; 8] = hashes.get(8..16).and_then(|b| b.try_into().ok()).ok_or("SlotHashes sysvar is empty")?;
    let authority = Keypair::new_from_array(label("table authority", table));
    let (key, bump) = Address::find_program_address(&[authority.pubkey().as_ref(), &slot], &TABLE_PROGRAM);
    let accounts = vec![
        AccountMeta::new(key, false),
        AccountMeta::new_readonly(authority.pubkey(), true),
        AccountMeta::new(payer.pubkey(), true),
        AccountMeta::new_readonly(SYSTEM_PROGRAM, false),
    ];
    let create = [&[0u8; 4][..], &slot, &[bump]].concat();
    send(sim, payer, &authority, Instruction { program_id: TABLE_PROGRAM, accounts: accounts.clone(), data: create })?;
    for chunk in addresses.chunks(EXTEND_CHUNK) {
        let mut extend = vec![2u8, 0, 0, 0];
        extend.extend_from_slice(&(chunk.len() as u64).to_le_bytes());
        chunk.iter().for_each(|a| extend.extend_from_slice(a.as_ref()));
        send(sim, payer, &authority, Instruction { program_id: TABLE_PROGRAM, accounts: accounts.clone(), data: extend })?;
    }
    Ok(AddressLookupTableAccount { key, addresses })
}

/// The programs in the list are not deployed, so execution may stop there; every check before
/// execution (signatures, sanitization, table lookups, account locks, fee) has to pass.
fn passes_loading(sim: &Sim, tx: &VersionedTransaction) -> Result<(), String> {
    match sim.simulate_transaction(tx.clone()).map_err(|e| e.err) {
        Ok(_) | Err(TransactionError::ProgramAccountNotFound | TransactionError::InvalidProgramForExecution | TransactionError::InstructionError(..)) => Ok(()),
        Err(e) => Err(format!("the runtime refuses to load the transaction: {e:?}")),
    }
}

pub fn measure(list: &AccountList) -> Result<Measurement, String> {
    build(list, true).map(|(m, _)| m)
}

/// The serialized, signed transaction in addition to its measurement.
pub fn build(list: &AccountList, warm_up_tables: bool) -> Result<(Measurement, Vec<u8>), String> {
    let resolver = Resolver::new(list)?;
    let instructions = resolver.instructions()?;
    let payer = &resolver.signers[&list.payer];
    let mut sim = Sim::new("baseline");
    sim.set_clock(START_SLOT, START_TIME);
    sim.airdrop(&payer.pubkey(), 100_000_000_000);

    let mut tables = vec![];
    for table in &list.lookup_tables {
        if table.accounts.is_empty() || table.accounts.len() > MAX_TABLE_ACCOUNTS {
            return Err(format!("lookup table {:?} has {} accounts, allowed are 1 to {MAX_TABLE_ACCOUNTS}", table.name, table.accounts.len()));
        }
        if table.accounts.iter().collect::<BTreeSet<_>>().len() != table.accounts.len() {
            return Err(format!("lookup table {:?} lists an account twice", table.name));
        }
        let addresses = table.accounts.iter().map(|n| resolver.address(n)).collect::<Result<_, _>>()?;
        tables.push(create_table(&mut sim, payer, &table.name, addresses)?);
    }
    if warm_up_tables {
        sim.set_clock(START_SLOT + 1, START_TIME);
    }

    let message = v0::Message::try_compile(&payer.pubkey(), &instructions, &tables, sim.latest_blockhash()).map_err(|e| format!("compile: {e}"))?;
    let signers: Vec<&Keypair> = resolver.signers.values().collect();
    let tx = VersionedTransaction::try_new(VersionedMessage::V0(message.clone()), &signers).map_err(|e| format!("sign: {e}"))?;
    let wire = wincode::serialize(&tx).map_err(|e| format!("serialize: {e}"))?;
    passes_loading(&sim, &tx)?;

    let loaded = |writable: bool| -> usize {
        message.address_table_lookups.iter().map(|l| if writable { l.writable_indexes.len() } else { l.readonly_indexes.len() }).sum()
    };
    let header = &message.header;
    let static_accounts = message.account_keys.len();
    let read_only = usize::from(header.num_readonly_signed_accounts) + usize::from(header.num_readonly_unsigned_accounts);
    let unused_table_accounts = list.lookup_tables.iter().zip(&tables).flat_map(|(planned, table)| {
        let used: BTreeSet<u8> = message.address_table_lookups.iter().filter(|l| l.account_key == table.key)
            .flat_map(|l| l.writable_indexes.iter().chain(&l.readonly_indexes).copied()).collect();
        planned.accounts.iter().enumerate().filter(move |(i, _)| !used.contains(&(*i as u8)))
            .map(|(_, n)| format!("{}: {n}", planned.name))
    }).collect();
    let measurement = Measurement {
        name: list.name.clone(),
        bytes: wire.len(),
        limit: MAX_TRANSACTION_BYTES,
        margin: MAX_TRANSACTION_BYTES as i64 - wire.len() as i64,
        fits: wire.len() <= MAX_TRANSACTION_BYTES,
        signatures: tx.signatures.len(),
        instructions: message.instructions.len(),
        accounts: static_accounts + loaded(true) + loaded(false),
        static_accounts,
        lookup_accounts: loaded(true) + loaded(false),
        writable_accounts: static_accounts - read_only + loaded(true),
        lookup_tables: message.address_table_lookups.len(),
        unused_table_accounts,
    };
    Ok((measurement, wire))
}
