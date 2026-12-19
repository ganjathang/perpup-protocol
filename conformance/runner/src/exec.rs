// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Executes one fixture in LiteSVM against the given program executables and reports what happened in the
//! adapter-neutral `Outcome` shape. Knows nothing about any particular program.

use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::{v0, AddressLookupTableAccount, Message, VersionedMessage};
use solana_rent::Rent;
use solana_signature::Signature;
use solana_transaction::versioned::VersionedTransaction;

use crate::fixture::{AccountState, ErrorInfo, ExpectedAccount, Fixture, Outcome, OutcomeStatus};

pub fn addr(s: &str) -> Result<Address, String> {
    Address::from_str(s).map_err(|e| format!("bad address {s:?}: {e:?}"))
}

pub fn num(s: &str, what: &str) -> Result<u64, String> {
    s.parse::<u64>().map_err(|e| format!("{what} {s:?} is not a u64: {e}"))
}

pub fn decode(s: &str, what: &str) -> Result<Vec<u8>, String> {
    B64.decode(s).map_err(|e| format!("{what} is not base64: {e}"))
}

/// Instructions of the fixture as the SDK type.
pub fn instructions(f: &Fixture) -> Result<Vec<Instruction>, String> {
    f.transaction
        .instructions
        .iter()
        .map(|ix| {
            let accounts = ix
                .accounts
                .iter()
                .map(|m| {
                    Ok(AccountMeta { pubkey: addr(&m.pubkey)?, is_signer: m.is_signer, is_writable: m.is_writable })
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(Instruction { program_id: addr(&ix.program_id)?, accounts, data: decode(&ix.data, "instruction data")? })
        })
        .collect()
}

/// Every address the transaction can touch that is state (not a sysvar, loaded program or assumed program).
pub fn state_addresses(f: &Fixture) -> BTreeSet<String> {
    let exempt = f.exempt_addresses();
    let mut s = BTreeSet::new();
    let mut add = |a: &str| {
        if !exempt.contains(a) {
            s.insert(a.to_string());
        }
    };
    add(&f.transaction.fee_payer);
    for ix in &f.transaction.instructions {
        add(&ix.program_id);
        for m in &ix.accounts {
            add(&m.pubkey);
        }
    }
    for l in &f.transaction.lookup_tables {
        add(&l.address);
    }
    s
}

fn snapshot(svm: &LiteSVM, address: &str) -> Result<ExpectedAccount, String> {
    match svm.get_account(&addr(address)?) {
        Some(a) if a.lamports > 0 || !a.data.is_empty() => Ok(ExpectedAccount {
            address: address.to_string(),
            exists: true,
            lamports: Some(a.lamports.to_string()),
            owner: Some(a.owner.to_string()),
            executable: Some(a.executable),
            data: Some(B64.encode(&a.data)),
            ignore: Vec::new(),
        }),
        _ => Ok(ExpectedAccount { address: address.to_string(), exists: false, lamports: None, owner: None, executable: None, data: None, ignore: Vec::new() }),
    }
}

/// Maps the Debug rendering of a transaction error to the format's error shape.
pub fn error_info(debug: &str) -> ErrorInfo {
    let name = |s: &str| s.split(|c| c == '(' || c == ' ' || c == '{').next().unwrap_or(s).to_string();
    if let Some(rest) = debug.strip_prefix("InstructionError(") {
        let (idx, inner) = rest.split_once(", ").unwrap_or((rest, ""));
        let inner = inner.strip_suffix(')').unwrap_or(inner);
        let code = inner.strip_prefix("Custom(").and_then(|c| c.strip_suffix(')')).and_then(|c| c.parse().ok());
        return ErrorInfo { scope: "instruction".into(), instruction_index: idx.parse().ok(), kind: name(inner), code };
    }
    ErrorInfo { scope: "transaction".into(), instruction_index: None, kind: name(debug), code: None }
}

pub fn build_svm(f: &Fixture, elfs: &BTreeMap<String, Vec<u8>>) -> Result<LiteSVM, String> {
    let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    let c = &f.runtime.clock;
    svm.set_sysvar(&Clock {
        slot: num(&c.slot, "clock.slot")?,
        epoch_start_timestamp: c.epoch_start_timestamp.parse::<i64>().map_err(|e| format!("clock.epochStartTimestamp: {e}"))?,
        epoch: num(&c.epoch, "clock.epoch")?,
        leader_schedule_epoch: num(&c.leader_schedule_epoch, "clock.leaderScheduleEpoch")?,
        unix_timestamp: c.unix_timestamp.parse::<i64>().map_err(|e| format!("clock.unixTimestamp: {e}"))?,
    });
    let mut rent = Rent::default();
    rent.lamports_per_byte = num(&f.runtime.rent.lamports_per_byte, "rent.lamportsPerByte")?;
    svm.set_sysvar(&rent);
    for a in &f.runtime.assumed_programs {
        let provided = svm.get_account(&addr(&a.address)?).map(|x| x.executable).unwrap_or(false);
        if !provided {
            return Err(format!("the runtime does not provide the assumed program {} ({})", a.name, a.address));
        }
    }
    for p in &f.programs {
        let elf = elfs.get(&p.role).ok_or_else(|| format!("no executable for role {:?}", p.role))?;
        svm.add_program(addr(&p.address)?, elf).map_err(|e| format!("loading role {:?}: {e:?}", p.role))?;
    }
    for a in &f.accounts {
        let account = Account {
            lamports: num(&a.lamports, "lamports")?,
            data: decode(&a.data, "account data")?,
            owner: addr(&a.owner)?,
            executable: a.executable,
            rent_epoch: 0,
        };
        svm.set_account(addr(&a.address)?, account).map_err(|e| format!("setting account {}: {e:?}", a.address))?;
    }
    Ok(svm)
}

/// Compiles the fixture's transaction without signatures (the runner disables signature verification; the
/// fixture names the signers and the runtime treats them as having signed).
pub fn build_transaction(f: &Fixture, svm: &LiteSVM) -> Result<VersionedTransaction, String> {
    let ixs = instructions(f)?;
    let payer = addr(&f.transaction.fee_payer)?;
    let blockhash = svm.latest_blockhash();
    let message = if f.transaction.version == "v0" {
        let tables = f
            .transaction
            .lookup_tables
            .iter()
            .map(|l| Ok(AddressLookupTableAccount { key: addr(&l.address)?, addresses: l.addresses.iter().map(|a| addr(a)).collect::<Result<_, String>>()? }))
            .collect::<Result<Vec<_>, String>>()?;
        VersionedMessage::V0(v0::Message::try_compile(&payer, &ixs, &tables, blockhash).map_err(|e| format!("compiling v0 message: {e:?}"))?)
    } else {
        VersionedMessage::Legacy(Message::new_with_blockhash(&ixs, Some(&payer), &blockhash))
    };
    let n = usize::from(message.header().num_required_signatures);
    Ok(VersionedTransaction { signatures: vec![Signature::default(); n], message })
}

/// Runs the fixture and returns what the runtime did. Errors are problems with the fixture or the set-up, not
/// program failures (those are an `Outcome` with status `failure`).
pub fn execute(f: &Fixture, elfs: &BTreeMap<String, Vec<u8>>) -> Result<Outcome, String> {
    let mut svm = build_svm(f, elfs)?;
    // An address the fixture does not list does not exist; a runtime that supplies one anyway would run another pre-state.
    let declared: BTreeSet<&str> = f.accounts.iter().map(|a| a.address.as_str()).collect();
    for a in state_addresses(f) {
        if !declared.contains(a.as_str()) && svm.get_account(&addr(&a)?).map(|x| x.lamports > 0 || !x.data.is_empty()).unwrap_or(false) {
            return Err(format!("the runtime provides account {a}, which the fixture neither lists in accounts nor declares in assumedPrograms"));
        }
    }
    let tx = build_transaction(f, &svm)?;
    let result = svm.send_transaction(tx);
    let (status, error, logs, cu) = match result {
        Ok(meta) => (OutcomeStatus::Success, None, meta.logs, meta.compute_units_consumed),
        Err(failed) => (OutcomeStatus::Failure, Some(error_info(&format!("{:?}", failed.err))), failed.meta.logs, failed.meta.compute_units_consumed),
    };
    let accounts = state_addresses(f).iter().map(|a| snapshot(&svm, a)).collect::<Result<Vec<_>, _>>()?;
    Ok(Outcome { status, error, accounts, logs, compute_units: Some(cu), reason: None })
}

/// The pre-state of an address as an expected-account record (absent accounts do not exist).
pub fn pre_state(f: &Fixture, address: &str) -> ExpectedAccount {
    match f.accounts.iter().find(|a| a.address == address) {
        Some(AccountState { lamports, owner, executable, data, .. }) => ExpectedAccount {
            address: address.to_string(),
            exists: true,
            lamports: Some(lamports.clone()),
            owner: Some(owner.clone()),
            executable: Some(*executable),
            data: Some(data.clone()),
            ignore: Vec::new(),
        },
        None => ExpectedAccount { address: address.to_string(), exists: false, lamports: None, owner: None, executable: None, data: None, ignore: Vec::new() },
    }
}
