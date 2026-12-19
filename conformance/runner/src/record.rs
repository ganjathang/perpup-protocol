// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Recording: a scenario driver (any LiteSVM test or program) sends its transactions through `send`, which captures
//! the complete pre-state, the transaction and the complete post-state of the selected ones as fixtures.
//!
//! The driver is told what to do through environment variables (set by `conformance-runner record`):
//!   CONFORMANCE_SCENARIO   name of the scenario this process runs
//!   CONFORMANCE_SELECTION  path of the selection file (see `Selection`)
//!   CONFORMANCE_OUT        directory that receives the fixtures (and, in index mode, the index)
//!   CONFORMANCE_ELF_DIR    directory with the executables, and CONFORMANCE_ROLES a JSON object role -> file name
//!   CONFORMANCE_INDEX      if set to 1, capture nothing but write a one-line summary of every transaction
//! Without CONFORMANCE_SCENARIO `send` is a plain pass-through to LiteSVM.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::{Mutex, OnceLock};

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use litesvm::types::TransactionResult;
use litesvm::LiteSVM;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use solana_clock::Clock;
use solana_rent::Rent;
use solana_transaction::versioned::VersionedTransaction;

use crate::exec::{error_info};
use crate::fixture::*;

/// The feature set LiteSVM 0.18.2 enables by default (`LiteSVM::new()`): the features active on Mainnet at its release.
pub const FEATURE_SET: &str = "litesvm-0.18.2-mainnet";

const UPGRADEABLE_LOADER: &str = "BPFLoaderUpgradeab1e11111111111111111111111";
const PROGRAMDATA_METADATA: usize = 45;
const LOOKUP_TABLE_META: usize = 56;

const WELL_KNOWN: &[(&str, &str)] = &[
    ("11111111111111111111111111111111", "system"),
    ("ComputeBudget111111111111111111111111111111", "compute-budget"),
    ("Ed25519SigVerify111111111111111111111111111", "ed25519-precompile"),
    ("AddressLookupTab1e1111111111111111111111111", "address-lookup-table"),
    ("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", "spl-token"),
    ("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", "spl-token-2022"),
    ("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL", "spl-associated-token-account"),
    ("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr", "spl-memo"),
];

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Selection {
    #[serde(rename = "$spdx", default)]
    pub spdx: Vec<String>,
    pub scenarios: Vec<SelEntry>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct SelEntry {
    pub fixture: String,
    pub scenario: String,
    pub ordinal: usize,
    /// Guard against drift: the transaction must have exactly these `role:firstDataByte` instructions and this status.
    pub guard: Guard,
    pub description: String,
    pub rule: String,
    #[serde(default)]
    pub tags: Vec<String>,
    #[serde(default)]
    pub log_markers: Vec<String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Guard {
    pub instructions: Vec<String>,
    pub status: Status,
}

struct State {
    scenario: String,
    index_mode: bool,
    out: PathBuf,
    selection: Vec<SelEntry>,
    role_by_sha: BTreeMap<String, String>,
    next_ordinal: usize,
    index: Vec<serde_json::Value>,
}

fn state() -> &'static Mutex<Option<State>> {
    static S: OnceLock<Mutex<Option<State>>> = OnceLock::new();
    S.get_or_init(|| Mutex::new(State::from_env()))
}

impl State {
    fn from_env() -> Option<State> {
        let scenario = std::env::var("CONFORMANCE_SCENARIO").ok()?;
        let var = |k: &str| std::env::var(k).unwrap_or_else(|_| panic!("conformance recording: {k} is not set"));
        let out = PathBuf::from(var("CONFORMANCE_OUT"));
        let index_mode = std::env::var("CONFORMANCE_INDEX").map(|v| v == "1").unwrap_or(false);
        let selection = if index_mode {
            Vec::new()
        } else {
            let text = std::fs::read_to_string(var("CONFORMANCE_SELECTION")).expect("reading the selection file");
            let sel: Selection = serde_json::from_str(&text).expect("parsing the selection file");
            sel.scenarios.into_iter().filter(|e| e.scenario == scenario).collect()
        };
        let dir = PathBuf::from(var("CONFORMANCE_ELF_DIR"));
        let roles: BTreeMap<String, String> = serde_json::from_str(&var("CONFORMANCE_ROLES")).expect("CONFORMANCE_ROLES is a JSON object");
        let mut role_by_sha = BTreeMap::new();
        for (role, file) in roles {
            let bytes = std::fs::read(dir.join(&file)).unwrap_or_else(|e| panic!("reading {file}: {e}"));
            role_by_sha.insert(sha_hex(&bytes), role);
        }
        std::fs::create_dir_all(&out).expect("creating the output directory");
        Some(State { scenario, index_mode, out, selection, role_by_sha, next_ordinal: 0, index: Vec::new() })
    }
}

pub fn sha_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Sends `tx` to `svm`; when a recording is configured, also captures it.
pub fn send(svm: &mut LiteSVM, tx: impl Into<VersionedTransaction>) -> TransactionResult {
    let tx: VersionedTransaction = tx.into();
    let mut guard = state().lock().unwrap_or_else(|e| e.into_inner());
    let Some(st) = guard.as_mut() else {
        drop(guard);
        return svm.send_transaction(tx);
    };
    let ordinal = st.next_ordinal;
    st.next_ordinal += 1;
    if st.index_mode {
        let summary = summarise(svm, &tx, st);
        let result = svm.send_transaction(tx);
        let (status, error) = match &result {
            Ok(_) => ("success".to_string(), String::new()),
            Err(f) => ("failure".to_string(), format!("{:?}", f.err)),
        };
        st.index.push(serde_json::json!({"scenario": st.scenario, "ordinal": ordinal, "instructions": summary, "status": status, "error": error}));
        let path = st.out.join(format!("index-{}.json", st.scenario.replace("::", "_")));
        std::fs::write(path, serde_json::to_string_pretty(&st.index).unwrap_or_default()).expect("writing the index");
        return result;
    }
    let Some(entry) = st.selection.iter().find(|e| e.ordinal == ordinal).cloned() else {
        drop(guard);
        return svm.send_transaction(tx);
    };
    let (result, fixture) = capture(svm, tx, &entry, st);
    let problems = fixture.validate();
    assert!(problems.is_empty(), "recorded fixture {} is invalid: {problems:?}", entry.fixture);
    let path = st.out.join(format!("{}.json", entry.fixture));
    let mut text = serde_json::to_string_pretty(&fixture).expect("serialising the fixture");
    text.push('\n');
    std::fs::write(path, text).expect("writing the fixture");
    result
}

fn all_keys(svm: &LiteSVM, tx: &VersionedTransaction) -> (Vec<String>, Vec<String>, Vec<Vec<String>>, BTreeSet<usize>) {
    let m = &tx.message;
    let mut keys: Vec<String> = m.static_account_keys().iter().map(|k| k.to_string()).collect();
    let (mut loaded_w, mut loaded_r) = (Vec::new(), Vec::new());
    let mut tables = Vec::new();
    for l in m.address_table_lookups().unwrap_or(&[]) {
        let data = svm.get_account(&l.account_key).map(|a| a.data).unwrap_or_default();
        let list: Vec<String> = data.get(LOOKUP_TABLE_META..).unwrap_or(&[]).chunks(32).filter(|c| c.len() == 32).map(|c| {
            let mut b = [0u8; 32];
            b.copy_from_slice(c);
            solana_address::Address::from(b).to_string()
        }).collect();
        for i in &l.writable_indexes {
            loaded_w.push(list[usize::from(*i)].clone());
        }
        for i in &l.readonly_indexes {
            loaded_r.push(list[usize::from(*i)].clone());
        }
        let mut entry = vec![l.account_key.to_string()];
        entry.extend(list);
        tables.push(entry);
    }
    let writable_from = keys.len();
    let writable_to = writable_from + loaded_w.len();
    keys.extend(loaded_w);
    keys.extend(loaded_r);
    let writable: BTreeSet<usize> = (0..keys.len())
        .filter(|&i| {
            let h = m.header();
            let n_static = m.static_account_keys().len();
            if i < n_static {
                let sigs = usize::from(h.num_required_signatures);
                if i < sigs { i < sigs - usize::from(h.num_readonly_signed_accounts) } else { i < n_static - usize::from(h.num_readonly_unsigned_accounts) }
            } else {
                i >= writable_from && i < writable_to
            }
        })
        .collect();
    let static_keys: Vec<String> = keys[..m.static_account_keys().len()].to_vec();
    (keys, static_keys, tables, writable)
}

/// `role:firstDataByte` per instruction, for the index and the guard.
fn summarise(svm: &LiteSVM, tx: &VersionedTransaction, st: &State) -> Vec<String> {
    let (keys, _, _, _) = all_keys(svm, tx);
    tx.message
        .instructions()
        .iter()
        .map(|ix| {
            let program = &keys[usize::from(ix.program_id_index)];
            let label = program_label(svm, program, st).map(|(l, _)| l).unwrap_or_else(|| program.clone());
            format!("{label}:{}", ix.data.first().map(|b| b.to_string()).unwrap_or_else(|| "-".into()))
        })
        .collect()
}

/// For an executable account: (label, Some(sha256) when the label is a role of the suite).
fn program_label(svm: &LiteSVM, address: &str, st: &State) -> Option<(String, Option<String>)> {
    if let Some((_, name)) = WELL_KNOWN.iter().find(|(a, _)| *a == address) {
        return Some((name.to_string(), None));
    }
    let key = crate::exec::addr(address).ok()?;
    let acc = svm.get_account(&key)?;
    if !acc.executable {
        return None;
    }
    if acc.owner.to_string() == UPGRADEABLE_LOADER && acc.data.len() >= 36 && acc.data[0..4] == [2, 0, 0, 0] {
        let mut pd = [0u8; 32];
        pd.copy_from_slice(&acc.data[4..36]);
        let pd_acc = svm.get_account(&solana_address::Address::from(pd))?;
        let elf = pd_acc.data.get(PROGRAMDATA_METADATA..)?;
        let sha = sha_hex(elf);
        let role = st.role_by_sha.get(&sha)?.clone();
        return Some((role, Some(sha)));
    }
    None
}

fn account_state(svm: &LiteSVM, address: &str) -> Option<AccountState> {
    let a = svm.get_account(&crate::exec::addr(address).ok()?)?;
    if a.lamports == 0 && a.data.is_empty() {
        return None;
    }
    Some(AccountState { address: address.to_string(), lamports: a.lamports.to_string(), owner: a.owner.to_string(), executable: a.executable, data: B64.encode(&a.data) })
}

fn expected_of(address: &str, s: Option<&AccountState>) -> ExpectedAccount {
    match s {
        Some(s) => ExpectedAccount {
            address: address.to_string(),
            exists: true,
            lamports: Some(s.lamports.clone()),
            owner: Some(s.owner.clone()),
            executable: Some(s.executable),
            data: Some(s.data.clone()),
            ignore: Vec::new(),
        },
        None => ExpectedAccount { address: address.to_string(), exists: false, lamports: None, owner: None, executable: None, data: None, ignore: Vec::new() },
    }
}

fn capture(svm: &mut LiteSVM, tx: VersionedTransaction, entry: &SelEntry, st: &State) -> (TransactionResult, Fixture) {
    let (keys, _static_keys, tables, writable) = all_keys(svm, &tx);
    let msg = &tx.message;
    let sigs = usize::from(msg.header().num_required_signatures);
    let instructions: Vec<Instr> = msg
        .instructions()
        .iter()
        .map(|ix| Instr {
            program_id: keys[usize::from(ix.program_id_index)].clone(),
            accounts: ix
                .accounts
                .iter()
                .map(|i| Meta { pubkey: keys[usize::from(*i)].clone(), is_signer: usize::from(*i) < sigs, is_writable: writable.contains(&usize::from(*i)) })
                .collect(),
            data: B64.encode(&ix.data),
        })
        .collect();
    let guard_summary: Vec<String> = msg
        .instructions()
        .iter()
        .map(|ix| {
            let p = &keys[usize::from(ix.program_id_index)];
            let label = program_label(svm, p, st).map(|(l, _)| l).unwrap_or_else(|| p.clone());
            format!("{label}:{}", ix.data.first().map(|b| b.to_string()).unwrap_or_else(|| "-".into()))
        })
        .collect();
    assert_eq!(guard_summary, entry.guard.instructions, "{}: transaction {} of {} is not the one the selection describes", entry.fixture, entry.ordinal, entry.scenario);

    let mut programs: Vec<ProgramRef> = Vec::new();
    let mut assumed: Vec<AssumedProgram> = Vec::new();
    let mut exempt: BTreeSet<String> = RUNTIME_SYSVARS.iter().map(|s| s.to_string()).collect();
    let mut seen = BTreeSet::new();
    let mut candidates: Vec<String> = keys.clone();
    candidates.extend(tables.iter().map(|t| t[0].clone()));
    for k in &candidates {
        if !seen.insert(k.clone()) {
            continue;
        }
        if let Some((label, sha)) = program_label(svm, k, st) {
            exempt.insert(k.clone());
            match sha {
                Some(sha) => programs.push(ProgramRef { role: label, address: k.clone(), reference_sha256: Some(sha) }),
                None => assumed.push(AssumedProgram { address: k.clone(), name: label }),
            }
        } else if let Some(a) = crate::exec::addr(k).ok().and_then(|a| svm.get_account(&a)) {
            assert!(!a.executable, "{}: executable account {k} is neither a role of the suite nor a well-known runtime program", entry.fixture);
        }
    }
    programs.sort_by(|a, b| a.role.cmp(&b.role).then(a.address.cmp(&b.address)));
    assumed.sort_by(|a, b| a.address.cmp(&b.address));

    let fee_payer = keys[0].clone();
    let mut state_keys: BTreeSet<String> = BTreeSet::new();
    for k in &candidates {
        if !exempt.contains(k) {
            state_keys.insert(k.clone());
        }
    }
    let before: BTreeMap<String, Option<AccountState>> = state_keys.iter().map(|k| (k.clone(), account_state(svm, k))).collect();
    let clock: Clock = svm.get_sysvar();
    let rent: Rent = svm.get_sysvar();
    let result = svm.send_transaction(tx.clone());
    let after: BTreeMap<String, Option<AccountState>> = state_keys.iter().map(|k| (k.clone(), account_state(svm, k))).collect();

    let (status, error, logs) = match &result {
        Ok(m) => (Status::Success, None, m.logs.clone()),
        Err(f) => (Status::Failure, Some(error_info(&format!("{:?}", f.err))), f.meta.logs.clone()),
    };
    assert_eq!(status, entry.guard.status, "{}: unexpected result {result:?}", entry.fixture);
    for marker in &entry.log_markers {
        assert!(logs.iter().any(|l| l.contains(marker.as_str())), "{}: log marker {marker:?} not in the logs", entry.fixture);
    }
    let mut expect_accounts = Vec::new();
    let mut unchanged = Vec::new();
    for k in &state_keys {
        if before[k] == after[k] {
            unchanged.push(k.clone());
        } else {
            expect_accounts.push(expected_of(k, after[k].as_ref()));
        }
    }
    let mut signers: Vec<String> = keys[..sigs].to_vec();
    signers.sort();
    let accounts: Vec<AccountState> = before.values().filter_map(|a| a.clone()).collect();
    let fixture = Fixture {
        spdx: vec!["SPDX-License-Identifier: Apache-2.0".into(), "SPDX-FileCopyrightText: 2026 The PerpUp Authors".into()],
        format: FORMAT.into(),
        name: entry.fixture.clone(),
        description: entry.description.clone(),
        kind: Kind::Recorded,
        rule: entry.rule.clone(),
        tags: entry.tags.clone(),
        source: Some(serde_json::json!({"scenario": entry.scenario, "ordinal": entry.ordinal})),
        runtime: Runtime {
            clock: ClockConfig {
                slot: clock.slot.to_string(),
                epoch_start_timestamp: clock.epoch_start_timestamp.to_string(),
                epoch: clock.epoch.to_string(),
                leader_schedule_epoch: clock.leader_schedule_epoch.to_string(),
                unix_timestamp: clock.unix_timestamp.to_string(),
            },
            rent: RentConfig { lamports_per_byte: rent.lamports_per_byte.to_string() },
            feature_set: FEATURE_SET.into(),
            assumed_programs: assumed,
        },
        programs,
        accounts,
        transaction: Transaction {
            version: if tx.message.address_table_lookups().is_some() { "v0".into() } else { "legacy".into() },
            fee_payer,
            signers,
            instructions,
            lookup_tables: tables.into_iter().map(|t| LookupTable { address: t[0].clone(), addresses: t[1..].to_vec() }).collect(),
        },
        expect: Expect { status, error, accounts: expect_accounts, unchanged, log_markers: entry.log_markers.clone() },
    };
    (result, fixture)
}
