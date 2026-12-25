// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! `client/fixtures/accounts.json`: what the programs wrote and accepted, for the client's tests.

use std::collections::BTreeMap;

use serde_json::{json, Map, Value};
use solana_address::Address;
use solana_instruction::AccountMeta;

use crate::lean;

/// One account as a program left it, with what every field of it has to be.
pub struct Snapshot {
    pub name: &'static str,
    pub record: &'static str,
    /// Where the record starts in the account.
    pub at: usize,
    pub key: Address,
    pub owner: Address,
    pub data: Vec<u8>,
    pub expected: BTreeMap<String, String>,
}

pub struct Recording {
    pub keys: Vec<(&'static str, Address)>,
    pub calls: BTreeMap<String, Vec<AccountMeta>>,
    pub snapshots: Vec<Snapshot>,
}

fn value(recording: Recording) -> Value {
    let keys: Map<String, Value> = recording.keys.iter().map(|(name, key)| (name.to_string(), json!(key.to_string()))).collect();
    let calls: Map<String, Value> = recording.calls.iter().map(|(name, accounts)| {
        let metas: Vec<Value> = accounts.iter()
            .map(|a| json!({"pubkey": a.pubkey.to_string(), "isSigner": a.is_signer, "isWritable": a.is_writable}))
            .collect();
        (name.clone(), Value::Array(metas))
    }).collect();
    let accounts: Map<String, Value> = recording.snapshots.iter().map(|s| {
        let entry = json!({"record": s.record, "at": s.at, "key": s.key.to_string(), "owner": s.owner.to_string(),
            "data": lean::hex(&s.data), "expected": s.expected});
        (s.name.to_string(), entry)
    }).collect();
    json!({"keys": keys, "calls": calls, "accounts": accounts})
}

/// Every call that Lean wrote was accepted, and the run reproduces the committed fixture.
pub fn check(recording: Recording) {
    let mut written: Vec<&str> = lean::json()["calls"].as_array().unwrap().iter().map(|c| c["name"].as_str().unwrap()).collect();
    written.sort_unstable();
    let accepted: Vec<&str> = recording.calls.keys().map(String::as_str).collect();
    assert_eq!(accepted, written, "every instruction that Lean wrote is accepted by a program");

    let path = format!("{}/accounts.json", lean::FIXTURES);
    let text = serde_json::to_string_pretty(&value(recording)).unwrap() + "\n";
    if std::env::var_os("PERPUP_RECORD").is_some() {
        // The two profiles run side by side and write the same text.
        let part = format!("{path}.{:?}", std::thread::current().id());
        std::fs::write(&part, &text).unwrap();
        std::fs::rename(&part, &path).unwrap();
    } else {
        assert_eq!(std::fs::read_to_string(&path).unwrap(), text, "PERPUP_RECORD=1 rewrites the fixture");
    }
}
