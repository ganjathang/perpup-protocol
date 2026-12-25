// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! `client/fixtures/lean.json`: the layouts, constants and instruction data as Lean wrote them.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use serde_json::Value;
use solana_address::Address;

pub const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/fixtures");

pub fn json() -> &'static Value {
    static LEAN: OnceLock<Value> = OnceLock::new();
    LEAN.get_or_init(|| serde_json::from_str(&std::fs::read_to_string(format!("{FIXTURES}/lean.json")).unwrap()).unwrap())
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect()
}

/// A constant, such as `("core", "K_ZERO")`.
pub fn constant(group: &str, name: &str) -> u64 {
    json()["constants"][group][name].as_str().unwrap_or_else(|| panic!("constant {group}.{name}")).parse().unwrap()
}

fn call(name: &str) -> &'static Value {
    json()["calls"].as_array().unwrap().iter().find(|c| c["name"] == name).unwrap_or_else(|| panic!("call {name}"))
}

pub fn data(name: &str) -> Vec<u8> {
    unhex(call(name)["data"].as_str().unwrap())
}

/// The accounts of a call as Lean lists them: name, signs, is written.
pub fn accounts(name: &str) -> Vec<(&'static str, bool, bool)> {
    call(name)["accounts"].as_array().unwrap().iter()
        .map(|a| (a[0].as_str().unwrap(), a[1].as_bool().unwrap(), a[2].as_bool().unwrap()))
        .collect()
}

/// `client/fixtures/decoded.json`: the recorded records as upstream's own decoders read them.
pub fn decoded(name: &str) -> Option<BTreeMap<String, String>> {
    static DECODED: OnceLock<Value> = OnceLock::new();
    let all = DECODED.get_or_init(|| {
        serde_json::from_str(&std::fs::read_to_string(format!("{FIXTURES}/decoded.json")).unwrap()).unwrap()
    });
    Some(all.get(name)?.as_object().unwrap().iter().map(|(field, value)| {
        let text = value.as_str().unwrap();
        let shown = if text.len() == 64 {
            Address::new_from_array(unhex(text).try_into().unwrap()).to_string()
        } else {
            text.to_string()
        };
        (field.clone(), shown)
    }).collect())
}

pub fn argument(call_name: &str, field: &str) -> u64 {
    call(call_name)["args"][field].as_str().unwrap().parse().unwrap()
}

pub fn key_argument(call_name: &str, field: &str) -> Address {
    Address::new_from_array(unhex(call(call_name)["args"][field].as_str().unwrap()).try_into().unwrap())
}

pub fn size(record: &str) -> usize {
    json()["layouts"][record]["size"].as_u64().unwrap() as usize
}

/// The first four bytes of a record that has a marker.
pub fn marker(record: &str) -> Option<u32> {
    json()["layouts"][record]["marker"].as_u64().map(|m| m as u32)
}

fn place(record: &str, field: &str) -> (&'static str, usize) {
    let entry = &json()["layouts"][record]["fields"][field];
    (entry[0].as_str().unwrap_or_else(|| panic!("field {record}.{field}")), entry[1].as_u64().unwrap() as usize)
}

pub fn offset(record: &str, field: &str) -> usize {
    place(record, field).1
}

fn read(data: &[u8], base: usize, kind: &str, at: usize) -> String {
    let start = base + at;
    let width = match kind {
        "u8" => 1,
        "u16" => 2,
        "u32" => 4,
        "u64" => 8,
        "key" => return Address::new_from_array(data[start..start + 32].try_into().unwrap()).to_string(),
        other => panic!("type {other}"),
    };
    let mut word = [0; 8];
    word[..width].copy_from_slice(&data[start..start + width]);
    u64::from_le_bytes(word).to_string()
}

pub fn number(data: &[u8], base: usize, record: &str, field: &str) -> u64 {
    let (kind, at) = place(record, field);
    read(data, base, kind, at).parse().unwrap()
}

/// Every field of a record that starts at `base`.
pub fn fields(data: &[u8], base: usize, record: &str) -> BTreeMap<String, String> {
    let all = json()["layouts"][record]["fields"].as_object().unwrap();
    all.keys().map(|name| {
        let (kind, at) = place(record, name);
        (name.clone(), read(data, base, kind, at))
    }).collect()
}
