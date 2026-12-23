// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The size tool on the committed account list.

use generation_3_harness::tx_size::{build, measure, AccountList, PlannedAccount, MAX_TRANSACTION_BYTES};
use solana_transaction::versioned::VersionedTransaction;

fn list(name: &str) -> AccountList {
    let path = format!("{}/accounts/{name}.json", env!("CARGO_MANIFEST_DIR"));
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}
fn graduation() -> AccountList { list("graduation") }
fn account(name: String) -> PlannedAccount {
    PlannedAccount { account: name, signer: false, writable: true }
}

#[test]
fn a_small_graduation_fits_with_its_table() {
    let m = measure(&graduation()).unwrap();
    assert_eq!((m.bytes, m.margin, m.fits), (954, 278, true));
    assert_eq!((m.accounts, m.static_accounts, m.lookup_accounts, m.writable_accounts), (35, 22, 13, 19));
    assert_eq!((m.signatures, m.instructions, m.lookup_tables), (1, 4, 1));
    assert!(m.unused_table_accounts.is_empty());
}

#[test]
fn the_specified_graduation_has_the_specified_size() {
    let m = measure(&list("graduation-r1")).unwrap();
    assert_eq!((m.bytes, m.margin, m.fits), (1_072, 160, true));
    assert_eq!((m.accounts, m.static_accounts, m.lookup_accounts, m.writable_accounts), (37, 24, 13, 20));
    assert_eq!((m.signatures, m.instructions, m.lookup_tables), (1, 5, 1));
    assert!(m.unused_table_accounts.is_empty());
}

#[test]
fn the_same_list_without_a_table_is_too_large() {
    let mut list = graduation();
    list.lookup_tables.clear();
    let m = measure(&list).unwrap();
    assert_eq!((m.bytes, m.margin, m.fits), (1_323, -91, false));
}

#[test]
fn the_limit_itself_fits_and_one_more_byte_does_not() {
    let mut list = graduation();
    let spare = MAX_TRANSACTION_BYTES - measure(&list).unwrap().bytes;
    // the length prefix of the data grows by one byte above 127 bytes of data
    list.instructions[0].data_bytes += spare - 1;
    let m = measure(&list).unwrap();
    assert_eq!((m.bytes, m.fits), (MAX_TRANSACTION_BYTES, true));
    list.instructions[0].data_bytes += 1;
    let m = measure(&list).unwrap();
    assert_eq!((m.bytes, m.fits), (MAX_TRANSACTION_BYTES + 1, false));
}

#[test]
fn an_account_outside_the_table_costs_33_bytes_and_one_inside_2() {
    let base = measure(&graduation()).unwrap().bytes;
    let mut list = graduation();
    list.instructions[0].accounts.push(account("extra escrow".into()));
    assert_eq!(measure(&list).unwrap().bytes, base + 33);
    list.lookup_tables[0].accounts.push("extra escrow".into());
    assert_eq!(measure(&list).unwrap().bytes, base + 2);
}

#[test]
fn the_bytes_are_a_signed_transaction() {
    let (m, wire) = build(&graduation(), true).unwrap();
    assert_eq!(wire.len(), m.bytes);
    let tx: VersionedTransaction = wincode::deserialize(&wire).unwrap();
    assert!(tx.signatures.iter().all(|s| s.as_ref() != [0u8; 64]));
    assert_eq!(wincode::serialize(&tx).unwrap(), wire);
}

#[test]
fn a_table_that_is_not_active_yet_is_refused() {
    let error = build(&graduation(), false).unwrap_err();
    assert!(error.contains("InvalidAddressLookupTableIndex"), "{error}");
}

#[test]
fn too_many_accounts_are_refused_even_when_the_bytes_fit() {
    let mut list = graduation();
    for i in 0..100 {
        list.instructions[0].accounts.push(account(format!("filler {i}")));
        list.lookup_tables[0].accounts.push(format!("filler {i}"));
    }
    let error = measure(&list).unwrap_err();
    assert!(error.contains("TooManyAccountLocks"), "{error}");
}

#[test]
fn lists_that_cannot_be_built_are_errors() {
    let mut list = graduation();
    list.compute_budget.unit_limit = 0;
    assert!(measure(&list).unwrap_err().contains("unitLimit"));

    let mut list = graduation();
    list.addresses.insert(list.payer.clone(), "11111111111111111111111111111111".into());
    assert!(measure(&list).unwrap_err().contains("needed to sign"));

    let mut list = graduation();
    for name in ["Token", "Core"] { list.addresses.insert(name.into(), "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA".into()); }
    assert!(measure(&list).unwrap_err().contains("same address"));

    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/accounts/graduation.json")).unwrap();
    assert!(serde_json::from_str::<AccountList>(&text.replacen("\"writable\"", "\"writeable\"", 1)).is_err(), "a misspelled field is an error");
    assert!(serde_json::from_str::<AccountList>(&text.replacen("\"computeBudget\"", "\"budget\"", 1)).is_err(), "the compute budget is required");
}
