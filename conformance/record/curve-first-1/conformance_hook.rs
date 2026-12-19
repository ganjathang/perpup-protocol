// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Recording hook, copied into the LiteSVM harness of the generation by record.sh. It routes every transaction of the
// existing tests through the generic recorder of conformance/runner and replaces random keypairs by keypairs derived
// from the scenario name and a counter, so that two recordings of the same scenario produce identical fixtures.
use litesvm::types::TransactionResult;
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_keypair::Keypair;
use solana_transaction::versioned::VersionedTransaction;
use std::sync::atomic::{AtomicU64, Ordering};

static KEYPAIRS: AtomicU64 = AtomicU64::new(0);

pub(crate) fn send(svm: &mut LiteSVM, tx: impl Into<VersionedTransaction>) -> TransactionResult {
    conformance_runner::record::send(svm, tx)
}

pub(crate) fn keypair() -> Keypair {
    let scenario = std::env::var("CONFORMANCE_SCENARIO").unwrap_or_default();
    let n = KEYPAIRS.fetch_add(1, Ordering::SeqCst);
    let mut h = Sha256::new();
    h.update(b"perpup conformance keypair");
    h.update(scenario.as_bytes());
    h.update(n.to_le_bytes());
    Keypair::new_from_array(h.finalize().into())
}
