// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The pinned Core and OracleAdapter against what Lean says about them. Every call sends the instruction data that
//! Lean encoded, every field is read at the place Lean names, and the accounts and account lists that the programs
//! accepted are recorded for the client's tests.
//!
//! PERPUP_CORE_ELF and PERPUP_ADAPTER_ELF name the two programs. PERPUP_RECORD=1 rewrites the client fixture;
//! without it the run must reproduce the committed one.

#[path = "agreement/expected.rs"]
mod expected;
#[path = "agreement/lean.rs"]
mod lean;
#[path = "agreement/matcher.rs"]
mod matcher;
#[path = "agreement/oracle.rs"]
mod oracle;
#[path = "agreement/record.rs"]
mod record;
#[path = "agreement/scenario.rs"]
mod scenario;
#[path = "agreement/world.rs"]
mod world;

#[test]
fn baseline_runtime() {
    record::check(scenario::run("baseline"));
}

#[test]
fn direct_mapping_runtime() {
    record::check(scenario::run("direct-mapping"));
}
