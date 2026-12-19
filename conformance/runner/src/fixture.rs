// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The fixture format (see conformance/FORMAT.md). Every type rejects unknown fields so that a typo can never turn
//! an assertion into a no-op. Integers that can exceed 2^53 are decimal strings; binary data is standard base64.

use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use solana_address::Address;

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use serde::{Deserialize, Serialize};

const LOOKUP_TABLE_META: usize = 56;

pub const FORMAT: &str = "perpup-conformance/1";

/// Runtime-provided accounts: the runner builds them from `runtime`, so they are neither state nor assertions.
pub const RUNTIME_SYSVARS: &[&str] = &[
    "SysvarC1ock11111111111111111111111111111111",
    "SysvarRent111111111111111111111111111111111",
    "Sysvar1nstructions1111111111111111111111111",
    "SysvarEpochSchedu1e111111111111111111111111",
    "SysvarS1otHashes111111111111111111111111111",
    "SysvarStakeHistory1111111111111111111111111",
    "SysvarRecentB1ockHashes11111111111111111111",
    "SysvarEpochRewards1111111111111111111111111",
    "SysvarLastRestartS1ot1111111111111111111111",
    "SysvarS1otHistory11111111111111111111111111",
    "SysvarFees111111111111111111111111111111111",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Recorded,
    Specification,
    Upstream,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Fixture {
    #[serde(rename = "$spdx", default, skip_serializing_if = "Vec::is_empty")]
    pub spdx: Vec<String>,
    pub format: String,
    pub name: String,
    pub description: String,
    pub kind: Kind,
    pub rule: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tags: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<serde_json::Value>,
    pub runtime: Runtime,
    pub programs: Vec<ProgramRef>,
    pub accounts: Vec<AccountState>,
    pub transaction: Transaction,
    pub expect: Expect,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Runtime {
    pub clock: ClockConfig,
    pub rent: RentConfig,
    pub feature_set: String,
    pub assumed_programs: Vec<AssumedProgram>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct ClockConfig {
    pub slot: String,
    pub epoch_start_timestamp: String,
    pub epoch: String,
    pub leader_schedule_epoch: String,
    pub unix_timestamp: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct RentConfig {
    pub lamports_per_byte: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct AssumedProgram {
    pub address: String,
    pub name: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct ProgramRef {
    pub role: String,
    pub address: String,
    #[serde(default, deserialize_with = "present_hash", skip_serializing_if = "Option::is_none")]
    pub reference_sha256: Option<String>,
}

// Missing and explicit null have different meanings in the fixture schema.
fn present_hash<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<String>, D::Error> {
    String::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UpstreamSource<'a> {
    commit: &'a str,
    generator: &'a str,
    vector: &'a str,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct AccountState {
    pub address: String,
    pub lamports: String,
    pub owner: String,
    pub executable: bool,
    pub data: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Transaction {
    pub version: String,
    pub fee_payer: String,
    pub signers: Vec<String>,
    pub instructions: Vec<Instr>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lookup_tables: Vec<LookupTable>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Instr {
    pub program_id: String,
    pub accounts: Vec<Meta>,
    pub data: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Meta {
    pub pubkey: String,
    pub is_signer: bool,
    pub is_writable: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct LookupTable {
    pub address: String,
    pub addresses: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    Success,
    Failure,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct ErrorInfo {
    pub scope: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instruction_index: Option<u32>,
    #[serde(rename = "type")]
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub code: Option<u32>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Expect {
    pub status: Status,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<ErrorInfo>,
    pub accounts: Vec<ExpectedAccount>,
    pub unchanged: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub log_markers: Vec<String>,
}

/// `exists: false` asserts that the account does not exist (or was closed); otherwise all four fields are required.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct ExpectedAccount {
    pub address: String,
    pub exists: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lamports: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub executable: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<String>,
    /// Byte ranges of `data` the fixture deliberately does not assert (a field the source of the fixture leaves unspecified).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ignore: Vec<IgnoreRange>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct IgnoreRange {
    pub offset: usize,
    pub length: usize,
    pub reason: String,
}

/// What an execution (LiteSVM or an adapter) reports: the shape an adapter prints on standard output.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Outcome {
    pub status: OutcomeStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<ErrorInfo>,
    #[serde(default)]
    pub accounts: Vec<ExpectedAccount>,
    #[serde(default)]
    pub logs: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compute_units: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum OutcomeStatus {
    Success,
    Failure,
    /// The adapter does not model this fixture; the runner reports it as skipped, never as passed.
    Unsupported,
}

/// Failures the runtime raises from resources and set-up, not from a rule of a program: a fixture expecting one
/// passes for any loadable candidate, so it is not a conformance fixture. Mirrored in tools/conformance/format.mjs.
pub const RUNTIME_RESOURCE_ERRORS: &[&str] = &[
    "ComputationalBudgetExceeded",
    "ProgramFailedToComplete",
    "ProgramFailedToCompile",
    "ProgramEnvironmentSetupFailure",
    "CallDepth",
    "MaxInstructionTraceLengthExceeded",
    "MaxAccountsDataAllocationsExceeded",
    "BuiltinProgramsMustConsumeComputeUnits",
    "ReentrancyNotAllowed",
];

/// The runtime feature set the runner can provide (LiteSVM's default); any other name is refused rather than ignored.
pub const SUPPORTED_FEATURE_SET: &str = "litesvm-0.18.2-mainnet";

fn is_address(s: &str) -> bool {
    Address::from_str(s).is_ok()
}

fn is_u64(s: &str) -> bool {
    !(s.len() > 1 && s.starts_with('0')) && s.parse::<u64>().is_ok()
}

fn is_i64(s: &str) -> bool {
    let digits = s.strip_prefix('-').unwrap_or(s);
    !(digits.len() > 1 && digits.starts_with('0')) && !s.is_empty() && s.parse::<i64>().is_ok()
}

fn b64_len(s: &str) -> Option<usize> {
    let bytes = B64.decode(s).ok()?;
    (B64.encode(&bytes) == s).then_some(bytes.len())
}

fn hex(s: &str, len: usize) -> bool {
    s.len() == len && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn source_path(s: &str) -> bool {
    s.split('/').all(|part| {
        let valid = |b: u8| b.is_ascii_alphanumeric() || b == b'-' || b == b'_';
        let mut bytes = part.bytes();
        bytes.next().is_some_and(valid) && bytes.all(|b| valid(b) || b == b'.')
    })
}

impl Fixture {
    /// Static rules that make an assertion impossible to satisfy vacuously, and the encodings. Returns every
    /// problem found. The Node validator (tools/conformance/format.mjs) applies the same rules.
    pub fn validate(&self) -> Vec<String> {
        let mut p = Vec::new();
        if self.format != FORMAT {
            p.push(format!("format is {:?}, expected {FORMAT:?}", self.format));
        }
        if self.name.is_empty() || self.description.is_empty() || self.rule.is_empty() {
            p.push("name, description and rule must not be empty".into());
        }
        if self.kind == Kind::Upstream {
            match self.source.as_ref().map(UpstreamSource::deserialize) {
                Some(Ok(s)) => {
                    if !hex(s.commit, 40) {
                        p.push("source.commit must be a full lowercase Git commit hash".into());
                    }
                    for (key, value) in [("generator", s.generator), ("vector", s.vector)] {
                        if !source_path(value) {
                            p.push(format!("source.{key} must be a repository-relative path"));
                        }
                    }
                }
                Some(Err(e)) => p.push(format!("invalid upstream source: {e}")),
                None => p.push("an upstream fixture needs source provenance".into()),
            }
        }
        let c = &self.runtime.clock;
        for (k, v) in [("slot", &c.slot), ("epoch", &c.epoch), ("leaderScheduleEpoch", &c.leader_schedule_epoch), ("rent.lamportsPerByte", &self.runtime.rent.lamports_per_byte)] {
            if !is_u64(v) {
                p.push(format!("runtime {k} must be a decimal string below 2^64"));
            }
        }
        for (k, v) in [("epochStartTimestamp", &c.epoch_start_timestamp), ("unixTimestamp", &c.unix_timestamp)] {
            if !is_i64(v) {
                p.push(format!("runtime.clock.{k} must be a decimal string of an i64"));
            }
        }
        if self.runtime.feature_set != SUPPORTED_FEATURE_SET {
            p.push(format!("runtime.featureSet {:?} is not one the runner provides ({SUPPORTED_FEATURE_SET:?})", self.runtime.feature_set));
        }
        for a in &self.runtime.assumed_programs {
            if !is_address(&a.address) || a.name.is_empty() {
                p.push(format!("runtime.assumedPrograms entry {:?} is malformed", a.address));
            }
        }
        for pr in &self.programs {
            if pr.role.is_empty() || !is_address(&pr.address) {
                p.push(format!("programs entry {:?} needs a role and an address", pr.role));
            }
            let hash_ok = match self.kind {
                Kind::Upstream => pr.reference_sha256.is_none(),
                _ => pr.reference_sha256.as_deref().is_some_and(|s| hex(s, 64)),
            };
            if !hash_ok {
                p.push(format!("programs entry {:?}: referenceSha256 must be absent for upstream fixtures and 64 lowercase hex digits otherwise", pr.role));
            }
        }
        if self.programs.is_empty() {
            p.push("programs is empty".into());
        }
        let exempt = self.exempt_addresses();
        let mut pre: BTreeMap<&str, &AccountState> = BTreeMap::new();
        for a in &self.accounts {
            if !is_address(&a.address) || !is_address(&a.owner) || !is_u64(&a.lamports) || b64_len(&a.data).is_none() {
                p.push(format!("accounts entry {:?} has a malformed address, owner, lamports or data", a.address));
            }
            if pre.insert(&a.address, a).is_some() {
                p.push(format!("accounts lists {} twice", a.address));
            }
            if exempt.contains(a.address.as_str()) {
                p.push(format!("accounts: {} is provided by the runtime or is a program and cannot be state", a.address));
            }
        }
        let t = &self.transaction;
        if t.instructions.is_empty() {
            p.push("transaction has no instructions".into());
        }
        if t.version != "legacy" && t.version != "v0" {
            p.push(format!("transaction.version is {:?}", t.version));
        }
        if t.version == "legacy" && !t.lookup_tables.is_empty() {
            p.push("a legacy transaction cannot use lookup tables".into());
        }
        let mut signers: BTreeSet<&str> = BTreeSet::new();
        signers.insert(&t.fee_payer);
        let mut touched: BTreeSet<&str> = BTreeSet::new();
        touched.insert(&t.fee_payer);
        for ix in &t.instructions {
            touched.insert(&ix.program_id);
            if !is_address(&ix.program_id) || b64_len(&ix.data).is_none() {
                p.push(format!("instruction of {:?} has a malformed program id or data", ix.program_id));
            }
            for m in &ix.accounts {
                touched.insert(&m.pubkey);
                if !is_address(&m.pubkey) {
                    p.push(format!("account meta {:?} is not an address", m.pubkey));
                }
                if m.is_signer {
                    signers.insert(&m.pubkey);
                }
            }
        }
        let declared: BTreeSet<&str> = t.signers.iter().map(String::as_str).collect();
        if signers != declared || declared.len() != t.signers.len() {
            p.push("transaction.signers must be exactly the fee payer plus every account marked isSigner, without duplicates".into());
        }
        if !is_address(&t.fee_payer) {
            p.push("transaction.feePayer is not an address".into());
        }
        for lut in &t.lookup_tables {
            touched.insert(&lut.address);
            match pre.get(lut.address.as_str()).and_then(|a| B64.decode(&a.data).ok()) {
                None => p.push(format!("lookup table {} must be an account of the pre-state", lut.address)),
                Some(data) => {
                    let listed: Vec<String> = data.get(LOOKUP_TABLE_META..).unwrap_or(&[]).chunks(32).filter(|c| c.len() == 32).map(|c| {
                        let mut b = [0u8; 32];
                        b.copy_from_slice(c);
                        Address::from(b).to_string()
                    }).collect();
                    if listed != lut.addresses {
                        p.push(format!("lookup table {} does not list the addresses its account data holds", lut.address));
                    }
                }
            }
        }
        let role_addresses: BTreeSet<&str> = self.programs.iter().map(|r| r.address.as_str()).collect();
        if !t.instructions.iter().any(|ix| role_addresses.contains(ix.program_id.as_str())) {
            p.push("no instruction of the transaction invokes a program under test (a role)".into());
        }
        let mut covered: BTreeSet<&str> = BTreeSet::new();
        for a in &self.expect.accounts {
            if !covered.insert(&a.address) {
                p.push(format!("expect.accounts lists {} twice", a.address));
            }
            let full = a.lamports.is_some() && a.owner.is_some() && a.executable.is_some() && a.data.is_some();
            let none = a.lamports.is_none() && a.owner.is_none() && a.executable.is_none() && a.data.is_none();
            if a.exists && !full {
                p.push(format!("expect.accounts {}: an existing account needs lamports, owner, executable and data", a.address));
            }
            if !a.exists && (!none || !a.ignore.is_empty()) {
                p.push(format!("expect.accounts {}: exists is false but fields are present", a.address));
            }
            if a.exists && full {
                let ok = a.lamports.as_deref().map(is_u64).unwrap_or(false) && a.owner.as_deref().map(is_address).unwrap_or(false);
                if !ok || a.data.as_deref().and_then(b64_len).is_none() {
                    p.push(format!("expect.accounts {}: malformed lamports, owner or data", a.address));
                }
            }
            if !a.ignore.is_empty() && self.kind != Kind::Specification {
                p.push(format!("expect.accounts {}: only a specification fixture may leave bytes unasserted", a.address));
            }
            let len = a.data.as_deref().and_then(b64_len).unwrap_or(0);
            let mut end = 0;
            let mut ranges: Vec<&IgnoreRange> = a.ignore.iter().collect();
            ranges.sort_by_key(|r| r.offset);
            for r in ranges {
                if r.length == 0 || r.reason.trim().is_empty() || r.offset < end || r.offset + r.length > len {
                    p.push(format!("expect.accounts {}: ignore range at {} is empty, overlaps, lies outside the data or has no reason", a.address, r.offset));
                }
                end = r.offset + r.length;
            }
        }
        for u in &self.expect.unchanged {
            if !is_address(u) {
                p.push(format!("expect.unchanged {u:?} is not an address"));
            }
            if !covered.insert(u) {
                p.push(format!("{u} is both asserted and unchanged, or listed twice"));
            }
        }
        for a in touched {
            if !exempt.contains(a) && !covered.contains(a) {
                p.push(format!("account {a} is used by the transaction but is neither in expect.accounts nor in expect.unchanged"));
            }
        }
        for c in &covered {
            if exempt.contains(*c) {
                p.push(format!("{c} is provided by the runtime or is a program and cannot be asserted as state"));
            }
        }
        match (self.expect.status, &self.expect.error) {
            (Status::Failure, None) => p.push("a failure fixture needs expect.error".into()),
            (Status::Success, Some(_)) => p.push("a success fixture must not have expect.error".into()),
            (Status::Failure, Some(e)) => {
                let program = e.instruction_index.and_then(|i| t.instructions.get(i as usize)).map(|ix| ix.program_id.as_str());
                if e.scope != "instruction" || program.map(|pg| !role_addresses.contains(pg)).unwrap_or(true) {
                    p.push("a failure must be an instruction error of an instruction that invokes a program under test: a refusal of the runtime itself (a transaction error, a precompile) passes for any candidate".into());
                }
                if RUNTIME_RESOURCE_ERRORS.contains(&e.kind.as_str()) {
                    p.push(format!("{} is a resource or set-up failure of the runtime, not a refusal by a program", e.kind));
                }
                if e.kind == "Custom" && e.code.is_none() || e.kind != "Custom" && e.code.is_some() {
                    p.push("expect.error.code belongs to, and only to, a Custom error".into());
                }
            }
            _ => {}
        }
        if self.expect.status == Status::Success && self.expect.accounts.is_empty() {
            p.push("a success fixture must assert at least the fee payer in expect.accounts".into());
        }
        p
    }

    /// Addresses the runner provides itself: sysvars, loaded programs and assumed programs.
    pub fn exempt_addresses(&self) -> BTreeSet<&str> {
        let mut s: BTreeSet<&str> = RUNTIME_SYSVARS.iter().copied().collect();
        for pr in &self.programs {
            s.insert(&pr.address);
        }
        for a in &self.runtime.assumed_programs {
            s.insert(&a.address);
        }
        s
    }
}
