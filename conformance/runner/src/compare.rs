// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Compares an `Outcome` with a fixture's expectation and the pre-state, and reports every difference.

use std::collections::{BTreeMap, BTreeSet};

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use serde::Serialize;

use crate::exec::pre_state;
use crate::fixture::{ExpectedAccount, Fixture, Outcome, OutcomeStatus, Status};

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Diff {
    pub account: Option<String>,
    pub field: String,
    pub offset: Option<usize>,
    pub expected: String,
    pub actual: String,
}

/// Counts of what was compared, so a report shows how much a pass actually asserted.
#[derive(Debug, Clone, Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Asserted {
    pub accounts: usize,
    pub unchanged: usize,
    pub data_bytes: usize,
    pub ignored_bytes: usize,
    pub log_markers: usize,
}

const MAX_RUNS: usize = 8;
const PREVIEW: usize = 24;

fn hex(b: &[u8]) -> String {
    let mut s: String = b.iter().take(PREVIEW).map(|x| format!("{x:02x}")).collect();
    if b.len() > PREVIEW {
        s.push('…');
    }
    s
}

fn diff(account: &str, field: &str, expected: impl ToString, actual: impl ToString) -> Diff {
    Diff { account: Some(account.to_string()), field: field.to_string(), offset: None, expected: expected.to_string(), actual: actual.to_string() }
}

fn compare_data(account: &str, expected: &[u8], actual: &[u8], out: &mut Vec<Diff>) {
    if expected.len() != actual.len() {
        out.push(diff(account, "data.length", expected.len(), actual.len()));
    }
    let n = expected.len().min(actual.len());
    let mut i = 0;
    let mut runs = 0;
    while i < n {
        if expected[i] == actual[i] {
            i += 1;
            continue;
        }
        let start = i;
        while i < n && expected[i] != actual[i] {
            i += 1;
        }
        runs += 1;
        if runs <= MAX_RUNS {
            out.push(Diff {
                account: Some(account.to_string()),
                field: "data".into(),
                offset: Some(start),
                expected: hex(&expected[start..i]),
                actual: hex(&actual[start..i]),
            });
        } else if runs == MAX_RUNS + 1 {
            out.push(diff(account, "data", "more differing runs follow", "…"));
        }
    }
}

fn compare_account(want: &ExpectedAccount, got: &ExpectedAccount, out: &mut Vec<Diff>, asserted: &mut Asserted) {
    let a = &want.address;
    asserted.accounts += 1;
    if want.exists != got.exists {
        out.push(diff(a, "exists", want.exists, got.exists));
        return;
    }
    if !want.exists {
        return;
    }
    if want.lamports != got.lamports {
        out.push(diff(a, "lamports", want.lamports.as_deref().unwrap_or("-"), got.lamports.as_deref().unwrap_or("-")));
    }
    if want.owner != got.owner {
        out.push(diff(a, "owner", want.owner.as_deref().unwrap_or("-"), got.owner.as_deref().unwrap_or("-")));
    }
    if want.executable != got.executable {
        out.push(diff(a, "executable", format!("{:?}", want.executable), format!("{:?}", got.executable)));
    }
    let (w, g) = (want.data.as_deref().unwrap_or(""), got.data.as_deref().unwrap_or(""));
    match (B64.decode(w), B64.decode(g)) {
        (Ok(mut w), Ok(mut g)) => {
            for r in &want.ignore {
                let end = (r.offset + r.length).min(w.len()).min(g.len());
                if r.offset < end {
                    w[r.offset..end].fill(0);
                    g[r.offset..end].fill(0);
                }
                asserted.ignored_bytes += r.length;
            }
            asserted.data_bytes += w.len().saturating_sub(want.ignore.iter().map(|r| r.length).sum::<usize>());
            compare_data(a, &w, &g, out);
        }
        _ => out.push(diff(a, "data", "valid base64", "invalid base64")),
    }
}

/// Every difference between what the fixture expects and what the execution reported.
pub fn compare(f: &Fixture, o: &Outcome) -> (Vec<Diff>, Asserted) {
    let mut out = Vec::new();
    let mut asserted = Asserted::default();
    let expect = &f.expect;
    let status = match o.status {
        OutcomeStatus::Success => Some(Status::Success),
        OutcomeStatus::Failure => Some(Status::Failure),
        OutcomeStatus::Unsupported => None,
    };
    if status != Some(expect.status) {
        out.push(Diff { account: None, field: "status".into(), offset: None, expected: format!("{:?}", expect.status), actual: format!("{:?}", o.status) });
    }
    if expect.status == Status::Failure {
        if expect.error != o.error {
            out.push(Diff {
                account: None,
                field: "error".into(),
                offset: None,
                expected: serde_json::to_string(&expect.error).unwrap_or_default(),
                actual: serde_json::to_string(&o.error).unwrap_or_default(),
            });
        }
    } else if let Some(e) = &o.error {
        out.push(Diff { account: None, field: "error".into(), offset: None, expected: "none".into(), actual: serde_json::to_string(e).unwrap_or_default() });
    }
    let reported: BTreeMap<&str, &ExpectedAccount> = o.accounts.iter().map(|a| (a.address.as_str(), a)).collect();
    let mut listed: BTreeSet<&str> = BTreeSet::new();
    for want in &expect.accounts {
        listed.insert(&want.address);
        // An account an outcome does not report is unchanged, for asserted and unchanged accounts alike.
        let got = reported.get(want.address.as_str()).map(|a| (*a).clone()).unwrap_or_else(|| pre_state(f, &want.address));
        compare_account(want, &got, &mut out, &mut asserted);
    }
    for u in &expect.unchanged {
        listed.insert(u);
        let before = pre_state(f, u);
        let now = reported.get(u.as_str()).map(|a| (*a).clone()).unwrap_or_else(|| before.clone());
        let mut inner = Vec::new();
        compare_account(&before, &now, &mut inner, &mut Asserted::default());
        asserted.unchanged += 1;
        asserted.data_bytes += before.data.as_deref().map(|d| B64.decode(d).map(|b| b.len()).unwrap_or(0)).unwrap_or(0);
        for mut d in inner {
            d.field = format!("unchanged:{}", d.field);
            out.push(d);
        }
    }
    let exempt = f.exempt_addresses();
    for (a, got) in &reported {
        if listed.contains(a) || exempt.contains(a) {
            continue;
        }
        let before = pre_state(f, a);
        let mut inner = Vec::new();
        compare_account(&before, got, &mut inner, &mut Asserted::default());
        for mut d in inner {
            d.field = format!("not covered by the fixture:{}", d.field);
            out.push(d);
        }
    }
    let mut from = 0;
    for marker in &expect.log_markers {
        asserted.log_markers += 1;
        match o.logs[from.min(o.logs.len())..].iter().position(|l| l.contains(marker.as_str())) {
            Some(i) => from += i + 1,
            None => out.push(Diff { account: None, field: "logMarker".into(), offset: None, expected: marker.clone(), actual: "not found in order".into() }),
        }
    }
    (out, asserted)
}
