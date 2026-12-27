// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a run did, the checks of it, and the file it is written to.

/// The programs a run is made with, by the name each has in the report.
const PROGRAMS: [&str; 8] = ["REGISTER", "CURVE", "FEED", "WRAPPER", "VERIFIER", "CORE", "ADAPTER", "MATCHER"];

/// What one holder of shares of the pool's market still has in it, in shares: held, asked back and locked.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
struct Shares { holder: &'static str, free: u64, asked: u64, locked: u64 }

/// The buffer of the pool's market at the end of a run, and whom it goes to.
#[derive(Clone, Debug, Default, serde::Serialize)]
struct Buffer { amount: u64, whose: String }

#[derive(Clone, serde::Serialize)]
struct Report {
    run: &'static str,
    /// `failed` for a run that stopped at an assertion; the rest then holds what there was up to that point.
    status: &'static str,
    failure: Option<String>,
    commit: String,
    programs: std::collections::BTreeMap<String, String>,
    /// The steps in the order they were sent, refused ones included.
    order: Vec<Entry>,
    shares: Vec<Shares>,
    buffer_at_end: Buffer,
    collateral: Accounting,
}

fn hex(bytes: &[u8]) -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
/// The commit of the checkout, marked when a tracked file differs from it.
fn commit() -> String {
    let git = |args: &[&str]| std::process::Command::new("git").args(args).current_dir(env!("CARGO_MANIFEST_DIR")).output().ok().filter(|o| o.status.success());
    std::env::var("GITHUB_SHA").unwrap_or_else(|_| {
        let Some(head) = git(&["rev-parse", "HEAD"]) else { return "unknown".into() };
        let changed = git(&["diff", "--quiet", "HEAD"]).is_none();
        String::from_utf8_lossy(&head.stdout).trim().to_string() + if changed { "-dirty" } else { "" }
    })
}
fn shares_left(start: &Start, world: &World) -> Vec<Shares> {
    let p = start.p;
    HOLDERS.into_iter().map(|holder| {
        let lot = p.lot(at(holder), LOT);
        let unsettled = world.exists(lot) && !world.exists(p.epoch_end(world.u(lot, 16)));
        let request = p.request(at(holder), NONCE);
        let waits = world.exists(request) && world.data(request)[req::KIND] == REDEMPTION && world.u(request, 184) == 0;
        let asked = if waits { world.u(request, 144) } else { 0 };
        Shares { holder, free: world.held(&p, holder), asked, locked: if unsettled { world.u(lot, 96) } else { 0 } }
    }).collect()
}

/// Each participant's amounts are the ones the run worked out step by step, not merely the right total.
fn check_claims(run: &Run, report: &Report) -> Result<(), String> {
    let (book, p, world) = (&run.book, run.p, &run.world);
    let mut due = std::collections::BTreeMap::<(String, String, String), u64>::new();
    let mut claim = |account: &str, part: String, whose: &str, amount: u64| {
        if amount > 0 { *due.entry((account.to_string(), part, whose.to_string())).or_default() += amount; }
    };
    let (m, total) = (world.money(&p), world.total(&p));
    let all: u64 = book.lots.iter().map(|l| l.1).sum();
    let cohort = if all > 0 { part(all, m.equity(), total) } else { 0 };
    let mut from = 0;
    for (user, shares) in &book.lots {
        claim("pool A", format!("locked shares of {user}"), user, part(cohort, from + shares, all) - part(cohort, from, all));
        from += shares;
    }
    for (user, shares) in &book.shares {
        if *shares > 0 { claim("pool A", format!("free shares of {user}"), user, part(*shares, m.equity(), total)); }
    }
    for (user, amount) in &book.settled { claim("release escrow A", format!("lot of {user}"), user, *amount); }
    for (user, amount) in &book.owed { claim("deposit escrow A", format!("owed payout of {user}"), user, *amount); }
    claim("fee escrow A", "held fees".into(), "treasury", book.treasury);
    for l in report.collateral.held.iter().chain(&report.collateral.vault) {
        if HOLDERS.contains(&l.whose.as_str()) || l.whose == "treasury" {
            let expected = due.remove(&(l.account.clone(), l.part.clone(), l.whose.clone())).unwrap_or(0);
            if l.amount != expected { return Err(format!("the claim of {} in {}, {} is {expected}, reported {}", l.whose, l.account, l.part, l.amount)); }
        }
    }
    if !due.is_empty() { return Err(format!("claims without their amount: {due:?}")); }
    for (user, money) in &book.money {
        let left: u64 = report.collateral.vault.iter().filter(|l| l.whose == *user).map(|l| l.amount).sum();
        if left != *money { return Err(format!("the claim of {user} on Core is {money}, reported {left}")); }
    }
    for (name, _) in wallets() {
        let paid = book.paid.get(name.as_str()).copied().unwrap_or(0);
        let changed = report.collateral.changed.iter().find(|c| c.0 == name).map_or(0, |c| c.1);
        if changed != i128::from(paid) { return Err(format!("{name} was due {paid}, reported {changed}")); }
    }
    Ok(())
}

/// The refusals are the ones the order meets, and each gives the reason that was observed when it was sent.
fn check_refusals(run: &Run, report: &Report, refusals: &[Met]) -> Result<(), String> {
    let met: Vec<Met> = report.order.iter().filter_map(|e| e.refused.as_ref().map(|r| (e.by, e.does, r.code, r.instruction))).collect();
    if met != refusals { return Err(format!("the refusals are {met:?}, expected {refusals:?}")); }
    for (reported, seen) in report.order.iter().filter_map(|e| e.refused.as_ref()).zip(&run.seen) {
        let known = REFUSALS.iter().find(|r| r.code == reported.code).ok_or("an unknown refusal")?;
        if reported != seen || (reported.program, reported.waits_for) != (known.program, known.waits_for) {
            return Err(format!("the reason of {} is {:?}, observed {:?}", reported.code, (reported.waits_for, &reported.observed), (known.waits_for, &seen.observed)));
        }
    }
    Ok(())
}

/// The first field in which `file` differs from `record`, by its path.
fn difference(record: &serde_json::Value, file: &serde_json::Value, path: &str) -> Option<String> {
    use serde_json::Value::{Array, Object};
    match (record, file) {
        (Object(a), Object(b)) if a.keys().eq(b.keys()) => a.iter().find_map(|(k, v)| difference(v, &b[k], &format!("{path}/{k}"))),
        (Array(a), Array(b)) if a.len() == b.len() => a.iter().zip(b).enumerate().find_map(|(i, (x, y))| difference(x, y, &format!("{path}/{i}"))),
        _ => (record != file).then(|| format!("{path} is {file}, the run has {record}")),
    }
}

/// Every field of a result file is the one of the run's own record.
fn check_file(record: &serde_json::Value, file: &serde_json::Value) -> Result<(), String> {
    difference(record, file, "").map_or(Ok(()), Err)
}

/// The report's amounts are those of the accounts, every token is accounted for, every participant's claim is the one
/// worked out, the refusals and their reasons are the ones the order meets, and no field differs from the run's record.
fn check_report(start: &Start, run: &Run, report: &Report, case: &Case) -> Result<(), String> {
    check_accounting(start, &run.world, &report.collateral)?;
    check_claims(run, report)?;
    check_refusals(run, report, case.refusals)?;
    check_file(&serde_json::to_value(run.report(start, case.name)).unwrap(), &serde_json::to_value(report).unwrap())
}

impl Report {
    fn new(name: &'static str) -> Report {
        Report { run: name, status: "passed", failure: None, commit: commit(),
            programs: PROGRAMS.into_iter().map(|role| (role.to_lowercase(), hex(&Sha256::digest(program_bytes(role))))).collect(),
            order: vec![], shares: vec![], buffer_at_end: Buffer::default(), collateral: Accounting::default() }
    }
    fn write(&self, folder: &std::path::Path) {
        std::fs::create_dir_all(folder).unwrap();
        std::fs::write(folder.join(format!("{}.json", self.run)), serde_json::to_string_pretty(self).unwrap() + "\n").unwrap();
    }
    fn print(&self) {
        println!("[result] {}", self.run);
        for e in &self.order {
            let what = e.refused.as_ref().map_or_else(|| format!("{} (cost {}, gain share not paid {}, buffer share not paid {})", e.amount, e.cost, e.gain_share_not_paid, e.buffer_share_not_paid),
                |r| format!("refused {} {} at instruction {}: {}; {}", r.program, r.code, r.instruction, r.waits_for, r.observed));
            println!("[result]   {} {}: {what}", e.by, e.does);
        }
        for (who, change) in &self.collateral.changed { println!("[result]   {who} {change:+}"); }
        for l in self.collateral.held.iter().chain(&self.collateral.vault) { println!("[result]   left in {}, {}: {} ({})", l.account, l.part, l.amount, l.whose); }
        println!("[result]   buffer at the end: {} ({})", self.buffer_at_end.amount, self.buffer_at_end.whose);
        for s in &self.shares { if s.free + s.asked + s.locked > 0 { println!("[result]   {} keeps {} free, {} asked and {} locked shares", s.holder, s.free, s.asked, s.locked); } }
    }
}

impl Run {
    fn report(&self, start: &Start, name: &'static str) -> Report {
        let collateral = accounting(start, &self.world);
        let line = collateral.vault.iter().find(|l| l.account == "market A" && l.part == "buffer");
        let buffer_at_end = line.map_or_else(|| Buffer { amount: 0, whose: "nobody, nothing is left".into() },
            |l| Buffer { amount: l.amount, whose: l.whose.clone() });
        Report { order: self.rows.clone(), shares: shares_left(start, &self.world), buffer_at_end, collateral, ..Report::new(name) }
    }
}
