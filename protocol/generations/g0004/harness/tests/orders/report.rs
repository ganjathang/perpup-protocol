// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a run did, the check of it, and the file it is written to.

/// The programs a run is made with, by the name each has in the report.
const PROGRAMS: [&str; 8] = ["REGISTER", "CURVE", "FEED", "WRAPPER", "VERIFIER", "CORE", "ADAPTER", "MATCHER"];

/// What one holder of shares of the pool's market still has in it, in shares: held, asked back and locked.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
struct Shares { holder: &'static str, free: u64, asked: u64, locked: u64 }

#[derive(Clone, serde::Serialize)]
struct Report {
    run: &'static str,
    commit: String,
    programs: std::collections::BTreeMap<String, String>,
    /// The steps in the order they were sent, refused ones included.
    order: Vec<Entry>,
    shares: Vec<Shares>,
    collateral: Accounting,
}

fn hex(bytes: &[u8]) -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn commit() -> String {
    std::env::var("GITHUB_SHA").unwrap_or_else(|_| {
        let out = std::process::Command::new("git").args(["rev-parse", "HEAD"]).current_dir(env!("CARGO_MANIFEST_DIR")).output();
        out.ok().filter(|o| o.status.success()).map_or_else(|| "unknown".into(), |o| String::from_utf8_lossy(&o.stdout).trim().to_string())
    })
}
fn shares_left(start: &Start, world: &World) -> Vec<Shares> {
    let p = start.p;
    HOLDERS.into_iter().map(|holder| {
        let lot = p.lot(at(holder), LOT);
        let unsettled = world.exists(lot) && !world.exists(p.epoch_end(world.u(lot, 16)));
        let request = p.request(at(holder), NONCE);
        // A request that owes a payout was executed.
        let waits = world.exists(request) && world.data(request)[req::KIND] != 0 && world.u(request, 184) == 0;
        let asked = if waits { world.u(request, 144) } else { 0 };
        Shares { holder, free: world.held(&p, holder), asked, locked: if unsettled { world.u(lot, 96) } else { 0 } }
    }).collect()
}

/// The report's amounts are those of the accounts, every token is accounted for, and the refusals are the ones the
/// order meets.
fn check_report(start: &Start, world: &World, report: &Report, refusals: &[(&str, &str, u32)]) -> Result<(), String> {
    check_accounting(start, world, &report.collateral)?;
    let met: Vec<(&str, &str, u32)> = report.order.iter().filter_map(|e| e.refused.as_ref().map(|r| (e.by, e.does, r.code))).collect();
    if met != refusals { return Err(format!("the refusals are {met:?}, expected {refusals:?}")); }
    if report.shares != shares_left(start, world) { return Err("the shares that are left differ".into()); }
    Ok(())
}

impl Run {
    fn report(&self, start: &Start, name: &'static str) -> Report {
        Report { run: name, commit: commit(),
            programs: PROGRAMS.into_iter().map(|role| (role.to_lowercase(), hex(&Sha256::digest(program_bytes(role))))).collect(),
            order: self.rows.clone(), shares: shares_left(start, &self.world), collateral: accounting(start, &self.world) }
    }
    /// Checks the run and writes its report to the folder that `HARNESS_RESULTS` names, if it names one.
    #[track_caller]
    fn finish(&self, start: &Start, name: &'static str, refusals: &[(&str, &str, u32)]) -> Report {
        let report = self.report(start, name);
        check_report(start, &self.world, &report, refusals).unwrap_or_else(|e| panic!("{name}: {e}"));
        if let Ok(folder) = std::env::var("HARNESS_RESULTS") {
            std::fs::create_dir_all(&folder).unwrap();
            let text = serde_json::to_string_pretty(&report).unwrap() + "\n";
            std::fs::write(std::path::Path::new(&folder).join(format!("{name}.json")), text).unwrap();
        }
        println!("[result] {name}");
        for e in &report.order {
            let what = e.refused.as_ref().map_or_else(|| format!("{} (gave up {})", e.amount, e.gave_up), |r| format!("refused {} {}: {}", r.program, r.code, r.waits_for));
            println!("[result]   {} {}: {what}", e.by, e.does);
        }
        for (who, change) in &report.collateral.changed { println!("[result]   {who} {change:+}"); }
        for l in report.collateral.held.iter().chain(&report.collateral.vault) { println!("[result]   left in {}, {}: {} ({})", l.account, l.part, l.amount, l.whose); }
        for s in &report.shares { if s.free + s.asked + s.locked > 0 { println!("[result]   {} keeps {} free, {} asked and {} locked shares", s.holder, s.free, s.asked, s.locked); } }
        report
    }
}
