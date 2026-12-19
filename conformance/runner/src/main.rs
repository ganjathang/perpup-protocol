// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! `conformance-runner`: run a frozen fixture suite against program executables (LiteSVM) or an external adapter,
//! record fixtures from a scenario driver, or validate fixture files. Usage: see conformance/README.md.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::Instant;

use conformance_runner::compare::{compare, Asserted, Diff};
use conformance_runner::exec::execute;
use conformance_runner::fixture::{Fixture, Outcome, OutcomeStatus};
use conformance_runner::record::{sha_hex, Selection};
use serde::{Deserialize, Serialize};

const USAGE: &str = "\
conformance-runner run <fixtures-dir> [--elf-dir DIR] [--roles FILE] [--elf ROLE=PATH]... [--filter TEXT] [--repeat N]
                       [--report FILE] [--require-reference-hashes] [--require-all] [--adapter CMD [ARGS...]]
conformance-runner validate <fixtures-dir>
conformance-runner record --selection FILE --out DIR --elf-dir DIR --roles FILE [--scenarios FILE --index] -- DRIVER [ARGS...]
  (a {scenario} argument of the driver is replaced by the scenario name; see conformance/README.md)";

#[derive(Deserialize)]
struct Suite {
    roles: BTreeMap<String, String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct FixtureReport {
    name: String,
    status: &'static str,
    detail: Vec<String>,
    diffs: Vec<Diff>,
    asserted: Asserted,
    compute_units: Option<u64>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ExecutableReport {
    role: String,
    file: String,
    sha256: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Report {
    mode: String,
    suite_dir: String,
    executables: Vec<ExecutableReport>,
    passed: usize,
    failed: usize,
    skipped: usize,
    fixtures: Vec<FixtureReport>,
}

fn fail(msg: &str) -> ExitCode {
    eprintln!("conformance-runner: {msg}");
    ExitCode::from(2)
}

fn fixture_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .map_err(|e| format!("reading {}: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().map(|x| x == "json").unwrap_or(false) && p.file_name().map(|n| n != "suite.json").unwrap_or(true))
        .collect();
    files.sort();
    if files.is_empty() {
        return Err(format!("no fixtures in {}; refusing to report success", dir.display()));
    }
    Ok(files)
}

fn load(path: &Path) -> Result<Fixture, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let f: Fixture = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    if f.name != stem {
        return Err(format!("{}: name {:?} does not match the file name", path.display(), f.name));
    }
    let problems = f.validate();
    if !problems.is_empty() {
        return Err(format!("{}: {}", path.display(), problems.join("; ")));
    }
    Ok(f)
}

struct RunOptions {
    filter: Option<String>,
    repeat: usize,
    require_reference: bool,
    adapter: Option<Vec<String>>,
}

fn run_adapter(cmd: &[String], f: &Fixture) -> Result<Outcome, String> {
    let mut child = Command::new(&cmd[0])
        .args(&cmd[1..])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("starting the adapter: {e}"))?;
    let mut value = serde_json::to_value(f).map_err(|e| e.to_string())?;
    if let Some(object) = value.as_object_mut() {
        object.remove("expect");
    }
    let input = serde_json::to_vec(&value).map_err(|e| e.to_string())?;
    child.stdin.take().ok_or("no stdin")?.write_all(&input).map_err(|e| format!("writing to the adapter: {e}"))?;
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("the adapter exited with {}", out.status));
    }
    serde_json::from_slice(&out.stdout).map_err(|e| format!("the adapter output is not an outcome: {e}"))
}

fn run_one(f: &Fixture, elfs: &BTreeMap<String, Vec<u8>>, opts: &RunOptions) -> FixtureReport {
    let mut report = FixtureReport { name: f.name.clone(), status: "fail", detail: Vec::new(), diffs: Vec::new(), asserted: Asserted::default(), compute_units: None };
    if opts.adapter.is_none() && opts.require_reference {
        for p in &f.programs {
            let Some(reference) = &p.reference_sha256 else {
                report.detail.push(format!("role {} has no reference executable hash", p.role));
                return report;
            };
            let Some(elf) = elfs.get(&p.role) else {
                report.detail.push(format!("no executable for role {:?}", p.role));
                return report;
            };
            let sha = sha_hex(elf);
            if &sha != reference {
                report.detail.push(format!("executable of role {} has sha256 {sha}, the reference is {reference}", p.role));
                return report;
            }
        }
    }
    let mut first: Option<Outcome> = None;
    for round in 0..opts.repeat {
        let outcome = match &opts.adapter {
            Some(cmd) => run_adapter(cmd, f),
            None => execute(f, elfs),
        };
        let outcome = match outcome {
            Ok(o) => o,
            Err(e) => {
                report.detail.push(e);
                return report;
            }
        };
        if outcome.status == OutcomeStatus::Unsupported {
            report.status = "skipped";
            report.detail.push(outcome.reason.unwrap_or_else(|| "the adapter does not model this fixture".into()));
            return report;
        }
        match &first {
            None => first = Some(outcome),
            Some(prev) => {
                let strip = |o: &Outcome| {
                    let mut o = o.clone();
                    o.compute_units = None;
                    serde_json::to_string(&o).unwrap_or_default()
                };
                if strip(prev) != strip(&outcome) {
                    report.detail.push(format!("nondeterministic: run {} differs from run 1", round + 1));
                    return report;
                }
            }
        }
    }
    let Some(outcome) = first else { return report };
    report.compute_units = outcome.compute_units;
    let (diffs, asserted) = compare(f, &outcome);
    report.asserted = asserted;
    if diffs.is_empty() {
        report.status = "pass";
    }
    report.diffs = diffs;
    report
}

fn cmd_run(args: &[String]) -> ExitCode {
    let mut dir: Option<PathBuf> = None;
    let (mut elf_dir, mut roles_file, mut report_file): (Option<PathBuf>, Option<PathBuf>, Option<PathBuf>) = (None, None, None);
    let mut elf_overrides: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut opts = RunOptions { filter: None, repeat: 1, require_reference: false, adapter: None };
    let mut require_all = false;
    let mut i = 0;
    while i < args.len() {
        let next = |i: &mut usize| -> Option<String> {
            *i += 1;
            args.get(*i).cloned()
        };
        match args[i].as_str() {
            "--elf-dir" => elf_dir = next(&mut i).map(PathBuf::from),
            "--roles" => roles_file = next(&mut i).map(PathBuf::from),
            "--elf" => match next(&mut i).and_then(|s| s.split_once('=').map(|(r, p)| (r.to_string(), PathBuf::from(p)))) {
                Some((r, p)) => {
                    elf_overrides.insert(r, p);
                }
                None => return fail("--elf expects ROLE=PATH"),
            },
            "--filter" => opts.filter = next(&mut i),
            "--repeat" => match next(&mut i).and_then(|s| s.parse::<usize>().ok()).filter(|n| *n >= 1) {
                Some(n) => opts.repeat = n,
                None => return fail("--repeat expects a positive integer"),
            },
            "--report" => report_file = next(&mut i).map(PathBuf::from),
            "--require-reference-hashes" => opts.require_reference = true,
            "--require-all" => require_all = true,
            "--adapter" => {
                let rest: Vec<String> = args[i + 1..].to_vec();
                if rest.is_empty() {
                    return fail("--adapter needs a command");
                }
                opts.adapter = Some(rest);
                i = args.len();
                continue;
            }
            other if dir.is_none() && !other.starts_with("--") => dir = Some(PathBuf::from(other)),
            other => return fail(&format!("unknown argument {other:?}\n{USAGE}")),
        }
        i += 1;
    }
    let Some(dir) = dir else { return fail(USAGE) };
    let files = match fixture_files(&dir) {
        Ok(f) => f,
        Err(e) => return fail(&e),
    };
    let mut elfs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut executables = Vec::new();
    if opts.adapter.is_none() {
        let mut roles: BTreeMap<String, PathBuf> = BTreeMap::new();
        let roles_path = roles_file.unwrap_or_else(|| dir.join("suite.json"));
        match std::fs::read_to_string(&roles_path).map_err(|e| e.to_string()).and_then(|t| serde_json::from_str::<Suite>(&t).or_else(|_| serde_json::from_str::<BTreeMap<String, String>>(&t).map(|roles| Suite { roles })).map_err(|e| e.to_string())) {
            Ok(s) => {
                let base = elf_dir.clone().unwrap_or_else(|| PathBuf::from("."));
                for (r, file) in s.roles {
                    roles.insert(r, base.join(file));
                }
            }
            Err(e) => {
                if elf_overrides.is_empty() {
                    return fail(&format!("reading the role map {}: {e}", roles_path.display()));
                }
            }
        }
        roles.extend(elf_overrides);
        for (role, path) in &roles {
            match std::fs::read(path) {
                Ok(bytes) => {
                    executables.push(ExecutableReport { role: role.clone(), file: path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default(), sha256: sha_hex(&bytes) });
                    elfs.insert(role.clone(), bytes);
                }
                Err(e) => return fail(&format!("reading the executable of role {role} ({}): {e}", path.display())),
            }
        }
    }
    let mut report = Report {
        mode: if opts.adapter.is_some() { "adapter".into() } else { "litesvm".into() },
        suite_dir: dir.display().to_string(),
        executables,
        passed: 0,
        failed: 0,
        skipped: 0,
        fixtures: Vec::new(),
    };
    for path in files {
        let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("").to_string();
        if opts.filter.as_ref().map(|f| !stem.contains(f.as_str())).unwrap_or(false) {
            continue;
        }
        let started = Instant::now();
        let r = match load(&path) {
            Ok(f) => run_one(&f, &elfs, &opts),
            Err(e) => FixtureReport { name: stem, status: "fail", detail: vec![format!("invalid fixture: {e}")], diffs: Vec::new(), asserted: Asserted::default(), compute_units: None },
        };
        match r.status {
            "pass" => report.passed += 1,
            "skipped" => report.skipped += 1,
            _ => report.failed += 1,
        }
        println!("{:7} {} ({} ms)", r.status.to_uppercase(), r.name, started.elapsed().as_millis());
        for d in &r.detail {
            println!("        {d}");
        }
        for d in &r.diffs {
            println!(
                "        {} {}{}: expected {}, actual {}",
                d.account.as_deref().unwrap_or("outcome"),
                d.field,
                d.offset.map(|o| format!(" @{o}")).unwrap_or_default(),
                d.expected,
                d.actual
            );
        }
        report.fixtures.push(r);
    }
    println!("{} passed, {} failed, {} skipped of {}", report.passed, report.failed, report.skipped, report.fixtures.len());
    if let Some(path) = report_file {
        let mut text = serde_json::to_string_pretty(&report).unwrap_or_default();
        text.push('\n');
        if let Err(e) = std::fs::write(&path, text) {
            return fail(&format!("writing the report {}: {e}", path.display()));
        }
    }
    if report.fixtures.is_empty() {
        return fail("the filter selected no fixture; refusing to report success");
    }
    if report.failed > 0 || (require_all && report.skipped > 0) || report.passed == 0 {
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

fn cmd_validate(args: &[String]) -> ExitCode {
    let Some(dir) = args.first() else { return fail(USAGE) };
    let files = match fixture_files(Path::new(dir)) {
        Ok(f) => f,
        Err(e) => return fail(&e),
    };
    let mut bad = 0;
    for path in &files {
        if let Err(e) = load(path) {
            println!("INVALID {e}");
            bad += 1;
        }
    }
    println!("{} fixtures, {} invalid", files.len(), bad);
    if bad > 0 { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

fn cmd_record(args: &[String]) -> ExitCode {
    let (mut selection, mut out, mut elf_dir, mut roles, mut scenarios): (Option<PathBuf>, Option<PathBuf>, Option<PathBuf>, Option<PathBuf>, Option<PathBuf>) = (None, None, None, None, None);
    let mut index = false;
    let mut driver: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let next = |i: &mut usize| -> Option<String> {
            *i += 1;
            args.get(*i).cloned()
        };
        match args[i].as_str() {
            "--selection" => selection = next(&mut i).map(PathBuf::from),
            "--out" => out = next(&mut i).map(PathBuf::from),
            "--elf-dir" => elf_dir = next(&mut i).map(PathBuf::from),
            "--roles" => roles = next(&mut i).map(PathBuf::from),
            "--scenarios" => scenarios = next(&mut i).map(PathBuf::from),
            "--index" => index = true,
            "--" => {
                driver = args[i + 1..].to_vec();
                break;
            }
            other => return fail(&format!("unknown argument {other:?}\n{USAGE}")),
        }
        i += 1;
    }
    let (Some(selection), Some(out), Some(elf_dir), Some(roles)) = (selection, out, elf_dir, roles) else { return fail(USAGE) };
    if driver.is_empty() {
        return fail("record needs a driver command after --");
    }
    let sel_text = match std::fs::read_to_string(&selection) {
        Ok(t) => t,
        Err(e) => return fail(&format!("{}: {e}", selection.display())),
    };
    let sel: Selection = match serde_json::from_str(&sel_text) {
        Ok(s) => s,
        Err(e) => return fail(&format!("{}: {e}", selection.display())),
    };
    let names: Vec<String> = if index {
        let Some(sc) = scenarios else { return fail("--index needs --scenarios FILE (one scenario name per line)") };
        std::fs::read_to_string(&sc).unwrap_or_default().lines().map(str::trim).filter(|l| !l.is_empty()).map(String::from).collect()
    } else {
        let mut n: Vec<String> = sel.scenarios.iter().map(|e| e.scenario.clone()).collect();
        n.sort();
        n.dedup();
        n
    };
    let roles_text = match std::fs::read_to_string(&roles) {
        Ok(t) => t,
        Err(e) => return fail(&format!("{}: {e}", roles.display())),
    };
    let roles_json = match serde_json::from_str::<Suite>(&roles_text) {
        Ok(s) => serde_json::to_string(&s.roles).unwrap_or_default(),
        Err(_) => roles_text,
    };
    let _ = std::fs::create_dir_all(&out);
    if !index {
        // A selected fixture must come from this run: a leftover file would otherwise pass for a recording.
        for e in &sel.scenarios {
            match std::fs::remove_file(out.join(format!("{}.json", e.fixture))) {
                Ok(()) => {}
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
                Err(err) => return fail(&format!("removing the previous {}: {err}", e.fixture)),
            }
        }
    }
    for name in &names {
        let args: Vec<String> = driver[1..].iter().map(|a| a.replace("{scenario}", name)).collect();
        println!("recording scenario {name}");
        let status = Command::new(&driver[0])
            .args(&args)
            .env("CONFORMANCE_SCENARIO", name)
            .env("CONFORMANCE_SELECTION", &selection)
            .env("CONFORMANCE_OUT", &out)
            .env("CONFORMANCE_ELF_DIR", &elf_dir)
            .env("CONFORMANCE_ROLES", &roles_json)
            .env("CONFORMANCE_INDEX", if index { "1" } else { "0" })
            .status();
        match status {
            Ok(s) if s.success() => {}
            Ok(s) => return fail(&format!("the driver failed for scenario {name}: {s}")),
            Err(e) => return fail(&format!("starting the driver: {e}")),
        }
    }
    if !index {
        for e in &sel.scenarios {
            if !out.join(format!("{}.json", e.fixture)).exists() {
                return fail(&format!("selection entry {} (transaction {} of {}) produced no fixture", e.fixture, e.ordinal, e.scenario));
            }
        }
        println!("recorded {} fixtures into {}", sel.scenarios.len(), out.display());
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("run") => cmd_run(&args[1..]),
        Some("validate") => cmd_validate(&args[1..]),
        Some("record") => cmd_record(&args[1..]),
        _ => fail(USAGE),
    }
}
