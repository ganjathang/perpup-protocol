// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The check of a report, tried on reports that were changed on purpose, and the file of a run that fails.

/// The report passes as it is, and fails with each change.
#[track_caller]
fn fails_when_changed(start: &Start, case: &Case, run: &Run, what: &str, change: impl Fn(&mut Report), why: &str) {
    let mut report = run.report(start, case.name);
    assert_eq!(check_report(start, run, &report, case), Ok(()), "{what}: unchanged");
    change(&mut report);
    let error = check_report(start, run, &report, case).expect_err(what);
    assert!(error.contains(why), "{what}: {error}");
}

#[test]
fn one_unit_in_a_balance_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    let report = run.report(&start, VERA_STAYS.name);
    for i in 0..report.collateral.vault.len() {
        let line = |r: &mut Report| r.collateral.vault[i].amount += 1;
        fails_when_changed(&start, &VERA_STAYS, &run, &report.collateral.vault[i].part, line, "records");
    }
    for i in 0..report.collateral.changed.len() {
        let wallet = |r: &mut Report| r.collateral.changed[i].1 -= 1;
        fails_when_changed(&start, &VERA_STAYS, &run, &report.collateral.changed[i].0, wallet, "changed by");
    }
    // The same in the accounts: a unit more in the vault than the records of Core count.
    let mut changed = VERA_STAYS.run(&start);
    let amount = changed.world.tokens(vault()) + 1;
    changed.world.patch(vault(), |a| a.data[64..72].copy_from_slice(&amount.to_le_bytes()));
    let error = check_report(&start, &changed, &report, &VERA_STAYS).expect_err("a unit more in the vault");
    assert!(error.contains("the vault holds"), "{error}");
}

/// The total of the pool's portfolio stays the same.
#[test]
fn one_unit_moved_from_one_holder_to_another_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    let moved = |r: &mut Report| {
        for (user, by) in [("alice", -1), ("bob", 1)] {
            let part = format!("locked shares of {user}");
            let line = r.collateral.vault.iter_mut().find(|l| l.part == part).expect("a locked lot");
            line.amount = line.amount.checked_add_signed(by).unwrap();
        }
    };
    fails_when_changed(&start, &VERA_STAYS, &run, "one unit moved", moved, "the claim of alice in pool A");
}

#[test]
fn swapped_beneficiaries_fail_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    let swapped = |r: &mut Report| {
        for l in &mut r.collateral.vault {
            match l.whose.as_str() { "alice" => l.whose = "bob".into(), "bob" => l.whose = "alice".into(), _ => {} }
        }
    };
    fails_when_changed(&start, &VERA_STAYS, &run, "swapped names", swapped, "the claim of bob in pool A, locked shares of alice");
}

#[test]
fn a_changed_payout_of_a_step_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    let payout = |r: &mut Report| r.order.iter_mut().find(|e| e.does == "execute").expect("an execution").amount += 1;
    fails_when_changed(&start, &VERA_STAYS, &run, "a step's payout", payout, "/amount is");
}

#[test]
fn a_changed_buffer_share_of_a_step_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    let share = |r: &mut Report| r.order.iter_mut().find(|e| e.does == "execute").expect("an execution").buffer_share_not_paid += 1;
    fails_when_changed(&start, &VERA_STAYS, &run, "a step's buffer share", share, "/buffer_share_not_paid is");
}

/// The paths of every value in a file that is not itself a list or an object.
fn fields(value: &serde_json::Value, path: String, out: &mut Vec<String>) {
    match value {
        serde_json::Value::Object(o) => o.iter().for_each(|(k, v)| fields(v, format!("{path}/{k}"), out)),
        serde_json::Value::Array(a) => a.iter().enumerate().for_each(|(i, v)| fields(v, format!("{path}/{i}"), out)),
        _ => out.push(path),
    }
}

/// Every number and every name of the files of all runs, changed one at a time.
#[test]
fn every_changed_field_of_a_result_file_fails_the_check() {
    use serde_json::{json, Value};
    let start = start();
    let cases = [TRADERS_FIRST, HOLDERS_FIRST, IN_TURNS, PRICES_STOPPED, NEVER_ACTS, VERA_STAYS, VAULT_FROZEN, PAYOUT_FROZEN];
    for case in cases {
        let record = serde_json::to_value(case.run(&start).report(&start, case.name)).unwrap();
        assert_eq!(check_file(&record, &record), Ok(()));
        let mut paths = vec![];
        fields(&record, String::new(), &mut paths);
        assert!(paths.len() > 100, "{}: {} fields", case.name, paths.len());
        for path in paths {
            let mut file = record.clone();
            let field = file.pointer_mut(&path).unwrap();
            *field = match field {
                Value::Number(n) => json!(n.as_i64().unwrap() + 1),
                Value::String(s) => json!(format!("{s}x")),
                Value::Null => json!("x"),
                other => panic!("{}: {path} is {other}", case.name),
            };
            let error = check_file(&record, &file).expect_err(&path);
            assert!(error.starts_with(&path), "{}: {error}", case.name);
        }
    }
}

#[test]
fn a_changed_reason_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    fn first(r: &mut Report) -> &mut Refused { r.order.iter_mut().find_map(|e| e.refused.as_mut()).expect("a refusal") }
    let waits_for = |r: &mut Report| first(r).waits_for = LOSER.waits_for;
    fails_when_changed(&start, &VERA_STAYS, &run, "what it waits for", waits_for, "the reason of 1442");
    let observed = |r: &mut Report| first(r).observed = "the pool is owed 1".into();
    fails_when_changed(&start, &VERA_STAYS, &run, "what was observed", observed, "the reason of 1442");
}

#[test]
fn a_left_out_portfolio_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    for account in ["portfolio of vera", "pool A", "pool B"] {
        let leave_out = |r: &mut Report| {
            let lines = r.collateral.vault.len();
            r.collateral.vault.retain(|l| l.account != account);
            assert!(r.collateral.vault.len() < lines, "{account} holds nothing");
        };
        fails_when_changed(&start, &VERA_STAYS, &run, account, leave_out, "its lines 0");
    }
}

#[test]
fn a_lot_counted_twice_fails_the_check() {
    let start = start();
    let run = NEVER_ACTS.run(&start);
    let twice = |r: &mut Report| {
        let lot = r.collateral.held.iter().find(|l| l.part == "lot of alice").expect("alice's lot").clone();
        r.collateral.held.push(lot);
    };
    fails_when_changed(&start, &NEVER_ACTS, &run, "a settled lot", twice, "counted twice");
    let run = VERA_STAYS.run(&start);
    let twice = |r: &mut Report| {
        let lot = r.collateral.vault.iter().find(|l| l.part == "locked shares of alice").expect("alice's lot").clone();
        r.collateral.vault.push(lot);
    };
    fails_when_changed(&start, &VERA_STAYS, &run, "a lot that waits", twice, "counted twice");
}

#[test]
fn a_left_out_refusal_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    for (i, refusal) in VERA_STAYS.refusals.iter().enumerate() {
        let leave_out = |r: &mut Report| {
            let refused: Vec<usize> = (0..r.order.len()).filter(|n| r.order[*n].refused.is_some()).collect();
            r.order.remove(refused[i]);
        };
        fails_when_changed(&start, &VERA_STAYS, &run, refusal.1, leave_out, "the refusals are");
    }
}

/// A run stops at an assertion after its first step: the file says so and holds what there was, and the test fails.
#[test]
fn a_failing_run_still_writes_its_result() {
    let start = start();
    let steps: fn(&mut Run) = |run| {
        run.liquidate("tom", run.p);
        panic!("stopped on purpose");
    };
    let case = Case { name: "failing-on-purpose", steps, ..TRADERS_FIRST };
    let folder = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("failing-run");
    let _ = std::fs::remove_dir_all(&folder);
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| case.check_into(&start, Some(&folder))));
    assert!(failed.is_err(), "the failure reaches the test");
    let file: serde_json::Value = serde_json::from_slice(&std::fs::read(folder.join("failing-on-purpose.json")).unwrap()).unwrap();
    assert_eq!((file["status"].as_str(), file["failure"].as_str()), (Some("failed"), Some("stopped on purpose")));
    assert_eq!((file["order"][0]["does"].as_str(), file["commit"].as_str()), (Some("liquidate"), Some(commit().as_str())));
}

/// The books of the next trading fee are not those of the accounts.
#[test]
fn the_books_of_another_fee_do_not_agree() {
    let start = start();
    let pools = [start.p, start.other];
    let agree = |books: Books| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| same_books(&start.world, &pools, &start.world, &books))).is_ok();
    assert!(agree(books_at_start(TRADING_FEE_BPS)));
    assert!(!agree(books_at_start(OTHER_TRADING_FEE_BPS)));
}
