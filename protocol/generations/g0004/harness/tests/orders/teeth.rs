// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The check of a report, tried on reports that were changed on purpose, and the file of a run that fails.

/// The report passes as it is, and fails with each change.
#[track_caller]
fn fails_when_changed(start: &Start, case: &Case, run: &Run, what: &str, change: impl Fn(&mut Report), why: &str) {
    let mut report = run.report(start, "changed");
    assert_eq!(check_report(start, run, &report, case.refusals), Ok(()), "{what}: unchanged");
    change(&mut report);
    let error = check_report(start, run, &report, case.refusals).expect_err(what);
    assert!(error.contains(why), "{what}: {error}");
}

#[test]
fn one_unit_in_a_balance_fails_the_check() {
    let start = start();
    let run = VERA_STAYS.run(&start);
    let report = run.report(&start, "changed");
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
    let error = check_report(&start, &changed, &report, VERA_STAYS.refusals).expect_err("a unit more in the vault");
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
    fails_when_changed(&start, &VERA_STAYS, &run, "one unit moved", moved, "the claim in pool A");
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
