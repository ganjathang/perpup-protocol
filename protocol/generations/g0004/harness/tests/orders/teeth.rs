// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The check of a report, tried on reports that were changed on purpose.

/// The report passes as it is, and fails with each change.
#[track_caller]
fn fails_when_changed(start: &Start, run: &Run, refusals: &[(&str, &str, u32)], what: &str, change: impl Fn(&mut Report), why: &str) {
    let mut report = run.report(start, "changed");
    assert_eq!(check_report(start, &run.world, &report, refusals), Ok(()), "{what}: unchanged");
    change(&mut report);
    let error = check_report(start, &run.world, &report, refusals).expect_err(what);
    assert!(error.contains(why), "{what}: {error}");
}

#[test]
fn one_unit_in_a_balance_fails_the_check() {
    let start = start();
    let run = vera_stays(&start);
    let report = run.report(&start, "changed");
    for i in 0..report.collateral.vault.len() {
        let line = |r: &mut Report| r.collateral.vault[i].amount += 1;
        fails_when_changed(&start, &run, &VERA_STAYS, &report.collateral.vault[i].part, line, "records");
    }
    for i in 0..report.collateral.changed.len() {
        let wallet = |r: &mut Report| r.collateral.changed[i].1 -= 1;
        fails_when_changed(&start, &run, &VERA_STAYS, &report.collateral.changed[i].0, wallet, "changed by");
    }
    // The same in the accounts: a unit more in the vault than the records of Core count.
    let mut world = run.world.clone();
    let amount = world.tokens(vault()) + 1;
    world.patch(vault(), |a| a.data[64..72].copy_from_slice(&amount.to_le_bytes()));
    let error = check_report(&start, &world, &report, &VERA_STAYS).expect_err("a unit more in the vault");
    assert!(error.contains("the vault holds"), "{error}");
}

#[test]
fn a_left_out_portfolio_fails_the_check() {
    let start = start();
    let run = vera_stays(&start);
    for account in ["portfolio of vera", "pool A", "pool B"] {
        let leave_out = |r: &mut Report| {
            let lines = r.collateral.vault.len();
            r.collateral.vault.retain(|l| l.account != account);
            assert!(r.collateral.vault.len() < lines, "{account} holds nothing");
        };
        fails_when_changed(&start, &run, &VERA_STAYS, account, leave_out, "its lines 0");
    }
}

#[test]
fn a_lot_counted_twice_fails_the_check() {
    let start = start();
    let run = never_acts(&start);
    let twice = |r: &mut Report| {
        let lot = r.collateral.held.iter().find(|l| l.part == "lot of alice").expect("alice's lot").clone();
        r.collateral.held.push(lot);
    };
    fails_when_changed(&start, &run, &[], "a settled lot", twice, "counted twice");
    let run = vera_stays(&start);
    let twice = |r: &mut Report| {
        let lot = r.collateral.vault.iter().find(|l| l.part == "locked shares of alice").expect("alice's lot").clone();
        r.collateral.vault.push(lot);
    };
    fails_when_changed(&start, &run, &VERA_STAYS, "a lot that waits", twice, "counted twice");
}

#[test]
fn a_left_out_refusal_fails_the_check() {
    let start = start();
    let run = vera_stays(&start);
    for i in 0..VERA_STAYS.len() {
        let leave_out = |r: &mut Report| {
            let refused: Vec<usize> = (0..r.order.len()).filter(|n| r.order[*n].refused.is_some()).collect();
            r.order.remove(refused[i]);
        };
        fails_when_changed(&start, &run, &VERA_STAYS, VERA_STAYS[i].1, leave_out, "the refusals are");
    }
}
