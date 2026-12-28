// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a run is: its steps, the refusals it meets and the state it must end in.

/// One amount of a participant that waits: the account, the part of it and the amount.
type Waiting = (&'static str, &'static str, u64);

/// The state a run must be in at its end, or at a point of it. The amounts are the ones at `RECORDED_FEE_BPS`. At every fee,
/// this one included, the accounts must hold what the books of the run say (`books.rs`).
struct End {
    /// Who still has a position, and in which market.
    positions: &'static [(&'static str, &'static str)],
    /// Whether the pool's market is resolved.
    resolved: bool,
    /// What participants and the treasury have not been paid, record by record.
    waiting: &'static [Waiting],
    /// Each holder's shares, in the order of `HOLDERS`: held, asked back and locked.
    shares: [(u64, u64, u64); 3],
    /// The balance of Core's vault.
    vault: u64,
}

/// The trading fee at which the amounts of the runs are written down, in basis points.
const RECORDED_FEE_BPS: u64 = 10;

/// `found` is what the books say, and at `RECORDED_FEE_BPS` what is written down.
#[track_caller]
fn must_equal<T: PartialEq + std::fmt::Debug>(found: &T, books: &T, recorded: &T, what: &str) {
    assert_eq!(found, books, "{what}, by the books");
    if TRADING_FEE_BPS == RECORDED_FEE_BPS { assert_eq!(found, recorded, "{what}, as written down"); }
}

/// A refused step: who sent it, what it was, the error and the number of the instruction that failed with it.
type Met = (&'static str, &'static str, u32, u8);

struct Case { name: &'static str, steps: fn(&mut Run), refusals: &'static [Met], end: End }

impl Run {
    /// The state at a point inside a run, which `end` describes, before the run goes on.
    #[track_caller]
    fn still_waits(&self, end: &End) { self.must_be(&self.origin, end); }
    #[track_caller]
    fn must_be(&self, start: &Start, end: &End) {
        let mut positions = vec![];
        for (user, portfolio) in TRADERS.into_iter().map(|u| (u, portfolio_of(u))) {
            for (market, p) in [("A", self.p), ("B", self.other)] {
                if self.world.position(&p, portfolio).is_some_and(|l| l.side != 0 || l.profit != 0) { positions.push((user, market)); }
            }
        }
        for (market, p) in [("A", self.p), ("B", self.other)] {
            if self.world.position(&p, p.portfolio).is_some_and(|l| l.side != 0 || l.profit != 0) { positions.push(("pool", market)); }
        }
        assert_eq!(positions, end.positions, "positions that are left");
        assert_eq!(self.world.status(&self.p) == 2, end.resolved, "the market's state");
        let a = accounting(start, &self.world);
        let of_participant = |l: &&Line| HOLDERS.contains(&l.whose.as_str()) || TRADERS.contains(&l.whose.as_str()) || l.whose == "treasury";
        let waiting: Vec<(String, String, u64)> = a.held.iter().chain(&a.vault).filter(of_participant).map(|l| (l.account.clone(), l.part.clone(), l.amount)).collect();
        let recorded: Vec<(String, String, u64)> = end.waiting.iter().map(|(account, part, amount)| ((*account).into(), (*part).into(), *amount)).collect();
        must_equal(&waiting, &self.books.waiting(HOLDERS, TRADERS), &recorded, "what waits");
        let names = |all: &[(String, String, u64)]| all.iter().map(|(account, part, _)| (account.clone(), part.clone())).collect::<Vec<_>>();
        assert_eq!(names(&waiting), names(&recorded), "who waits, at every fee");
        let shares: Vec<(u64, u64, u64)> = shares_left(start, &self.world).iter().map(|s| (s.free, s.asked, s.locked)).collect();
        must_equal(&shares, &self.books.shares().to_vec(), &end.shares.to_vec(), "shares that are left");
        must_equal(&self.world.tokens(vault()), &self.books.vault(), &end.vault, "the vault");
    }
}

fn failure_text(payload: &(dyn std::any::Any + Send)) -> String {
    payload.downcast_ref::<String>().cloned().or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string())).unwrap_or_default()
}

impl Case {
    /// Runs and checks the case. The result is written to `folder`, also when an assertion fails, which then fails the
    /// caller as before.
    #[track_caller]
    fn check_into(&self, start: &Start, folder: Option<&std::path::Path>) -> Run {
        use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
        let mut run = Run::new(start);
        let checked = catch_unwind(AssertUnwindSafe(|| {
            (self.steps)(&mut run);
            let report = run.report(start, self.name);
            check_report(start, &run, &report, self).unwrap_or_else(|e| panic!("{}: {e}", self.name));
            run.must_be(start, &self.end);
            report
        }));
        let report = match &checked {
            Ok(report) => report.clone(),
            Err(payload) => Report {
                status: "failed", failure: Some(failure_text(payload.as_ref())), order: run.rows.clone(),
                shares: catch_unwind(AssertUnwindSafe(|| shares_left(start, &run.world))).unwrap_or_default(),
                collateral: catch_unwind(AssertUnwindSafe(|| accounting(start, &run.world))).unwrap_or_default(),
                buffer_at_end: catch_unwind(AssertUnwindSafe(|| run.report(start, self.name).buffer_at_end)).unwrap_or_default(),
                ..Report::new(self.name)
            },
        };
        if let Some(folder) = folder { report.write(folder); }
        report.print();
        if let Err(payload) = checked { resume_unwind(payload); }
        // The file as it was written is the run's record.
        if let Some(folder) = folder {
            let file = serde_json::from_slice(&std::fs::read(folder.join(format!("{}.json", self.name))).unwrap()).unwrap();
            check_file(&serde_json::to_value(run.report(start, self.name)).unwrap(), &file).unwrap_or_else(|e| panic!("{}: {e}", self.name));
        }
        run
    }
    /// The case from a fresh start, written to the folder that `HARNESS_RESULTS` names, if it names one.
    #[track_caller]
    fn check(&self) -> Run {
        let folder = std::env::var_os("HARNESS_RESULTS").map(std::path::PathBuf::from);
        self.check_into(&start(), folder.as_deref())
    }
    /// The run without a file, for tests that look at it.
    #[track_caller]
    fn run(&self, start: &Start) -> Run { self.check_into(start, None) }
}
