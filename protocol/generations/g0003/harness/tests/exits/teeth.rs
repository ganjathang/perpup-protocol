// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Do the second books notice a platform that computes wrongly? Each case runs the same steps twice: with the
// platform as it is, and with one number written into an account or one line of the Wrapper changed. The accounts of the changed platform
// agree with each other, so only a second calculation can find the error.

impl Suite {
    /// The audit is silent on the platform as it is and names each of `found` on the changed one.
    fn noticed(&mut self, name: &str, proves: &str, start: &Life, change: impl Fn(&mut World), run: impl Fn(&mut Life), found: &[&str]) {
        let (mut right, mut wrong) = (start.clone(), start.clone());
        change(&mut wrong.world);
        run(&mut right);
        run(&mut wrong);
        let constructed = wrong.world.sim.constructed();
        self.sequence(name, proves, |steps| {
            steps.constructed = constructed;
            steps.transactions = right.transactions + wrong.transactions;
            steps.check(right.wrong.is_empty(), format!("unchanged: no difference {}", right.wrong.join(" | ")).trim_end());
            // Only what the audit after a step says; the comparison with the LP reference does not count.
            let audits: Vec<&String> = wrong.wrong.iter().filter(|w| w.contains("after ")).collect();
            for line in found {
                let first = audits.iter().find_map(|w| w.split([';', ':']).find(|part| part.contains(line)).map(str::trim));
                steps.check(first.is_some(), &format!("changed: the books report {}", first.unwrap_or(line)));
            }
        });
    }
}

fn teeth_cases(s: &mut Suite) {
    s.group = "BOOKS-TEETH";
    let mut open = Life::new();
    open.trader(TESS, 40 * USDC);
    let (market, matcher) = (open.m[0].market, open.m[0].matcher);
    s.noticed("a spread of 16 instead of 15 basis points", "The price of a fill is computed, not read", &open, |w| w.patch_u64(matcher, 144, w.u(matcher, 144) + 1),
        |l| l.trade(0, TESS, true, 100_000), &["price of the last fill of pool 0", "free collateral of tess", "free collateral of pool 0"]);

    let mut held = open.clone();
    held.trade(0, TESS, true, 400_000);
    let settled = |l: &mut Life| { l.mark_to(0, START * 101 / 100); for k in [l.m[0].portfolio, portfolio_of(TESS)] { l.refresh(0, k); } };
    s.noticed("an initial margin of 33.35 instead of 33.34 percent", "The margin is computed from the position and the mark", &held, |w| w.patch_u64(market, 128, w.u(market, 128) + 1), settled,
        &["initial margin of tess in market 0", "initial margin of pool 0 in market 0"]);
    s.noticed("a maintenance margin of 16.68 instead of 16.67 percent", "The locked collateral follows from the computed margin", &held, |w| w.patch_u64(market, 136, w.u(market, 136) + 1), settled,
        &["maintenance margin of tess in market 0", "locked collateral of tess in market 0"]);

    s.noticed("a redemption that pays a hundredth less and locks it", "The part paid now and the part locked are computed separately", &held, |w| w.sim.replace_program(wrapper(), &elf("FAULT_SPLIT")),
        |l| { l.leaves(0, "alice", 1); }, &["the wallet of alice", "locked shares of pool 0", "shares of lot 0 of pool 0", "free collateral of pool 0"]);

    let ended = Life::with_a_haircut();
    s.noticed("a resolution ratio one hundredth too small", "Every payout follows from the losses paid in and the claims, added up from the start", &ended, |w| w.patch_u64(market, 272, w.u(market, 272) / 100 * 99),
        |l| for (user, _) in PAID_SHORT { l.claims(0, portfolio_of(user)); }, &["money for the claims of market 0", "free collateral of tess", "free collateral of uma", "fees of market 0"]);
}
