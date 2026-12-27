// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The runs. Each states its order and the refusals it meets.

/// `start` asserts what the state holds; here its collateral is accounted for.
#[test]
fn the_state_every_run_starts_from_is_accounted_for() {
    let start = start();
    let state = accounting(&start, &start.world);
    assert_eq!(check_accounting(&start, &start.world, &state), Ok(()));
}

/// The traders leave, then the holders.
fn traders_first(start: &Start) -> Run {
    let (mut run, p, b) = (Run::new(start), start.p, start.other);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("sue");
    run.withdraw("vera");
    run.ask("carol");
    run.execute("bob");
    run.execute("carol");
    run.settle("alice");
    run.collect("alice");
    run.claim_fees("carol");
    run
}

#[test]
fn traders_leave_first() {
    let start = start();
    traders_first(&start).finish(&start, "traders-first", &[]);
}

#[test]
fn holders_leave_first() {
    let start = start();
    let (mut run, p, b) = (Run::new(&start), start.p, start.other);
    run.cannot_settle("alice", UNPAID_GAIN);
    run.ask("carol");
    run.execute("bob");
    run.execute("carol");
    run.cannot_settle("alice", UNPAID_GAIN);
    run.cannot_close("tom", p, LIQUIDATION);
    run.cannot_take_gain("sue");
    run.liquidate("tom", p);
    run.cannot_settle("alice", UNPAID_GAIN);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.settle("alice");
    for user in HOLDERS { run.collect(user); }
    run.withdraw("sue");
    run.withdraw("vera");
    run.claim_fees("carol");
    const SETTLE: (&str, &str, u32) = ("alice", "settle the locked shares", 1442);
    run.finish(&start, "holders-first", &[SETTLE, SETTLE, ("tom", "close", 107), ("sue", "withdraw the gain", 108), SETTLE]);
}

#[test]
fn traders_and_holders_leave_in_turns() {
    let start = start();
    let (mut run, p, b) = (Run::new(&start), start.p, start.other);
    run.close("sue", p);
    run.cannot_take_gain("sue");
    run.execute("bob");
    run.liquidate("tom", p);
    run.ask("carol");
    run.close("vera", p);
    run.execute("carol");
    run.close("vera", b);
    run.withdraw("vera");
    run.settle("alice");
    for user in HOLDERS { if run.world.exists(p.lot(at(user), LOT)) { run.collect(user); } }
    run.withdraw("sue");
    run.claim_fees("carol");
    run.finish(&start, "in-turns", &[("sue", "withdraw the gain", 108)]);
}

/// Slots after the last price from which a request without a later price is long cancellable, and from which Core
/// lets anyone wind the market down.
const QUIET: u64 = 3_500;

#[test]
fn everybody_leaves_after_the_prices_stopped() {
    let start = start();
    let (mut run, p, b) = (Run::new(&start), start.p, start.other);
    run.prices = false;
    run.cannot_execute("bob", NO_ROUND);
    run.cannot_cancel("bob", TOO_EARLY);
    run.later(QUIET);
    run.cancel("bob");
    run.cannot_close("tom", p, LIQUIDATION);
    run.liquidate("tom", p);
    run.cannot_settle("alice", OLD_PRICE);
    run.cannot_redeem("carol", NOT_ENDED);
    run.cannot_wind_down("alice", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("vera");
    run.later(STALE_SLOTS);
    run.cannot_settle("alice", WIND_DOWN);
    run.wind_down("carol", p);
    run.resolve("carol", p);
    run.claim("sue", p, portfolio_of("sue"));
    run.claim("sue", p, p.portfolio);
    run.withdraw("sue");
    run.withdraw("vera");
    run.settle("alice");
    run.collect("alice");
    run.redeem("carol");
    run.redeem("bob");
    run.claim_fees("carol");
    run.finish(&start, "prices-stopped", &[("bob", "execute", 1432), ("bob", "cancel the request", 1434), ("tom", "close", 107),
        ("alice", "settle the locked shares", 1471), ("carol", "redeem", 1407), ("alice", "wind the market down", 105),
        ("alice", "settle the locked shares", 1413)]);
}

/// Alice sends nothing after her request, and Carol nothing at all.
fn never_acts(start: &Start) -> Run {
    let (mut run, p, b) = (Run::new(start), start.p, start.other);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("sue");
    run.withdraw("vera");
    run.execute("bob");
    run.settle("bob");
    run.claim_fees("bob");
    run
}

#[test]
fn a_holder_who_never_acts_keeps_the_claim() {
    let start = start();
    never_acts(&start).finish(&start, "holder-never-acts", &[]);
}

/// Vera keeps her position in the pool's market. Prices keep arriving.
fn vera_stays(start: &Start) -> Run {
    let (mut run, p) = (Run::new(start), start.p);
    run.ask("carol");
    run.execute("bob");
    run.execute("carol");
    run.liquidate("tom", p);
    run.close("sue", p);
    run.cannot_settle("alice", UNPAID_GAIN);
    run.cannot_take_gain("sue");
    run.refresh("alice", "vera");
    run.cannot_settle("alice", NO_FREE_MONEY);
    run.withdraw("sue");
    run.claim_fees("carol");
    run
}
const VERA_STAYS: [(&str, &str, u32); 3] = [("alice", "settle the locked shares", 1442), ("sue", "withdraw the gain", 108),
    ("alice", "settle the locked shares", 1443)];

#[test]
fn a_trader_who_stays_holds_the_locked_shares_back() {
    let start = start();
    vera_stays(&start).finish(&start, "trader-stays", &VERA_STAYS);
}

/// The issuer freezes Core's vault. Positions are closed and shares are asked back; nothing leaves the vault.
#[test]
fn with_the_vault_frozen_nothing_leaves_it() {
    let start = start();
    let (mut run, p, b) = (Run::new(&start), start.p, start.other);
    run.world.patch(vault(), |a| a.data[108] = 2);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.cannot_withdraw("sue", ISSUER_FROZE);
    run.cannot_withdraw("vera", ISSUER_FROZE);
    run.ask("carol");
    run.cannot_execute("bob", ISSUER_FROZE);
    run.cannot_execute("carol", ISSUER_FROZE);
    run.cannot_settle_fees("alice", ISSUER_FROZE);
    run.cannot_settle("alice", ISSUER_FROZE);
    run.claim_fees("carol");
    run.finish(&start, "vault-frozen", &[("sue", "withdraw", 17), ("vera", "withdraw", 17), ("bob", "execute", 17), ("carol", "execute", 17),
        ("alice", "settle fees", 17), ("alice", "settle the locked shares", 17)]);
}

/// The issuer freezes Bob's account for the collateral: what is due to him waits for him.
#[test]
fn what_a_frozen_account_cannot_take_waits_for_its_owner() {
    let start = start();
    let (mut run, p, b) = (Run::new(&start), start.p, start.other);
    run.world.patch(quote_of("bob"), |a| a.data[108] = 2);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.ask("carol");
    run.execute("bob");
    run.close("vera", p);
    run.close("vera", b);
    run.execute("carol");
    run.settle("alice");
    run.collect("alice");
    run.cannot_collect("bob", BAD_DESTINATION);
    run.cannot_collect_request("bob", BAD_DESTINATION);
    run.withdraw("sue");
    run.withdraw("vera");
    run.claim_fees("carol");
    run.finish(&start, "payout-frozen", &[("bob", "collect the lot", 1428), ("bob", "collect what is owed", 1428)]);
}
