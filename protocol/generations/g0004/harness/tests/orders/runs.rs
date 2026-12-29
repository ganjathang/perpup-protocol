// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The runs. Each states its order, the refusals it meets and the state it ends in, with the amounts at a trading fee of
// 10 basis points.
//
// The amounts written down here are regression values: they were taken from a run and show that a change moves money. What an
// amount has to be is checked independently of them, by the books of `books.rs` and the accounting of `ledger.rs` over every run.

/// Nothing of anybody's waits: no position, no claim, no share of the pool's market.
const NOBODY_HAS_SHARES: [(u64, u64); 3] = [(0, 0); 3];
/// The vault then holds the second market's buffer, fees and pool, and the first market's buffer until it is resolved.
const LEFT_BEFORE_RESOLUTION: u64 = 507_864_426;

/// The traders leave, then the holders.
fn traders_first(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("sue");
    run.withdraw("vera");
    run.ask("carol");
    run.execute("bob");
    run.execute("carol");
    run.claim_fees("carol");
}
const TRADERS_FIRST: Case = Case { name: "traders-first", steps: traders_first, refusals: &[],
    end: End { positions: &[], resolved: false, waiting: &[], shares: NOBODY_HAS_SHARES, vault: LEFT_BEFORE_RESOLUTION } };

/// The holders ask while the traders are still in. Each gets what is free, and comes back for the rest once it is.
/// Alice has nothing left after the request that the start executed.
fn holders_first(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.ask("carol");
    run.execute("bob");
    run.execute("carol");
    run.cannot_close("tom", p, LIQUIDATION);
    run.cannot_take_gain("sue");
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    for user in ["bob", "carol"] { run.leave(user); }
    run.withdraw("sue");
    run.withdraw("vera");
    run.claim_fees("carol");
}
const HOLDERS_FIRST: Case = Case { name: "holders-first", steps: holders_first,
    refusals: &[("tom", "close", 107, 10), ("sue", "withdraw the gain", 108, 7)],
    end: End { positions: &[], resolved: false, waiting: &[], shares: NOBODY_HAS_SHARES, vault: LEFT_BEFORE_RESOLUTION } };

fn in_turns(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.close("sue", p);
    run.cannot_take_gain("sue");
    run.execute("bob");
    run.liquidate("tom", p);
    run.ask("carol");
    run.close("vera", p);
    run.execute("carol");
    run.close("vera", b);
    run.withdraw("vera");
    run.leave("bob");
    run.withdraw("sue");
    run.claim_fees("carol");
}
const IN_TURNS: Case = Case { name: "in-turns", steps: in_turns, refusals: &[("sue", "withdraw the gain", 108, 7)],
    end: End { positions: &[], resolved: false, waiting: &[], shares: NOBODY_HAS_SHARES, vault: LEFT_BEFORE_RESOLUTION } };

/// Slots after the last price from which a request without a later price is long cancellable, and from which Core
/// lets anyone wind the market down.
const QUIET: u64 = 3_500;

fn prices_stopped(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.prices = false;
    run.cannot_execute("bob", NO_ROUND);
    run.cannot_cancel("bob", TOO_EARLY);
    run.later(QUIET);
    run.cancel("bob");
    run.cannot_close("tom", p, LIQUIDATION);
    run.liquidate("tom", p);
    run.cannot_redeem("carol", NOT_ENDED);
    run.cannot_wind_down("alice", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("vera");
    run.later(STALE_SLOTS);
    run.wind_down("carol", p);
    run.resolve("carol", p);
    run.claim("sue", p, portfolio_of("sue"));
    run.withdraw("sue");
    run.withdraw("vera");
    run.redeem("carol");
    run.redeem("bob");
    run.claim_fees("carol");
    assert!(run.rows.iter().any(|e| (e.by, e.does) == ("sue", "claim the gain") && e.amount > 0 && e.gain_share_not_paid == 0), "Sue's claim is paid in full");
    assert_eq!(run.world.u(run.p.market, mkt::BUFFER) + run.world.u(run.p.market, mkt::REWARD) + run.world.total(&run.p), 0, "nothing is left of the market");
}
const PRICES_STOPPED: Case = Case { name: "prices-stopped", steps: prices_stopped,
    refusals: &[("bob", "execute", 1432, 21), ("bob", "cancel the request", 1434, 22), ("tom", "close", 107, 10),
        ("carol", "redeem", 1407, 7), ("alice", "wind the market down", 105, 14)],
    end: End { positions: &[], resolved: true, waiting: &[], shares: NOBODY_HAS_SHARES, vault: 505_372_271 } };

/// Alice sends nothing after the request that the start already executed, and Carol nothing at all.
fn never_acts(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("sue");
    run.withdraw("vera");
    run.execute("bob");
    run.claim_fees("bob");
}
const NEVER_ACTS: Case = Case { name: "holder-never-acts", steps: never_acts, refusals: &[],
    end: End { positions: &[], resolved: false, shares: [(0, 0), (0, 0), (96_847_082_922, 0)], vault: 1_005_181_330,
        waiting: &[("pool A", "free shares of carol", 497_316_904)] } };

/// Bob does not execute the request that he made before the start, and Carol sends nothing: both claims wait.
fn two_holders_wait(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.close("vera", p);
    run.close("vera", b);
    run.withdraw("sue");
    run.withdraw("vera");
}
const TWO_HOLDERS_WAIT: Case = Case { name: "two-holders-wait", steps: two_holders_wait, refusals: &[],
    end: End { positions: &[], resolved: false, shares: [(0, 0), (0, 1_049_867_655), (96_847_082_922, 0)], vault: 1_010_561_689,
        waiting: &[("fee escrow A", "held fees", 16_712), ("pool A", "free shares of bob", 5_391_026), ("pool A", "free shares of carol", 497_305_678)] } };

/// Vera keeps her position in the pool's market. Prices keep arriving.
fn vera_stays(run: &mut Run) {
    let p = run.p;
    run.ask("carol");
    run.execute("bob");
    run.execute("carol");
    run.liquidate("tom", p);
    run.close("sue", p);
    run.cannot_take_gain("sue");
    run.refresh("alice", "vera");
    run.leave("carol");
    run.withdraw("sue");
    run.claim_fees("carol");
}
const VERA_STAYS: Case = Case { name: "trader-stays", steps: vera_stays, refusals: &[("sue", "withdraw the gain", 108, 7)],
    end: End { positions: &[("vera", "A"), ("vera", "B"), ("pool", "A"), ("pool", "B")], resolved: false,
        shares: [(0, 0), (0, 0), (13_135_558_572, 0)], vault: 681_201_698,
        waiting: &[("pool A", "free shares of carol", 75_055_466), ("portfolio of vera", "free money", 96_294_340),
            ("portfolio of vera", "locked margin", 2_000_000)] } };

/// The issuer freezes Core's vault. Positions are closed and shares are asked back, and nothing leaves the vault until
/// the issuer thaws it. Then everybody takes what waited.
fn vault_frozen(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    let at_the_freeze = run.world.tokens(vault());
    run.issuer(vault(), FROZEN_STATE);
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
    run.claim_fees("carol");
    // The treasury's fees were in their escrow already; nothing has left the vault since the freeze.
    assert_eq!(run.world.tokens(vault()), at_the_freeze, "the vault");
    run.still_waits(&VAULT_FROZEN_WAITS);
    run.issuer(vault(), THAWED);
    run.withdraw("sue");
    run.withdraw("vera");
    run.execute("bob");
    run.execute("carol");
    run.claim_fees("carol");
}
const VAULT_FROZEN_WAITS: End = End { positions: &[], resolved: false, shares: [(0, 0), (0, 1_049_867_655), (0, 96_847_082_922)], vault: 1_212_143_146,
    waiting: &[("pool A", "free shares of bob", 5_391_026), ("pool A", "free shares of carol", 497_305_678),
        ("portfolio of sue", "free money", 103_307_172), ("portfolio of vera", "free money", 98_274_285)] };
const VAULT_FROZEN: Case = Case { name: "vault-frozen", steps: vault_frozen,
    refusals: &[("sue", "withdraw", 17, 7), ("vera", "withdraw", 17, 7), ("bob", "execute", 17, 21), ("carol", "execute", 17, 21), ("alice", "settle fees", 17, 9)],
    end: End { positions: &[], resolved: false, waiting: &[], shares: NOBODY_HAS_SHARES, vault: LEFT_BEFORE_RESOLUTION } };

/// The issuer freezes Bob's account for the collateral: what is due to him waits for him, and he collects it once the
/// account is thawed.
fn payout_frozen(run: &mut Run) {
    let (p, b) = (run.p, run.other);
    run.issuer(quote_of("bob"), FROZEN_STATE);
    run.liquidate("tom", p);
    run.close("sue", p);
    run.ask("carol");
    run.execute("bob");
    run.close("vera", p);
    run.close("vera", b);
    run.execute("carol");
    run.cannot_collect_request("bob", BAD_DESTINATION);
    run.withdraw("sue");
    run.withdraw("vera");
    run.claim_fees("carol");
    run.still_waits(&PAYOUT_FROZEN_WAITS);
    run.issuer(quote_of("bob"), THAWED);
    run.collect_request("bob");
    run.leave("bob");
    must_equal(&run.book.paid["bob"], &run.books.holders[holder("bob")].paid, &5_362_281, "all that waited for Bob");
}
const PAYOUT_FROZEN_WAITS: End = End { positions: &[], resolved: false, shares: NOBODY_HAS_SHARES, vault: LEFT_BEFORE_RESOLUTION,
    waiting: &[("deposit escrow A", "owed payout of bob", 5_362_281)] };
const PAYOUT_FROZEN: Case = Case { name: "payout-frozen", steps: payout_frozen,
    refusals: &[("bob", "collect what is owed", 1428, 23)],
    end: End { positions: &[], resolved: false, waiting: &[], shares: NOBODY_HAS_SHARES, vault: LEFT_BEFORE_RESOLUTION } };

/// `start` asserts what the state holds; here its collateral is accounted for.
#[test]
fn the_state_every_run_starts_from_is_accounted_for() {
    let start = start();
    let state = accounting(&start, &start.world);
    assert_eq!(check_accounting(&start, &start.world, &state), Ok(()));
}
#[test]
fn traders_leave_first() { TRADERS_FIRST.check(); }
#[test]
fn holders_leave_first() { HOLDERS_FIRST.check(); }
#[test]
fn traders_and_holders_leave_in_turns() { IN_TURNS.check(); }
#[test]
fn everybody_leaves_after_the_prices_stopped() { PRICES_STOPPED.check(); }
#[test]
fn a_holder_who_never_acts_keeps_the_claim() { NEVER_ACTS.check(); }
#[test]
fn a_trader_who_stays_holds_the_reserve_back() { VERA_STAYS.check(); }
#[test]
fn with_the_vault_frozen_nothing_leaves_it() { VAULT_FROZEN.check(); }
#[test]
fn what_a_frozen_account_cannot_take_waits_for_its_owner() { PAYOUT_FROZEN.check(); }

/// What each participant is paid in the orders in which every holder leaves, and what each step of the holders' shares
/// is not paid of the pool's unpaid gain and of the buffer. Tom is paid nothing in any of them.
#[test]
fn the_order_changes_what_each_holder_gets() {
    const PARTICIPANTS: [&str; 5] = ["alice", "bob", "carol", "sue", "vera"];
    let start = start();
    let outcome = |case: &Case| {
        let run = case.run(&start);
        let paid = PARTICIPANTS.map(|user| run.book.paid.get(user).copied().unwrap_or(0));
        let books: Vec<u64> = run.books.holders.iter().map(|h| h.paid).chain(run.books.withdrawn[1..].iter().copied()).collect();
        assert_eq!(paid.to_vec(), books, "{}: what each is paid", case.name);
        let steps: Vec<(&str, u64, u64)> = run.rows.iter().filter(|e| e.gain_share_not_paid + e.buffer_share_not_paid > 0)
            .map(|e| (e.by, e.gain_share_not_paid, e.buffer_share_not_paid)).collect();
        let forgone: Vec<(&str, u64, u64)> = run.books.forgone.iter().filter(|(_, gain, buffer)| gain + buffer > 0).map(|(by, gain, buffer)| (HOLDERS[*by], *gain, *buffer)).collect();
        assert_eq!(steps, forgone, "{}: what the shares are not paid", case.name);
        (paid, steps)
    };
    let (traders, holders) = (outcome(&TRADERS_FIRST), outcome(&HOLDERS_FIRST));
    let (turns, stopped) = (outcome(&IN_TURNS), outcome(&PRICES_STOPPED));
    if TRADING_FEE_BPS != RECORDED_FEE_BPS { return; }
    let paid = [
        [0, 5_380_247, 497_316_904, 103_307_172, 98_274_285],
        [0, 5_254_950, 497_442_244, 103_307_129, 98_274_285],
        [0, 5_255_110, 497_455_512, 103_292_810, 98_274_285],
        [0, 5_417_723, 499_768_339, 103_308_856, 98_275_957],
    ];
    assert_eq!([traders.0, holders.0, turns.0, stopped.0], paid);
    let from_traders_first = |other: [u64; 5]| std::array::from_fn::<i64, 5, _>(|i| other[i] as i64 - traders.0[i] as i64);
    assert_eq!(from_traders_first(holders.0), [0, -125_297, 125_340, -43, 0], "holders first");
    assert_eq!(from_traders_first(turns.0), [0, -125_137, 138_608, -14_362, 0], "in turns");
    assert_eq!(from_traders_first(stopped.0), [0, 37_476, 2_451_435, 1_684, 1_672], "after the prices stopped");
    // The sender of a step, and what its shares were not paid of the gain and of the buffer as they stood then. Both
    // stay where they are, so a later step is quoted on them again.
    assert_eq!([traders.1, holders.1, turns.1, stopped.1], [
        vec![("bob", 0, 26_727), ("carol", 0, 2_492_155)],
        vec![("bob", 125_452, 42_897), ("carol", 9_524_702, 3_256_866), ("carol", 0, 2_492_155)],
        vec![("bob", 125_452, 42_897), ("carol", 0, 2_492_155)],
        vec![],
    ]);
}

/// The buffer of an unresolved market has no holder left to go to once every share is redeemed.
#[test]
fn the_buffer_without_holders_is_the_treasurys() {
    let start = start();
    let buffer = |case: &Case, whose: &str, recorded: u64| {
        let run = case.run(&start);
        let left = run.report(&start, case.name).buffer_at_end;
        assert_eq!(left.whose, whose, "{}", case.name);
        must_equal(&left.amount, &run.books.markets[0].buffer, &recorded, case.name);
    };
    for case in [&TRADERS_FIRST, &HOLDERS_FIRST, &IN_TURNS] { buffer(case, "the treasury, after the resolution", 2_492_155); }
    buffer(&VERA_STAYS, "the pool's holders, after the resolution", 2_492_155);
    // After the resolution the holders who redeemed took it with their shares.
    buffer(&PRICES_STOPPED, "nobody, nothing is left", 0);
}
