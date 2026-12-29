// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! What a fill that adds leaves the pool with is at most two fifteenths of its money as notional, so the margin of a
//! quoted fill is funded. The client's quote and `poolCanFund` say the same from the same numbers.

use std::process::Command;

use generation_4_harness::TRADING_FEE_BPS;
use serde_json::Value;

use crate::world::{sell, Owner, World, MARK, ONE, WORKING};

/// The quote and `poolCanFund` for a close of `units` into a flat pool that has `money`.
fn client(money: u64, units: u64) -> Value {
    let module = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/matcher.mjs");
    let script = format!(
        "import {{quote, poolCanFund}} from '{module}';
         const settings = {{depth: 1n << 62n, halfSpread: 20n, skew: 3n, slope: 800n, maxOi: 200000000n,
           baseCapacity: 100000000n}};
         const ask = {{takerBuys: 0n, oldPrice: 0n, makerSide: 0n, qty: {units}n, mark: {MARK}n, bandBps: 1667n,
           makerContracts: 0n}};
         const market = {{imBps: 3334n, mmBps: 1667n, feeBps: {TRADING_FEE_BPS}n, minMargin: 1n}};
         const got = quote({{money: {money}n, ...settings}}, ask);
         console.log(JSON.stringify(got.error ? {{error: Number(got.error)}} : {{price: String(got.price), qty: String(got.qty),
           ok: poolCanFund({{capital: {money}n, totalLockedMm: 0n}}, ask, got, market)}}));"
    );
    let out = Command::new("node").args(["--input-type=module", "-e", &script]).output().expect("node");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

/// A flat pool that has `money` left, and two accounts that opened `units` against each other. The first of them then
/// hands its side to the pool.
fn hand_over(money: u64, units: u64) -> (World, Result<u64, String>) {
    let mut w = World::new(1_500 * ONE, WORKING);
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    if money < 1_500 * ONE { w.withdraw(&pool, 1_500 * ONE - money); }
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, units);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let got = w.fill(&a, sell(units).closing()).map(|q| q.price);
    (w, got)
}

#[test]
fn a_handover_is_filled_exactly_where_the_client_says_the_pool_can_fund_it() {
    let units = 40 * ONE;
    for money in [0, 1, 10, ONE, 10 * ONE, 100 * ONE, 300 * ONE, 1_500 * ONE] {
        let says = client(money, units);
        match hand_over(money, units) {
            (w, Ok(price)) => {
                assert!(says["ok"].as_bool().unwrap(), "money {money}: Core fills, the client says no");
                assert_eq!(price.to_string(), says["price"].as_str().unwrap());
                assert_eq!(w.position(w.pool.portfolio).to_string(), says["qty"].as_str().unwrap());
            }
            (w, Err(error)) => {
                assert_eq!(says["ok"].as_bool(), Some(false), "money {money}: {error}, the client says {says}");
                // Core's refusal: the margin of what the pool takes over (107), or its fee where the money is less (108).
                let fee = units / 10_000 * generation_4_harness::TRADING_FEE_BPS;
                assert!(error.contains("Custom(107)") || (money < fee && error.contains("Custom(108)")), "money {money}: {error}");
                assert_eq!(w.position(w.pool.portfolio), 0);
            }
        }
    }
}

/// A pool with nothing beyond its margin: the matcher quotes more, Core refuses it, and less is filled.
#[test]
fn a_pool_without_spare_margin_can_only_reduce() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    w.fill(&a, sell(40 * ONE)).unwrap();
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    w.refresh(pool.portfolio);
    // the initial margin of 40 contracts at a mark of 1 is 13.336
    let money = 13_336_000;
    let spare = w.money(pool.portfolio) - money;
    w.withdraw(&pool, spare);
    let other = w.owner(5_000 * ONE);
    let pair = w.trade_ix(&b, &other, 20 * ONE);
    w.send(&[pair], &[&b.key, &other.key]).unwrap();

    let error = w.fill(&b, sell(20 * ONE).closing()).unwrap_err();
    assert!(error.contains("Custom(107)"), "{error}");
    assert_eq!(w.position(pool.portfolio), 40 * ONE as i64);
    w.fill(&a, crate::world::buy(10 * ONE).closing()).unwrap();
    assert_eq!(w.position(pool.portfolio), 30 * ONE as i64);
}
