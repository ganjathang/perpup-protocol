// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! A quote is not a fill: Core refuses a close when the pool's money cannot fund the margin of what it takes over.
//! The client's `poolCanFund` has to say so from the same numbers, to the last millionth.

use std::process::Command;

use serde_json::Value;

use crate::world::{sell, Owner, World, MARK, ONE, WORKING};

/// The quote and `poolCanFund` for a close of `units` into a pool that holds `held` and has `money`, and the least
/// money at which the client says yes.
fn client(money: u64, held: u64, units: u64) -> Value {
    let module = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/matcher.mjs");
    let side = u64::from(held > 0);
    let script = format!(
        "import {{quote, poolCanFund}} from '{module}';
         const settings = {{depth: 1n << 62n, halfSpread: 20n, skew: 3n, slope: 800n, maxOi: 200000000n,
           baseCapacity: 100000000n}};
         const ask = {{takerBuys: 0n, oldPrice: 0n, makerSide: {side}n, qty: {units}n, mark: {MARK}n, bandBps: 1667n,
           makerContracts: {held}n}};
         const market = {{imBps: 3334n, mmBps: 1667n, feeBps: 10n, minMargin: 1n}};
         const at = money => {{
           const got = quote({{money, ...settings}}, ask, true);
           return {{price: String(got.price), ok: poolCanFund({{capital: money, totalLockedMm: 0n}}, ask, got, market)}};
         }};
         let [low, high] = [0n, 1000000000n];
         while (low < high) {{ const mid = (low + high) / 2n; if (at(mid).ok) high = mid; else low = mid + 1n; }}
         console.log(JSON.stringify({{...at({money}n), least: String(low)}}));"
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
    w.withdraw(&pool, 1_500 * ONE - money);
    let (a, b) = (w.owner(5_000 * ONE), w.owner(5_000 * ONE));
    let pair = w.trade_ix(&a, &b, units);
    w.send(&[pair], &[&a.key, &b.key]).unwrap();
    let got = w.fill(&a, sell(units).closing()).map(|q| q.price);
    (w, got)
}

#[test]
fn a_pool_without_the_money_cannot_take_over() {
    let units = 40 * ONE;
    let least: u64 = client(0, 0, units)["least"].as_str().unwrap().parse().unwrap();
    for money in [0, ONE, 10 * ONE, least - 1, least, least + 1, 20 * ONE] {
        let says = client(money, 0, units);
        let (w, got) = hand_over(money, units);
        match got {
            Ok(price) => {
                assert!(says["ok"].as_bool().unwrap(), "money {money}: Core fills, the client says no");
                assert_eq!(price.to_string(), says["price"].as_str().unwrap());
            }
            Err(error) => {
                assert!(!says["ok"].as_bool().unwrap(), "money {money}: {error}, the client says yes");
                assert_eq!(w.position(w.pool.portfolio), 0);
            }
        }
    }
    println!("40 contracts into a flat pool at a mark of 1: Core needs {least} millionths of the pool's money");
}

/// The same for a pool that holds a position and has nothing beyond its margin: more is refused, less is filled.
#[test]
fn a_pool_at_its_margin_can_only_reduce() {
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

    let says = client(money, 40 * ONE, 20 * ONE);
    assert!(!says["ok"].as_bool().unwrap());
    w.fill(&b, sell(20 * ONE).closing()).unwrap_err();
    assert_eq!(w.position(pool.portfolio), 40 * ONE as i64);
    w.fill(&a, crate::world::buy(10 * ONE).closing()).unwrap();
    assert_eq!(w.position(pool.portfolio), 30 * ONE as i64);
}
