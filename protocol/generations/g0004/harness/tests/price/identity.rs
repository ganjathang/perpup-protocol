// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! An account of an AMM v4 source holds the bytes that it held before the price program read other venues, but for
//! the price of the last look at 216, which the program did not keep then. The other expected bytes are those of the
//! program of revision d298730, written by this same sequence.

use super::world::*;

const SMALL: Params = Params { n_min: 2, n_init: 3, ..WORKING };

fn hex(data: &[u8]) -> String {
    data.iter().map(|b| format!("{b:02x}")).collect()
}

/// Looks at fixed slots and times, the pool's vault moved before each, so that the account publishes.
fn run(w: &mut World, price: solana_address::Address, pool: &Pool, hop: Option<&Pool>) -> String {
    let start = word(&w.data(pool.coin_vault), 64);
    for i in 1..=12u64 {
        w.clock(1_000 + 20 * i, 1_760_000_000 + 5 * i as i64);
        w.change(pool.coin_vault, |a| set(&mut a.data, 64, start + start / 1_000 * (i % 3)));
        w.refresh(price, pool, hop).unwrap();
    }
    let mut data = w.data(price);
    // the price of the last look is checked by itself, and was 0 in the expected bytes
    assert_ne!(word(&data, 216), 0);
    set(&mut data, 216, 0);
    hex(&data)
}

#[test]
fn an_amm_v4_account_is_byte_for_byte_as_before() {
    let mut w = World::new();
    let sol = w.real("solusdc");
    let one = w.init(&sol, 0, SMALL).unwrap();
    let first = run(&mut w, one, &sol, None);
    let fart = w.real("fart");
    w.clock(1_000, 1_760_000_000);
    let two = w.init_hop(&fart, &sol, 0, SMALL).unwrap();
    let second = run(&mut w, two, &fart, Some(&sol));
    assert_eq!(first, ONE, "one pool");
    assert_eq!(second, TWO, "two pools");
}

const ONE: &str = "22f123639d7ef4cd000009010c00000076868a0300000000886e8b0300000000d80400000000000001069b8857feab8184fb687f634618c035dac439dc1aeb3b5598a0f0000000000176868a030000000012e8000000000000faffffff3c78e768000000003c78e768000000001000040096003200020003000500f401d8040000000000000000003d6e472e67a46ea6b4bd0bab9dfd35e2b4c72f1d6d59c2eab95c942573ad22f10000000000000000000000000000000000000000000000000000000000000000d804000000000000d80400000000000000000000000000000a00d8040000000000000000000000000000000000000000f0000000000000008209310c37040000000000000000000001000000000000000c0000000000000003000000000000000100000000000000";
const TWO: &str = "22f123639d7ef4cd010106010c00000067050100000000002405010000000000d804000000000000017978b714453cd3e87aeb1fc09bf067f96cd2d4d69b571395aa9bf186aff9da3f67050100000000004300000000000000faffffff3c78e768000000003c78e768000000001000040096003200020003000500f401d804000000000000000000a356b6952eef4901d963689703ab30c58e29d8f93e4463c7c88c6c895164e5f43d6e472e67a46ea6b4bd0bab9dfd35e2b4c72f1d6d59c2eab95c942573ad22f1d804000000000000d80400000000000000000000000000000b00d8040000000000000000000000000000000000000000f0000000000000008c900c9bc70100008209310c37040000fd260100000000000c0000000000000003000000000000000100000000000000";
