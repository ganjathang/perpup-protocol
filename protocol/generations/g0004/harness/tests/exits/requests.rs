// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the client says of a pending request against what the Wrapper does with a cancellation, one step inside and
// one outside every boundary of `LpRules.lean`.

impl World {
    /// The client's next step for Carol's request and the code it names; the Wrapper has to agree about a cancel.
    #[track_caller]
    fn agrees(&self, coin: Coin, label: &str) -> (String, Option<u64>) {
        let row = self.row(coin, "carol", "deposit request");
        let (send, code) = (row["send"].as_str().unwrap_or("-").to_string(), row["waits"]["code"].as_u64());
        let ixs = self.command(coin, "carol", "cancel", serde_json::json!({ "nonce": 101 }));
        let out = self.clone().sends("carol", &ixs);
        match (send.as_str(), code) {
            ("cancel", _) => assert!(out.accepted, "{label}: told to cancel, got {}", out.error),
            (_, Some(code)) if [1434, 1435, 1438].contains(&code) => assert!(out.error.contains(&format!("Custom({code})")), "{label}: told {code}, got {}", out.error),
            _ => assert!(!out.accepted, "{label}: told {send} {code:?}, a cancel passes"),
        }
        // What is recommended is carried out.
        if send == "execute" {
            let execute = self.command(coin, "carol", "execute", serde_json::json!({ "nonce": 101 }));
            let done = self.clone().sends("carol", &execute);
            assert!(done.accepted, "{label}: told to execute, got {}", done.error);
        }
        (send, code)
    }
    fn at_age(&self, request: (u64, i64), age: u64, seconds: i64) -> World {
        let mut world = self.clone();
        world.clock(request.0 + age, request.1 + seconds);
        world
    }
}

fn asked() -> (World, Pool, (u64, i64)) {
    let (mut world, p) = traded(&[]);
    world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    let made = world.now();
    (world, p, made)
}

fn told(send: &str, code: Option<u64>) -> (String, Option<u64>) { (send.into(), code) }

#[test]
fn guidance_without_a_later_price() {
    let (world, p, made) = asked();
    let coin = Coin { pool: p };
    assert_eq!(world.at_age(made, 285, 114).agrees(coin, "early"), told("-", Some(1434)));
    assert_eq!(world.at_age(made, 286, 115).agrees(coin, "cancelable"), told("cancel", None));
}

#[test]
fn guidance_with_a_price_for_the_request() {
    let (mut world, p, made) = asked();
    let coin = Coin { pool: p };
    world.pass(200);
    world.priced_round(&p);
    let posted = world.now();
    assert_eq!(world.agrees(coin, "priced"), told("execute", None));
    // An interruption of the publication returns it to its owner.
    let quiet = posted.0 - made.0 + 3_429;
    assert_eq!(world.at_age(made, quiet - 1, 2_000).agrees(coin, "before the outage"), told("-", None));
    assert_eq!(world.at_age(made, quiet, 2_000).agrees(coin, "outage"), told("cancel", None));
    // With publications going on it stays the request's price until the expiry.
    let mut late = world.at_age(made, 411_000, 170_000);
    late.priced_round(&p);
    let (slot, now) = late.now();
    assert!(slot < made.0 + 411_428);
    assert_eq!(late.at_age(made, 411_428, now - made.1 + 1).agrees(coin, "before the expiry"), told("-", None));
    assert_eq!(late.at_age(made, 411_429, now - made.1 + 2).agrees(coin, "expired"), told("cancel", None));
}

#[test]
fn guidance_while_a_movement_limit_is_armed() {
    let (mut world, p, made) = asked();
    let coin = Coin { pool: p };
    world.pass(4);
    let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, 65_000_000) };
    world.deliver(&round);
    assert_eq!(world.data(p.reference())[13], 1, "the limit is armed");
    let armed = world.now().1 - made.1;
    assert_eq!(world.at_age(made, 286, 115).agrees(coin, "armed"), told("-", Some(1438)));
    assert_eq!(world.at_age(made, 300, armed + 1_199).agrees(coin, "still armed"), told("-", Some(1438)));
    assert_eq!(world.at_age(made, 3_000, armed + 1_200).agrees(coin, "lapsed"), told("cancel", None));
    assert_eq!(world.at_age(made, 3_428, armed + 100).agrees(coin, "armed before the return"), told("-", Some(1438)));
    assert_eq!(world.at_age(made, 3_429, armed + 100).agrees(coin, "return"), told("cancel", None));
}
