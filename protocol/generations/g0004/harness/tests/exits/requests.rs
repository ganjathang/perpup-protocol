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
        if row["state"] == "pricing window expired, anyone can return this request" {
            assert_eq!(send, "execute", "{label}");
            assert!(row["waits"].is_null(), "{label}");
            let mut execute = self.command(coin, "carol", "execute", serde_json::json!({ "nonce": 101 }));
            let instruction = execute.iter_mut().find(|ix| ix.program_id == wrapper() && ix.data == [21]).unwrap();
            instruction.accounts[0].pubkey = at("alice");
            let mut world = self.clone();
            let before = world.tokens(quote_of("carol"));
            let done = world.sends("alice", &execute);
            assert!(done.accepted, "{label}: told anyone can return it, got {}", done.error);
            assert_eq!(world.tokens(quote_of("carol")) - before, 25 * USDC, "{label}");
            return (send, code);
        }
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
    // From the end of the pricing window on it returns to its owner, whether prices still come or not.
    let window = posted.0 - made.0;
    assert!(window < 1_499, "{window}");
    assert_eq!(world.at_age(made, 1_499, 600).agrees(coin, "the last slot of the window"), told("-", None));
    assert_eq!(world.at_age(made, 1_500, 601).agrees(coin, "after the window"), told("execute", None));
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
    assert_eq!(world.at_age(made, 300, armed + 1_200).agrees(coin, "lapsed"), told("cancel", None));
    assert_eq!(world.at_age(made, 1_499, armed + 100).agrees(coin, "armed inside the pricing window"), told("-", Some(1438)));
    assert_eq!(world.at_age(made, 1_500, armed + 100).agrees(coin, "armed after the pricing window"), told("execute", None));
    assert_eq!(world.at_age(made, 3_428, armed + 100).agrees(coin, "armed before anyone can cancel"), told("execute", None));
    assert_eq!(world.at_age(made, 3_429, armed + 100).agrees(coin, "anyone can cancel or execute"), told("execute", None));
}
