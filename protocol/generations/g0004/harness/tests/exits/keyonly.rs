// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Out with the key and the node alone: the client is told no account, and pays to the wallet's associated ones.

impl World {
    /// The command as the client builds it from `args` only, accepted by the programs. Returns what it showed.
    #[track_caller]
    fn alone(&mut self, coin: Coin, user: &str, command: &str, args: serde_json::Value) -> serde_json::Value {
        let answer = self.client(coin, user, Some(command), args);
        let built = answer["built"].as_array().unwrap_or_else(|| panic!("{user} {command}: {answer}"));
        let ixs: Vec<Instruction> = built.iter().map(client::built).collect();
        let out = self.sends(user, &ixs);
        assert!(out.accepted, "{user} {command}: {} from {}", out.error, out.program);
        answer["summary"].clone()
    }
}

#[test]
fn a_holder_gets_out_with_the_key_and_the_node_alone() {
    let (mut world, p) = traded(&[("tom", 100 * USDC)]);
    let coin = Coin { pool: p };
    let size = world.capacity(&p) / 8;
    world.opens(&p, "tom", true, size);
    let usdc = |user: &str| associated(at(user), quote());

    let position = world.row(coin, "tom", "position");
    world.alone(coin, "tom", "close", serde_json::json!({ "portfolio": position["portfolio"], "limit": "1" }));
    let money = world.row(coin, "tom", "free trading money");
    world.alone(coin, "tom", "withdraw", serde_json::json!({ "portfolio": money["portfolio"] }));
    assert_eq!(world.tokens(usdc("tom")), number(&money["amount"]));

    assert_eq!(world.told(coin, "alice"), ["pool shares: request-redeem waits 1407"]);
    let shown = world.alone(coin, "alice", "request-redeem", serde_json::json!({ "minOut": "1", "maxForfeit": MAX.to_string() }));
    let asked = shown.as_array().unwrap().iter().find(|step| step["does"] == "asks to redeem").unwrap_or_else(|| panic!("{shown}"));
    assert_eq!(asked["paidTo"], usdc("alice").to_string());
    world.pass(1);
    world.priced_round(&p);
    let request = world.row(coin, "alice", "redemption request");
    assert_eq!((request["send"].as_str(), request["nonce"].as_u64()), (Some("execute"), asked["nonce"].as_u64()));
    world.alone(coin, "alice", "execute", serde_json::json!({ "nonce": request["nonce"] }));
    assert!(world.tokens(usdc("alice")) > 0);
}
