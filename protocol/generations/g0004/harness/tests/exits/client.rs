// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// `client/exits.mjs` against the accounts of a world, and its commands sent with the wallet's signature alone.

/// Nonces of the requests and the number of the lots that the states here use.
const NONCES: [u32; 9] = [0, 1, 11, 12, 21, 22, 31, 32, 101];
const LOT: u32 = 7;
const HOLDERS: [&str; 7] = ["alice", "bob", "carol", "tom", "una", "ida", "sue"];

fn built(value: &serde_json::Value) -> Instruction {
    let text = value["data"].as_str().unwrap();
    let data = (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect();
    let accounts = value["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
        pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
    }).collect();
    Instruction { program_id: value["program"].as_str().unwrap().parse().unwrap(), accounts, data }
}
fn number(v: &serde_json::Value) -> u64 { v.as_str().unwrap().parse().unwrap() }

/// The coin of a pool, as the client's configuration names it.
#[derive(Clone, Copy)]
struct Coin { pool: Pool }

impl Coin {
    fn site(&self) -> serde_json::Value {
        let s = self.pool.site;
        serde_json::json!({ "curve": curve_program().to_string(), "wrapper": wrapper().to_string(), "core": core().to_string(),
            "adapterProgram": adapter_program().to_string(), "matcherProgram": matcher_program().to_string(), "dex": dex().to_string(),
            "vault": vault().to_string(), "quoteMint": quote().to_string(), "tokenProgram": TOKEN.to_string(), "mint": s.mint.to_string(),
            "epoch": s.epoch })
    }
}

impl World {
    fn dumped(&self, k: &str) -> serde_json::Value {
        match self.sim.get_account(&k.parse().unwrap()) {
            None => serde_json::Value::Null,
            Some(a) => serde_json::json!({ "owner": a.owner.to_string(), "data": a.data.iter().map(|b| format!("{b:02x}")).collect::<String>() }),
        }
    }
    /// Runs the client, giving it the accounts it asks for until it answers.
    fn client(&self, coin: Coin, user: &str, command: Option<&str>, args: serde_json::Value) -> serde_json::Value {
        let p = &coin.pool;
        let listed: Vec<Address> = HOLDERS.iter().flat_map(|u| NONCES.iter().map(|n| p.request(at(u), *n))
            .chain([p.lot(at(u), LOT), portfolio_of(u)])).collect();
        let (slot, now) = self.now();
        let (base, per_byte) = self.rent_terms();
        let mut accounts = serde_json::Map::new();
        for _ in 0..16 {
            let input = serde_json::json!({ "site": coin.site(), "wallet": at(user).to_string(), "command": command, "args": args,
                "accounts": accounts, "listed": listed.iter().map(Address::to_string).collect::<Vec<_>>(),
                "clock": { "slot": slot.to_string(), "now": now.to_string() }, "rent": { "base": base, "perByte": per_byte } });
            let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/exit-vectors.mjs");
            let out = std::process::Command::new("node").arg(script).arg(input.to_string()).output().expect("node");
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            let answer: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            let Some(need) = answer["need"].as_array() else { return answer };
            for k in need.iter().map(|k| k.as_str().unwrap()) { accounts.insert(k.into(), self.dumped(k)); }
        }
        panic!("the client keeps asking for accounts");
    }
    /// What the client says of the user's holdings in the coin: holding, next command and refusal code.
    fn told(&self, coin: Coin, user: &str) -> Vec<String> {
        let shares = shares_of(user, self.curve(&coin.pool.site).key(crv::SHARES));
        let answer = self.client(coin, user, None, serde_json::json!({ "shareAccount": shares.to_string() }));
        answer["holdings"].as_array().unwrap().iter().map(|h| {
            let code = h["waits"]["code"].as_u64().map_or(String::new(), |c| format!(" {c}"));
            let waits = if h["waits"].is_null() { "" } else { " waits" };
            format!("{}: {}{waits}{code}", h["holding"].as_str().unwrap(), h["send"].as_str().unwrap_or("-"))
        }).collect()
    }
    fn command(&self, coin: Coin, user: &str, command: &str, mut args: serde_json::Value) -> Vec<Instruction> {
        let shares = shares_of(user, self.curve(&coin.pool.site).key(crv::SHARES));
        for (name, value) in [("userQuote", quote_of(user)), ("userShares", shares)] { args[name] = value.to_string().into(); }
        self.client(coin, user, Some(command), args)["built"].as_array().unwrap().iter().map(built).collect()
    }
    /// The command, signed by the user. Returns what the user's quote account gained.
    #[track_caller]
    fn does(&mut self, coin: Coin, user: &str, command: &str, args: serde_json::Value) -> u64 {
        let ixs = [vec![compute_limit(1_400_000)], self.command(coin, user, command, args)].concat();
        let cash = self.tokens(quote_of(user));
        let out = send_by(self, &wallet(user), &[], &ixs);
        assert!(out.accepted, "{user} {command}: {} from {}", out.error, out.program);
        self.tokens(quote_of(user)) - cash
    }
}
