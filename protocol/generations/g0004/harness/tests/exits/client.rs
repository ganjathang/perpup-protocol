// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// `client/exits.mjs` against the accounts of a world, and its commands sent with the wallet's signature alone. The
// node it reads is the simulator: nothing names a holder or a record for it.

/// The number of the lots that the states here use.
const LOT: u32 = 7;
const MAX_RENT: u64 = 100_000_000;

fn number(v: &serde_json::Value) -> u64 { v.as_str().unwrap().parse().unwrap() }

/// The coin of a pool, as the client's configuration names it.
#[derive(Clone, Copy)]
struct Coin { pool: Pool }

impl Coin {
    fn site(&self) -> serde_json::Value {
        let s = self.pool.site;
        serde_json::json!({ "register": register().to_string(), "curve": curve_program().to_string(), "wrapper": wrapper().to_string(),
            "core": core().to_string(), "adapterProgram": adapter_program().to_string(), "matcherProgram": matcher_program().to_string(),
            "dex": dex().to_string(), "vault": vault().to_string(), "quoteMint": quote().to_string(), "tokenProgram": TOKEN.to_string(),
            "mint": s.mint.to_string(), "epoch": s.epoch, "terms": s.terms.named(s.mint) })
    }
}

impl World {
    fn client(&self, coin: Coin, user: &str, command: Option<&str>, args: serde_json::Value) -> serde_json::Value {
        let (slot, now) = self.now();
        let (rent_base, per_byte) = self.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte: per_byte * args["rentTimes"].as_u64().unwrap_or(1) };
        let mut site = coin.site();
        for (name, value) in args["site"].as_object().into_iter().flatten() { site[name] = value.clone(); }
        // The simulator's rent is above the usual rate, so the holder accepts it.
        let mut args = args;
        if args["maxRent"].is_null() { args["maxRent"] = MAX_RENT.to_string().into(); }
        client::ask(&self.sim, node, &site, &wallet(user), command, &args)
    }
    fn holdings(&self, coin: Coin, user: &str) -> Vec<serde_json::Value> {
        let answer = self.client(coin, user, None, serde_json::json!({}));
        answer["holdings"].as_array().unwrap_or_else(|| panic!("{answer}")).clone()
    }
    /// What the client says of the user's holdings in the coin: holding, next command and refusal code.
    fn told(&self, coin: Coin, user: &str) -> Vec<String> {
        self.holdings(coin, user).iter().map(|h| {
            let code = h["waits"]["code"].as_u64().map_or(String::new(), |c| format!(" {c}"));
            let waits = if h["waits"].is_null() { "" } else { " waits" };
            format!("{}: {}{waits}{code}", h["holding"].as_str().unwrap(), h["send"].as_str().unwrap_or("-"))
        }).collect()
    }
    /// The command for the world's accounts of the user, where `args` names no other.
    fn asks_client(&self, coin: Coin, user: &str, command: &str, mut args: serde_json::Value) -> Result<Vec<Instruction>, String> {
        let shares = shares_of(user, self.curve(&coin.pool.site).key(crv::SHARES));
        for (name, value) in [("userQuote", quote_of(user)), ("userShares", shares)] {
            if args[name].is_null() { args[name] = value.to_string().into(); }
        }
        let answer = self.client(coin, user, Some(command), args);
        match answer["error"].as_str() {
            Some(error) => Err(error.into()),
            None => Ok(answer["built"].as_array().unwrap().iter().map(client::built).collect()),
        }
    }
    #[track_caller]
    fn command(&self, coin: Coin, user: &str, command: &str, args: serde_json::Value) -> Vec<Instruction> {
        self.asks_client(coin, user, command, args).unwrap_or_else(|e| panic!("{user} {command}: {e}"))
    }
    /// Sends what the client puts ahead of the command, a slot apart, until it gives the command itself: the arguments for that.
    #[track_caller]
    fn brings_prices(&mut self, coin: Coin, user: &str, command: &str, mut args: serde_json::Value) -> serde_json::Value {
        for _ in 0..8 {
            let mut asked = args.clone();
            asked["userQuote"] = quote_of(user).to_string().into();
            asked["userShares"] = shares_of(user, self.curve(&coin.pool.site).key(crv::SHARES)).to_string().into();
            let answer = self.client(coin, user, Some(command), asked);
            if !answer["pricesFirst"].is_string() { return args; }
            let ixs: Vec<Instruction> = answer["built"].as_array().unwrap().iter().map(client::built).collect();
            assert!(ixs.iter().all(|ix| ix.program_id != wrapper() || ix.data[0] != 21), "{user} {command}: the price goes alone");
            let out = self.sends(user, &ixs);
            assert!(out.accepted, "{user} {command}, its price: {} from {}", out.error, out.program);
            self.pass(1);
            args["pricesSent"] = true.into();
        }
        panic!("{user} {command}: the market does not take the price");
    }
    /// The client refuses to build the command and says `why`.
    #[track_caller]
    fn declines(&self, coin: Coin, user: &str, command: &str, args: serde_json::Value, why: &str) {
        match self.asks_client(coin, user, command, args) {
            Err(e) => assert!(e.contains(why), "{e}"),
            Ok(_) => panic!("{user} {command} was built, expected: {why}"),
        }
    }
    /// What the program answers to the instructions, signed and paid by the user.
    fn sends(&mut self, user: &str, ixs: &[Instruction]) -> Outcome {
        send_by(self, &wallet(user), &[], &[&[compute_limit(1_400_000)], ixs].concat())
    }
    /// The command, signed by the user. Returns what the user's quote account gained.
    #[track_caller]
    fn does(&mut self, coin: Coin, user: &str, command: &str, args: serde_json::Value) -> u64 {
        let args = if command == "execute" { self.brings_prices(coin, user, command, args) } else { args };
        let ixs = self.command(coin, user, command, args);
        let cash = self.tokens(quote_of(user));
        let out = self.sends(user, &ixs);
        assert!(out.accepted, "{user} {command}: {} from {}", out.error, out.program);
        self.tokens(quote_of(user)) - cash
    }
}
