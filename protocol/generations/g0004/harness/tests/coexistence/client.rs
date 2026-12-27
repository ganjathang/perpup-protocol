// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// `client/exits.mjs` and `holdings.mjs` against the accounts of the shared simulator, with either line's site. The node
// the client reads is the simulator: nothing names a holder or a record for it.

/// What the client needs of a node besides the accounts: the clock and the rent of an account.
pub struct Node { pub slot: u64, pub now: i64, pub rent_base: u64, pub rent_per_byte: u64 }

pub fn built(value: &serde_json::Value) -> Instruction {
    let accounts = value["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
        pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
    }).collect();
    Instruction { program_id: value["program"].as_str().unwrap().parse().unwrap(), accounts, data: unhex(value["data"].as_str().unwrap()) }
}
fn unhex(text: &str) -> Vec<u8> { (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect() }
fn hex(data: &[u8]) -> String { data.iter().map(|b| format!("{b:02x}")).collect() }

fn dumped(sim: &Sim, k: &str) -> serde_json::Value {
    sim.get_account(&k.parse().unwrap()).map_or(serde_json::Value::Null, |a| serde_json::json!({ "owner": a.owner.to_string(), "data": hex(&a.data) }))
}

fn refusal(error: &str) -> serde_json::Value {
    let custom = error.split_once("Custom(").and_then(|(_, rest)| rest.split_once(')')).and_then(|(code, _)| code.parse::<u64>().ok());
    custom.map_or_else(|| error.into(), Into::into)
}

/// What the node answers to a simulation of `asked`: the refusal and the accounts asked for, afterwards.
fn simulates(sim: &Sim, signer: &Keypair, asked: &serde_json::Value) -> serde_json::Value {
    let ixs: Vec<Instruction> = asked["instructions"].as_array().unwrap().iter().map(built).collect();
    let message = v0::Message::try_compile(&signer.pubkey(), &ixs, sim.lookup_tables(), sim.latest_blockhash()).expect("compile");
    let tx = VersionedTransaction::try_new(VersionedMessage::V0(message), &[signer]).expect("sign");
    let (code, post) = match sim.simulate_transaction(tx) {
        Ok(done) => (serde_json::Value::Null, done.post_accounts),
        // A program's own code as the node's client reads it; any other refusal as its text.
        Err(failed) => (refusal(&format!("{:?}", failed.err)), vec![]),
    };
    let post: Vec<serde_json::Value> = asked["addresses"].as_array().unwrap().iter().map(|k| {
        let k: Address = k.as_str().unwrap().parse().unwrap();
        // A node answers every address asked for, also one that the transaction does not write.
        post.iter().find(|(a, _)| *a == k).map(|(_, a)| hex(solana_account::ReadableAccount::data(a)))
            .or_else(|| code.is_null().then(|| sim.get_account(&k).map(|a| hex(&a.data))).flatten())
            .map_or(serde_json::Value::Null, Into::into)
    }).collect();
    serde_json::json!({ "code": code, "post": post })
}

/// Runs the client, answering what it asks of the node until it answers: `holdings` without a command.
pub fn ask(sim: &Sim, node: Node, site: &serde_json::Value, signer: &Keypair, command: Option<&str>, args: &serde_json::Value) -> serde_json::Value {
    let (mut accounts, mut lists, mut simulated) = (serde_json::Map::new(), serde_json::Map::new(), serde_json::Map::new());
    for _ in 0..32 {
        let input = serde_json::json!({ "site": site, "wallet": signer.pubkey().to_string(), "command": command, "args": args,
            "accounts": accounts, "lists": lists, "simulated": simulated,
            "clock": { "slot": node.slot.to_string(), "now": node.now.to_string() }, "rent": { "base": node.rent_base, "perByte": node.rent_per_byte, "later": args["rentLater"] } });
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/exit-vectors.mjs");
        let out = std::process::Command::new("node").arg(script).arg(input.to_string()).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let answer: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        if let Some(need) = answer["need"].as_array() {
            for k in need.iter().map(|k| k.as_str().unwrap()) { accounts.insert(k.into(), dumped(sim, k)); }
        } else if let Some(program) = answer["list"].as_str() {
            let owned: Vec<String> = sim.owned_by(&program.parse().unwrap()).iter().map(Address::to_string).collect();
            lists.insert(program.into(), owned.into());
        } else if !answer["simulate"].is_null() {
            simulated.insert(answer["key"].as_str().unwrap().into(), simulates(sim, signer, &answer["simulate"]));
        } else {
            return answer;
        }
    }
    panic!("the client keeps asking");
}

/// The instructions of a command that the client builds.
#[track_caller]
pub fn command(sim: &Sim, node: Node, site: &serde_json::Value, signer: &Keypair, command: &str, args: &serde_json::Value) -> Vec<Instruction> {
    // The simulator's rent is above the usual rate, so the holder accepts it.
    let mut args = args.clone();
    args["maxRent"] = "100000000".into();
    let answer = ask(sim, node, site, signer, Some(command), &args);
    answer["built"].as_array().unwrap_or_else(|| panic!("{command}: {answer}")).iter().map(built).collect()
}
