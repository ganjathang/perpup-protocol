// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// `client/exits.mjs` against the accounts of the shared simulator, with either line's site.

/// What the client needs of a node besides the accounts: the clock and the rent of an account.
pub struct Node { pub slot: u64, pub now: i64, pub rent_base: u64, pub rent_per_byte: u64 }

fn built(value: &serde_json::Value) -> Instruction {
    let text = value["data"].as_str().unwrap();
    let data = (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect();
    let accounts = value["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
        pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
    }).collect();
    Instruction { program_id: value["program"].as_str().unwrap().parse().unwrap(), accounts, data }
}

pub fn command(sim: &Sim, node: Node, site: &serde_json::Value, wallet: Address, command: &str, args: &serde_json::Value) -> Vec<Instruction> {
    let mut accounts = serde_json::Map::new();
    for _ in 0..16 {
        let input = serde_json::json!({ "site": site, "wallet": wallet.to_string(), "command": command, "args": args, "accounts": accounts, "listed": [],
            "clock": { "slot": node.slot.to_string(), "now": node.now.to_string() }, "rent": { "base": node.rent_base, "perByte": node.rent_per_byte } });
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/exit-vectors.mjs");
        let out = std::process::Command::new("node").arg(script).arg(input.to_string()).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let answer: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let Some(need) = answer["need"].as_array() else { return answer["built"].as_array().unwrap().iter().map(built).collect() };
        for k in need.iter().map(|k| k.as_str().unwrap()) {
            let dumped = sim.get_account(&k.parse().unwrap()).map_or(serde_json::Value::Null, |a| serde_json::json!(
                { "owner": a.owner.to_string(), "data": a.data.iter().map(|b| format!("{b:02x}")).collect::<String>() }));
            accounts.insert(k.into(), dumped);
        }
    }
    panic!("the client keeps asking for accounts");
}
