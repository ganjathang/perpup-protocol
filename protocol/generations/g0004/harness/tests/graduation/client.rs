// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The client builds the same two instructions as this harness and reads the pool record.

fn built(value: &serde_json::Value) -> Instruction {
    let text = value["data"].as_str().unwrap();
    let data = (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect();
    let accounts = value["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
        pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
    }).collect();
    Instruction { program_id: value["program"].as_str().unwrap().parse().unwrap(), accounts, data }
}

impl World {
    /// The capital that a graduation of mint A's curve starts with, or has started with.
    fn capital_to_come(&self) -> u64 {
        let c = self.curve(&site_a());
        if c.phase() == GRADUATED { c.u(crv::CAPITAL_PAID) } else { self.terms(2 * DEPTH).capital }
    }
    /// What `client/graduation-vectors.mjs` builds for this world.
    fn from_client(&self, pool: Option<&Pool>) -> serde_json::Value {
        let site = site_a();
        let (release, version) = self.destination(&site);
        let (rent_base, rent_per_byte) = self.rent_terms();
        let text = |k: Address| k.to_string();
        let words = |k: &[u8; 32]| key(*k).to_string();
        let input = serde_json::json!({
            "manifest": {
                "platform": { "curve": text(curve_program()), "register": text(register()), "quoteMint": text(quote()), "tokenProgram": text(TOKEN) },
                "release": {
                    "wrapper": text(wrapper()), "components": [words(&ids::COMPONENTS[0]), words(&ids::COMPONENTS[1]), words(&ids::COMPONENTS[2])],
                    "feedProgram": text(feed()), "preState": text(dex()), "vault": text(vault()), "verifier": text(verifier()),
                    "sequence": u64_at(&self.data(release), 8),
                },
            },
            "curve": { "mint": text(site.mint), "terms": site.terms.named(), "epoch": site.epoch, "unit": 1, "shareMint": text(self.curve(&site).key(crv::SHARES)), "price": text(price_key(site.mint, 1)),
                       "number": Pool::new(site, 7).number.to_string() },
            "terms": {
                "payer": text(keeper().pubkey()), "rentBase": rent_base.to_string(), "rentPerByte": rent_per_byte.to_string(), "version": version.to_string(),
                "instanceFund": self.rent(320).to_string(), "price": PRICE.to_string(), "depth": (2 * DEPTH).to_string(), "cash": self.capital_to_come().to_string(),
            },
            "pool": pool.map(|p| self.data(p.key).iter().map(|b| format!("{b:02x}")).collect::<String>()),
        });
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/graduation-vectors.mjs");
        let out = std::process::Command::new("node").arg(script).arg(input.to_string()).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice(&out.stdout).unwrap()
    }
}

#[test]
fn the_client_builds_what_the_programs_take() {
    let mut world = World::ready();
    let client = world.from_client(None);
    assert_eq!(built(&client["reserve"]), world.ix_reserve(&site_a(), 7));
    let reserve = built(&client["reserve"]);
    accepted(&mut world, &[reserve], &[]);
    world.pass(1);
    let g = world.graduation();
    let client = world.from_client(None);
    for (name, own) in [("graduate", &g.graduate), ("finalize", &g.finalize)] {
        assert_eq!(&built(&client[name]), own, "{name}");
    }
    let t = world.terms(2 * DEPTH);
    let q = t.quantities();
    assert_eq!(client["ceiling"].as_str().unwrap(), q.ceiling.to_string());
    assert_eq!(client["matcher"]["depth"].as_str().unwrap(), q.risk.to_string());
    assert_eq!(client["matcher"]["baseCapacity"].as_str().unwrap(), q.base.to_string());
    assert_eq!(client["matcher"]["maxOi"].as_str().unwrap(), q.max_oi.to_string());
    let ixs = [compute_limit(1_400_000), built(&client["graduate"]), built(&client["finalize"])];
    accepted(&mut world, &ixs, &[]);
    let pool = world.from_client(Some(&g.pool))["pool"].clone();
    for (field, value) in [("number", g.pool.number), ("graduationPrice", t.price), ("graduationDepth", t.depth), ("depthRisk", q.risk), ("baseCapacity", q.base), ("graduatedSlot", t.slot)] {
        assert_eq!(pool[field].as_str().unwrap(), value.to_string(), "{field}");
    }
    assert_eq!(pool["market"].as_str().unwrap(), g.pool.market.to_string());
    assert_eq!(pool["matcherContext"].as_str().unwrap(), g.pool.matcher.to_string());
}
