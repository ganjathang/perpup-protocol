// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Replays fixtures/feed/vectors.json, which fixtures/feed/generate_vectors.py draws with a fixed
// seed and computes with spec/feed_examples.py. Each step carries the expected result and the whole
// expected account, so the program is compared with the reference model and not with this harness.

fn random_cases(s: &mut Suite) {
    s.group = "FEED-RANDOM";
    let text = include_str!(concat!(env!("HARNESS_FIXTURES"), "/vectors.json"));
    let all: serde_json::Value = serde_json::from_str(text).expect("vectors.json");
    for sequence in all["sequences"].as_array().expect("sequences") {
        let name = sequence["name"].as_str().expect("name");
        let steps = sequence["steps"].as_array().expect("steps");
        let proves = format!("{} steps give the results and account bytes of feed_examples.py", steps.len());
        let row = s.sequence(name, &proves, |t| {
            // The vectors carry their own slots, 2.5 a second as in the reference model: the world starts there.
            let mut world = World::new();
            world.clock(number(&steps[0]["slot"]), signed_number(&steps[0]["now"]));
            for f in [feed(), successor()] { for mint in [token(), wsol()] { world.init(f, mint); } }
            for unit in -9..=18 { world.init_price(feed(), token(), unit); }
            for (i, step) in steps.iter().enumerate() { replay(t, &mut world, i, step); }
        });
        row.metric("steps", steps.len() as u64);
        for row_number in 1..=9 {
            let count = steps.iter().filter(|x| x["row"].as_u64() == Some(row_number)).count();
            row.metric(&format!("tableRow{row_number}"), count as u64);
        }
    }
}

fn number(v: &serde_json::Value) -> u64 { v.as_u64().unwrap_or_else(|| panic!("not a number: {v}")) }
fn signed_number(v: &serde_json::Value) -> i64 { v.as_i64().unwrap_or_else(|| panic!("not a number: {v}")) }
fn hex_bytes(v: &serde_json::Value) -> Vec<u8> {
    let s = v.as_str().expect("hex");
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}
fn step_round(x: &serde_json::Value) -> Round {
    let leg = |l: &serde_json::Value| Leg {
        venue: number(&l["venue"]) as u16, pool: [number(&l["pool"]) as u8; 32], price: number(&l["price"]), conf: number(&l["conf"]), depth: number(&l["depth"]),
        signed_slot: number(&l["signedSlot"]),
    };
    Round {
        mint: if x["mint"] == "wsol" { wsol() } else { token() }, unit: signed_number(&x["unit"]) as i8, flags: number(&x["flags"]) as u8, obs_slot: number(&x["obsSlot"]),
        obs_time: signed_number(&x["obsTime"]), legs: [leg(&x["legs"][0]), leg(&x["legs"][1])], wsol: (number(&x["wsol"][0]), number(&x["wsol"][1])),
    }
}

/// The price account a publication leaves, with every value from the vector.
fn vector_price(program: Address, unit: i8, x: &serde_json::Value) -> PriceV3 {
    let pair = |name: &str| [number(&x[name][0]), number(&x[name][1])];
    let round = Accepted {
        unit, flags: number(&x["flags"]) as u8, price: 0, conf: 0, time: signed_number(&x["time"]), posted_slot: number(&x["posted"]), obs_slot: number(&x["obsSlot"]),
        signed_slot: number(&x["signedSlot"]), depths: pair("depths"), venues: pair("venues").map(|v| v as u16), digest: hex_bytes(&x["digest"]).try_into().expect("24 bytes"),
    };
    PriceV3 { feed: program, mint: token(), unit, shown: Some((round, number(&x["price"]), number(&x["conf"]))), previous_time: signed_number(&x["previous"]) }
}

fn replay(t: &mut Steps, world: &mut World, i: usize, step: &serde_json::Value) {
    world.clock(number(&step["slot"]), signed_number(&step["now"]));
    let code = number(&step["code"]) as u32;
    let program = if step["feed"] == "successor" { successor() } else { feed() };
    if step["kind"] == "publish" {
        let unit = signed_number(&step["unit"]) as i8;
        t.send(world, &format!("step {i}: publish at unit {unit}"), ix_publish(program, token(), unit), code);
        if code == 0 {
            let same = world.data(price_key(program, token(), unit).0) == vector_price(program, unit, &step["shows"]).bytes();
            t.check(same, &format!("step {i}: the price account is that of the vector, all 304 bytes"));
        }
        return;
    }
    let r = step_round(step);
    t.check(r.digest().to_vec() == hex_bytes(&step["digest"]), &format!("step {i}: harness and reference compute the same digest"));
    if step["observe"] == true { world.observe(program, &r); }
    let own_history = world.reference(program, r.mint)[9] == 1;
    let predecessor = (program == successor() && !own_history).then(feed);
    t.send(world, &format!("step {i}: aggregate, row {}", step["row"]), ix_aggregate(program, &r, predecessor), code);
    if code != 0 { return; } // `send` has checked that a refusal changes nothing
    let mut expected = hex_bytes(&step["reference"]);
    let (address, bump) = ref_key(program, r.mint);
    // Mint and bump depend on the identities of the harness; everything else comes from the vector.
    expected[8] = bump;
    put(&mut expected, 16, r.mint.as_ref());
    let got = world.data(address);
    let first = got.iter().zip(&expected).position(|(a, b)| a != b);
    t.check(got == expected, &format!("step {i}: the mint reference is that of the vector{}", first.map_or(String::new(), |o| format!(" (first difference at byte {o})"))));
}
