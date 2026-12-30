// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The client's `poolPrice` beside the program: from the accounts of one read it gives the very number that the look
//! stores, for each exchange, for either order of a pool's tokens and through SOL.
use super::world::*;
use serde_json::{json, Value};
use solana_address::Address;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

fn account(w: &World, at: Address) -> Value {
    let found = w.svm.get_account(&at).unwrap();
    let data: String = found.data.iter().map(|b| format!("{b:02x}")).collect();
    json!({"address": at.to_string(), "owner": found.owner.to_string(), "data": data})
}

fn of_pool(w: &World, p: &Pool) -> Value {
    let mut pool = account(w, p.pool);
    pool["venue"] = json!(p.venue);
    match p.venue {
        ORCA_WHIRLPOOL | RAYDIUM_CLMM => {}
        METEORA_DLMM => pool["bins"] = account(w, p.lp_mint),
        _ => pool["vaults"] = json!([account(w, p.coin_vault), account(w, p.pc_vault)]),
    }
    pool
}

/// What `poolPrice` says of these pools: the price, or `None` with its reason.
fn client(w: &World, base: Address, pool: &Pool, hop: Option<&Pool>, unit: i8) -> Result<u64, String> {
    let input = json!({
        "baseMint": account(w, base), "pool": of_pool(w, pool), "hop": hop.map(|h| of_pool(w, h)),
        "config": w.svm.get_account(&PUMP_CONFIG).map(|_| account(w, PUMP_CONFIG)),
        "unit": unit, "time": w.time, "slot": w.slot,
    });
    let script = r#"
        const {readFileSync} = await import('node:fs');
        const {poolPrice} = await import(`${process.argv[1]}/instructions/pool-price.mjs`);
        const parse = of => Array.isArray(of) ? of.map(parse) : of && typeof of === 'object'
          ? Object.fromEntries(Object.entries(of).map(([k, v]) => [k, k === 'data' ? Buffer.from(v, 'hex') : parse(v)])) : of;
        const request = parse(JSON.parse(readFileSync(0, 'utf8')));
        const found = poolPrice({...request, hop: request.hop ?? undefined});
        console.log(JSON.stringify({price: found.price?.toString() ?? null, reason: found.reason}));
    "#;
    let mut child = std::process::Command::new("node").args(["--input-type=module", "-e", script])
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../client"))
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped())
        .spawn().expect("node");
    std::io::Write::write_all(&mut child.stdin.take().unwrap(), input.to_string().as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let found: Value = serde_json::from_slice(&out.stdout).unwrap();
    match found["price"].as_str() {
        Some(price) => Ok(price.parse().unwrap()),
        None => Err(found["reason"].as_str().unwrap().to_string()),
    }
}

/// The token of a pool that is not `quote`.
fn base_of(p: &Pool, quote: Address) -> Address {
    if p.pc_mint == quote { p.coin_mint } else { p.pc_mint }
}

/// The same pool with its two tokens in the other order: every field of a side moved to the other.
fn reversed(w: &mut World, p: &Pool) -> Pool {
    let fields: &[(usize, usize, usize)] = match p.venue {
        V4 => &[(336, 368, 32), (400, 432, 32), (32, 40, 8), (192, 200, 8)],
        RAYDIUM_CPMM => &[(72, 104, 32), (168, 200, 32), (232, 264, 32), (331, 332, 1), (341, 349, 8), (357, 365, 8),
            (397, 405, 8)],
        ORCA_WHIRLPOOL => &[(101, 181, 32), (133, 213, 32), (85, 93, 8)],
        PUMP_SWAP => &[(43, 75, 32), (139, 171, 32)],
        RAYDIUM_CLMM => &[(73, 105, 32), (137, 169, 32), (233, 234, 1), (309, 317, 8), (1064, 1072, 8)],
        _ => &[(88, 120, 32), (152, 184, 32)],
    };
    w.change(p.pool, |a| {
        for &(one, two, length) in fields {
            for i in 0..length {
                a.data.swap(one + i, two + i);
            }
        }
    });
    Pool {
        coin_vault: p.pc_vault, pc_vault: p.coin_vault, coin_mint: p.pc_mint, pc_mint: p.coin_mint,
        pool: p.pool, lp_mint: p.lp_mint, venue: p.venue,
    }
}

/// `Init` of the source at `unit`, and the client's price from the same accounts: equal to the unit. Returns it.
fn same(w: &mut World, name: &str, pool: &Pool, hop: Option<&Pool>, unit: i8) -> u64 {
    let base = base_of(pool, if hop.is_some() { WSOL } else { USDC });
    let opened = match hop {
        Some(hop) => w.init_hop(pool, hop, unit, WORKING),
        None => w.init(pool, unit, WORKING),
    }.unwrap_or_else(|e| panic!("{name}: {e}"));
    let stored = word(&w.data(opened), 216);
    let found = client(w, base, pool, hop, unit);
    assert_eq!(found, Ok(stored), "{name}");
    stored
}

#[test]
fn the_client_gives_the_price_that_each_recorded_pool_gives_the_program() {
    let mut w = World::new();
    let v4 = w.real("solusdc");
    let whirl = w.whirl("solusdc", SYSTEM);
    let dlmm = w.dlmm("solusdc");
    let clmm = w.clmm("solusdc", SYSTEM);
    for (name, pool, unit) in [("v4", &v4, 3), ("whirlpool", &whirl, 3), ("dlmm", &dlmm, 3), ("clmm", &clmm, 3), ("v4", &v4, -3)] {
        same(&mut w, name, pool, None, unit);
    }
    let pools = [
        ("cpmm", w.real_cpmm("near"), 3), ("whirlpool", w.whirl("trump", SYSTEM), 3), ("pumpswap", w.pump("pumpusdc"), 3),
        ("dlmm", w.dlmm("trump"), 3),
    ];
    for (name, pool, unit) in &pools {
        same(&mut w, name, pool, None, *unit);
    }
    let through = [
        ("v4", w.real("fart")), ("cpmm", w.real_cpmm("useless")), ("dlmm", w.dlmm("jupsol")),
        ("clmm", w.clmm("raysol", TOKEN)),
    ];
    for (name, pool) in &through {
        for (hop_name, hop) in [("v4", &v4), ("whirlpool", &whirl), ("dlmm", &dlmm), ("clmm", &clmm)] {
            same(&mut w, &format!("{name} through {hop_name}"), pool, Some(hop), 3);
        }
    }
    // beside PumpSwap the other pool is a Whirlpool; one with a boost too
    for name in ["troll", "solc"] {
        let p = w.pump(name);
        same(&mut w, name, &p, Some(&whirl), 3);
    }
}

#[test]
fn the_client_gives_the_same_price_with_the_tokens_of_a_pool_in_the_other_order() {
    let pools: [(&str, fn(&mut World) -> Pool); 6] = [
        ("clmm", |w| w.clmm("solusdc", SYSTEM)),
        ("v4", |w| w.real("solusdc")), ("cpmm", |w| w.real_cpmm("near")), ("whirlpool", |w| w.whirl("trump", SYSTEM)),
        ("pumpswap", |w| w.pump("pumpusdc")), ("dlmm", |w| w.dlmm("trump")),
    ];
    for (name, load) in pools {
        let mut w = World::new();
        let pool = load(&mut w);
        let pool = reversed(&mut w, &pool);
        let base = base_of(&pool, USDC);
        match w.init(&pool, 3, WORKING) {
            Ok(opened) => assert_eq!(client(&w, base, &pool, None, 3), Ok(word(&w.data(opened), 216)), "{name}"),
            // a stored price reads the other way round now: the unit that fits it
            Err(_) => {
                same(&mut w, name, &pool, None, -3);
            }
        }
    }
    // the SOL / USDC pool of a hop in the other order, and the pool before it
    let mut w = World::new();
    let first = w.real("fart");
    let first = reversed(&mut w, &first);
    let hop = w.real("solusdc");
    let hop = reversed(&mut w, &hop);
    same(&mut w, "both reversed", &first, Some(&hop), 3);
}

#[test]
fn what_the_program_refuses_the_client_names() {
    let mut w = World::new();
    let pool = w.real_cpmm("near");
    let base = base_of(&pool, USDC);
    assert!(client(&w, base, &pool, None, 3).is_ok());
    w.change(pool.pool, |a| a.data[329] |= 4);
    assert!(w.init(&pool, 3, WORKING).is_err());
    assert_eq!(client(&w, base, &pool, None, 3), Err("the pool is closed for swaps".into()));
}
