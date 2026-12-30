// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The client's `poolPrice` beside the program: from the accounts of one read it gives the very number that the look
//! stores, for each exchange, for either order of a pool's tokens and through SOL.
use super::world::*;
use super::{clmm, cpmm, dammv2, dlmm, init, pump, whirl};
use serde_json::{json, Value};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

fn account(w: &World, at: Address) -> Value {
    let found = w.svm.get_account(&at).unwrap();
    let data: String = found.data.iter().map(|b| format!("{b:02x}")).collect();
    json!({"address": at.to_string(), "owner": found.owner.to_string(), "data": data})
}

fn of_pool(w: &World, p: &Pool) -> Value {
    let mut pool = account(w, p.pool);
    pool["venue"] = json!(p.venue);
    if p.venue == METEORA_DLMM {
        pool["bins"] = account(w, p.lp_mint);
        return pool;
    }
    pool["vaults"] = json!([account(w, p.coin_vault), account(w, p.pc_vault)]);
    // what stands in the fourth place: an LP mint, a Whirlpool's `Oracle` where it has adaptive fees, or nothing
    let data = w.data(p.pool);
    match p.venue {
        V4 | RAYDIUM_CPMM | PUMP_SWAP => pool["lpMint"] = account(w, p.lp_mint),
        ORCA_WHIRLPOOL if data.get(41..43) != data.get(43..45) => pool["oracle"] = account(w, p.lp_mint),
        _ => {}
    }
    pool
}

/// What `poolPrice` says of these pools: the price, or `None` with its reason.
fn client(w: &World, base: Address, pool: &Pool, hop: Option<&Pool>, unit: i8) -> Result<u64, String> {
    let found = said(w, base, pool, hop, unit);
    match found["price"].as_str() {
        Some(price) => Ok(price.parse().unwrap()),
        None => Err(found["reason"].as_str().unwrap().to_string()),
    }
}

/// All that `poolPrice` says of these pools.
fn said(w: &World, base: Address, pool: &Pool, hop: Option<&Pool>, unit: i8) -> Value {
    let input = json!({
        "baseMint": account(w, base), "pool": of_pool(w, pool), "hop": hop.map(|h| of_pool(w, h)),
        "config": w.svm.get_account(&PUMP_CONFIG).map(|_| account(w, PUMP_CONFIG)),
        "unit": unit, "time": w.time, "slot": w.slot,
    });
    let script = r#"
        const {readFileSync} = await import('node:fs');
        const {poolPrice, routeAllowed} = await import(`${process.argv[1]}/instructions/pool-price.mjs`);
        const {initPrice} = await import(`${process.argv[1]}/instructions/price.mjs`);
        const parse = of => Array.isArray(of) ? of.map(parse) : of && typeof of === 'object'
          ? Object.fromEntries(Object.entries(of).map(([k, v]) => [k, k === 'data' ? Buffer.from(v, 'hex') : parse(v)])) : of;
        const request = parse(JSON.parse(readFileSync(0, 'utf8')));
        const found = poolPrice({...request, hop: request.hop ?? undefined});
        const at = 'SysvarRent111111111111111111111111111111111';
        let built = true;
        try {
          initPrice({priceProgram: at, price: 'SysvarC1ock11111111111111111111111111111111', pool: request.pool,
            hop: request.hop ?? undefined, baseMint: request.baseMint.address, unit: request.unit,
            sampling: {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5, confCapBps: 500}});
        } catch { built = false; }
        const allowed = routeAllowed(request.pool, request.hop ?? undefined);
        console.log(JSON.stringify({...found, allowed, built}, (_, v) => typeof v === 'bigint' ? v.toString() : v));
    "#;
    let mut child = std::process::Command::new("node").args(["--input-type=module", "-e", script])
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../client"))
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped())
        .spawn().expect("node");
    std::io::Write::write_all(&mut child.stdin.take().unwrap(), input.to_string().as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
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
        // the range stays: the price becomes its inverse, which the recorded range of all of `u128` holds too
        METEORA_DAMM => &[(168, 200, 32), (232, 264, 32), (680, 688, 8)],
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
    let damm = w.damm("sol", SYSTEM);
    for (name, pool, unit) in
        [("v4", &v4, 3), ("whirlpool", &whirl, 3), ("dlmm", &dlmm, 3), ("clmm", &clmm, 3), ("damm", &damm, 3), ("v4", &v4, -3)]
    {
        same(&mut w, name, pool, None, unit);
    }
    let pools = [
        ("cpmm", w.real_cpmm("near"), 3), ("whirlpool", w.whirl("trump", SYSTEM), 3), ("pumpswap", w.pump("pumpusdc"), 3),
        ("dlmm", w.dlmm("trump"), 3), ("damm met", w.damm("met", SYSTEM), 3), ("damm pearl", w.damm("pearl", SYSTEM), 3),
        ("damm cred", w.damm("cred", SYSTEM), 3),
    ];
    for (name, pool, unit) in &pools {
        same(&mut w, name, pool, None, *unit);
    }
    let through = [
        ("v4", w.real("fart")), ("cpmm", w.real_cpmm("useless")), ("dlmm", w.dlmm("jupsol")),
        ("clmm", w.clmm("raysol", TOKEN)),
    ];
    for (name, pool) in &through {
        // the listed second pools
        for (hop_name, hop) in [("v4", &v4), ("whirlpool", &whirl), ("clmm", &clmm)] {
            same(&mut w, &format!("{name} through {hop_name}"), pool, Some(hop), 3);
        }
    }
    for name in ["load", "vlt"] {
        let p = w.damm(name, TOKEN);
        same(&mut w, name, &p, Some(&whirl), 6);
    }
    // beside PumpSwap the other pool is a Whirlpool; one with a boost too
    for name in ["troll", "solc"] {
        let p = w.pump(name);
        same(&mut w, name, &p, Some(&whirl), 3);
    }
}

#[test]
fn the_client_gives_the_same_price_with_the_tokens_of_a_pool_in_the_other_order() {
    let pools: [(&str, fn(&mut World) -> Pool); 8] = [
        ("clmm", |w| w.clmm("solusdc", SYSTEM)), ("damm met", |w| w.damm("met", SYSTEM)),
        ("damm sol", |w| w.damm("sol", SYSTEM)),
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
    assert_eq!(client(&w, base, &pool, None, 3), Err("the pool is closed for swaps".into()));
}

/// Whether the program takes these pools at `Init`, which the client has to say too, and at the same price. The world is
/// left as it was.
fn agrees(w: &mut World, name: &str, pool: &Pool, hop: Option<&Pool>, unit: i8) -> bool {
    let base = base_of(pool, if hop.is_some() { WSOL } else { USDC });
    let before = w.svm.clone();
    let program = match hop {
        Some(hop) => w.init_hop(pool, hop, unit, WORKING),
        None => w.init(pool, unit, WORKING),
    };
    let stored = program.as_ref().ok().map(|at| word(&w.data(*at), 216));
    w.svm = before;
    let found = client(w, base, pool, hop, unit);
    assert_eq!(found.as_ref().ok().copied(), stored, "{name}: program {program:?}, client {found:?}");
    stored.is_some()
}

/// `agrees` with one account changed.
fn changed(w: &mut World, name: &str, pool: &Pool, unit: i8, at: Address, f: impl FnOnce(&mut solana_account::Account)) -> bool {
    let before = w.svm.clone();
    w.change(at, f);
    let taken = agrees(w, name, pool, None, unit);
    w.svm = before;
    taken
}

/// Every refusal that the harness tries on each kind of pool, one thing wrong at a time.
#[test]
fn the_client_refuses_what_the_program_refuses_of_each_pool() {
    let kinds: [(&str, fn(&mut World) -> Pool, Vec<Case>, i8); 7] = [
        ("damm", |w| w.damm("cred", SYSTEM), dammv2::wrong(), 3),
        ("v4", init::pool, init::wrong(), 0),
        ("cpmm", cpmm::pool, cpmm::wrong(), 0),
        ("whirlpool", |w| w.whirl("solusdc", SYSTEM), whirl::wrong(), 3),
        ("pumpswap", |w| w.pump("pumpusdc"), pump::wrong(), 3),
        ("dlmm", |w| w.dlmm("trump"), dlmm::wrong(), 3),
        ("clmm", |w| w.clmm("solusdc", SYSTEM), clmm::wrong(), 3),
    ];
    for (kind, load, cases, unit) in kinds {
        let mut w = World::new();
        let p = load(&mut w);
        assert!(agrees(&mut w, kind, &p, None, unit));
        for (name, which, f) in cases {
            assert!(!changed(&mut w, &format!("{kind}: {name}"), &p, unit, which(&p), f), "{kind}: {name}");
        }
        for unit in [-10, 19] {
            assert!(!agrees(&mut w, &format!("{kind}: unit {unit}"), &p, None, unit));
        }
        // more decimals than are read, in the mint and where the pool names them
        let base = base_of(&p, USDC);
        let before = w.svm.clone();
        w.change(base, |a| a.data[44] = 19);
        let coin = p.coin_mint == base;
        match p.venue {
            V4 => w.change(p.pool, |a| set(&mut a.data, if coin { 32 } else { 40 }, 19)),
            RAYDIUM_CPMM => w.change(p.pool, |a| a.data[if coin { 331 } else { 332 }] = 19),
            _ => {}
        }
        assert!(!agrees(&mut w, &format!("{kind}: 19 decimals"), &p, None, -9));
        w.svm = before;
    }
}

#[test]
fn the_client_opens_a_whirlpool_and_a_dlmm_pool_when_the_program_does() {
    let mut w = World::new();
    let trump = w.whirl("trump", SYSTEM);
    for (name, f) in whirl::wrong_oracle() {
        assert!(!changed(&mut w, name, &trump, 3, trump.lp_mint, f), "{name}");
    }
    let now = w.time as u64;
    assert!(changed(&mut w, "enabled now", &trump, 3, trump.lp_mint, |a| set(&mut a.data, 40, now)));

    let p = w.dlmm("trump");
    for kind in [0u8, 1] {
        assert!(!changed(&mut w, "not active yet", &p, 3, p.pool, |a| {
            a.data[86] = kind;
            set(&mut a.data, 816, u64::MAX);
        }));
    }
    let damm = w.damm("cred", SYSTEM);
    for kind in [0u8, 1] {
        assert!(!changed(&mut w, "not open yet", &damm, 3, damm.pool, |a| {
            a.data[480] = kind;
            set(&mut a.data, 472, u64::MAX);
        }));
    }

    // a kind of opening other than a slot or a time is not read, whatever it names
    for (name, pool, unit, kind, from) in [("damm", &damm, 3, 480, 472), ("dlmm", &p, 3, 86, 816)] {
        assert!(!changed(&mut w, &format!("{name}: unknown kind of opening"), pool, unit, pool.pool, |a| {
            a.data[kind] = 2;
            set(&mut a.data, from, 0);
        }));
    }

    let here = dlmm::place(dlmm::active(&w, &p));
    for (name, from) in [("empty bin", here), ("no price", here + 16)] {
        assert!(!changed(&mut w, name, &p, 3, p.lp_mint, |a| a.data[from..from + 16].fill(0)), "{name}");
    }
}

/// The two ends of a DAMM v2 range, one and two steps inside them, and the largest liquidity: nothing wraps, and what
/// the program takes the client takes.
#[test]
fn the_client_and_the_program_agree_at_the_ends_of_a_damm_range() {
    let mut w = World::new();
    let p = w.damm("cred", SYSTEM);
    let data = w.data(p.pool);
    let wide = |at: usize| u128::from_le_bytes(data[at..at + 16].try_into().unwrap());
    let (root, liquidity) = (wide(456), wide(360));
    let largest = u128::MAX;
    // (name, liquidity, lowest root, highest root, taken, the largest exponent of a minimum of the quote, token B)
    let cases = [
        ("at the lowest", liquidity, root, wide(440), false, 0),
        ("at the highest", liquidity, wide(424), root, false, 0),
        ("one step above the lowest", liquidity, root - 1, wide(440), false, 0),
        ("one step below the highest", liquidity, wide(424), root + 1, false, 0),
        ("largest liquidity, one step above the lowest", largest, root - 1, wide(440), false, 0),
        ("largest liquidity, two steps above the lowest", largest, root - 2, wide(440), true, 0),
        ("largest liquidity, one step below the highest", largest, wide(424), root + 1, true, 61),
        ("largest liquidity, the widest range", largest, 0, largest, true, 63),
    ];
    let price = w.init(&p, 3, WORKING).unwrap();
    let ordinary = word(&w.data(price), 216);
    for (name, l, low, high, taken, k) in cases {
        let before = w.svm.clone();
        w.change(p.pool, |a| {
            for (at, value) in [(360, l), (424, low), (440, high)] {
                a.data[at..at + 16].copy_from_slice(&value.to_le_bytes());
            }
        });
        assert_eq!(agrees(&mut w, name, &p, None, 3), taken, "{name}");
        if taken {
            let opened = w.init(&p, 3, WORKING).unwrap();
            assert_eq!(word(&w.data(opened), 216), ordinary, "{name}");
            assert!(w.init_least(&p, None, 3, (k, 0)).is_ok(), "{name}: {k}");
            if k < 63 {
                assert!(w.init_least(&p, None, 3, (k + 1, 0)).is_err(), "{name}: {k}");
            }
        }
        w.svm = before;
    }
}

/// Puts `q` raw units of each token where the depth of a pool is read from, at a price of one raw unit for one where the
/// pool stores its price.
fn holds(w: &mut World, p: &Pool, q: u64) {
    let wide = |data: &mut [u8], at: usize, value: u128| data[at..at + 16].copy_from_slice(&value.to_le_bytes());
    let owed: &[usize] = match p.venue {
        V4 => &[192, 200],
        RAYDIUM_CPMM => &[341, 349, 357, 365, 397, 405],
        PUMP_SWAP => &[245, 253, 271, 279],
        _ => &[],
    };
    match p.venue {
        V4 | RAYDIUM_CPMM | PUMP_SWAP => {
            w.change(p.pool, |a| owed.iter().for_each(|&at| set(&mut a.data, at, 0)));
            for vault in [p.coin_vault, p.pc_vault] {
                w.change(vault, |a| set(&mut a.data, 64, q));
            }
        }
        ORCA_WHIRLPOOL | RAYDIUM_CLMM => {
            let (liquidity, root) = if p.venue == ORCA_WHIRLPOOL { (49, 65) } else { (237, 253) };
            w.change(p.pool, |a| {
                wide(&mut a.data, liquidity, q.into());
                wide(&mut a.data, root, 1 << 64);
            });
        }
        METEORA_DLMM => {
            let here = dlmm::place(dlmm::active(w, p));
            w.change(p.lp_mint, |a| {
                for place in 0..70 {
                    let at = 56 + 144 * place;
                    a.data[at..at + 16].fill(0);
                    a.data[at + 112..at + 144].fill(0);
                }
                set(&mut a.data, here, q);
                set(&mut a.data, here + 8, q);
                wide(&mut a.data, here + 16, 1 << 64);
            });
        }
        _ => unreachable!(),
    }
}

/// A DAMM v2 pool at the root `2^64` with this liquidity and range, in the fee mode `mode`, keeping `kept` of each token.
fn ranged(w: &mut World, p: &Pool, mode: u8, liquidity: u128, low: u128, high: u128, kept: u64) {
    w.change(p.pool, |a| {
        a.data[484] = mode;
        set(&mut a.data, 680, kept);
        set(&mut a.data, 688, kept);
        for (at, value) in [(360, liquidity), (424, low), (456, 1 << 64), (440, high)] {
            a.data[at..at + 16].copy_from_slice(&value.to_le_bytes());
        }
    });
}

/// Where the program takes a minimum, the client's depth reaches it, and nowhere else: at the threshold, one unit below and
/// above it, and one power of two above the depth. Returns the client's depth and amount.
fn depth_is_the_programs(w: &mut World, name: &str, pool: &Pool, k: u8) -> (u64, u128) {
    let base = base_of(pool, USDC);
    let unit = [3, -3, 0, 6, -6, 9, -9].into_iter().find(|&unit| {
        let before = w.svm.clone();
        let taken = w.init(pool, unit, WORKING).is_ok();
        w.svm = before;
        taken
    }).unwrap_or_else(|| panic!("{name}: no unit"));
    let found = said(w, base, pool, None, unit);
    let number = |field: &str| -> u128 {
        found[field].as_str().unwrap_or_else(|| panic!("{name}: {found}")).parse().unwrap()
    };
    let depth = number("depth") as u64;
    let own = depth.checked_ilog2().unwrap_or(0) as u8;
    for k in [k, own, (own + 1).min(63)] {
        let before = w.svm.clone();
        let taken = w.init_least(pool, None, unit, (k, 0)).is_ok();
        w.svm = before;
        assert_eq!(taken, depth >= 1 << k, "{name}: 2^{k}, the client's depth {depth}");
    }
    (depth, number("quoteAmount"))
}

#[test]
fn the_depth_that_the_client_gives_is_the_one_that_the_program_compares() {
    let kinds: [(&str, fn(&mut World) -> Pool); 7] = [
        ("v4", |w| w.real("solusdc")), ("cpmm", |w| w.real_cpmm("near")), ("whirlpool", |w| w.whirl("solusdc", SYSTEM)),
        ("pumpswap", |w| w.pump("pumpusdc")), ("dlmm", |w| w.dlmm("trump")), ("clmm", |w| w.clmm("solusdc", SYSTEM)),
        ("damm compounding", |w| w.damm("cred", SYSTEM)),
    ];
    const K: u8 = 20;
    for (kind, load) in kinds {
        for quote_first in [false, true] {
            for q in [(1u64 << K) - 1, 1 << K, (1 << K) + 1] {
                let mut w = World::new();
                let mut pool = load(&mut w);
                if quote_first {
                    pool = reversed(&mut w, &pool);
                }
                if pool.venue == METEORA_DAMM {
                    ranged(&mut w, &pool, 2, 1 << 90, 0, u128::MAX, q);
                } else {
                    holds(&mut w, &pool, q);
                }
                let name = format!("{kind}, quote first {quote_first}, {q}");
                let (depth, amount) = depth_is_the_programs(&mut w, &name, &pool, K);
                assert_eq!(amount, u128::from(q), "{name}");
                // a power of two for the first token of a stored price, else the amount
                let power = quote_first && matches!(pool.venue, ORCA_WHIRLPOOL | RAYDIUM_CLMM);
                assert_eq!(depth, if power { 1 << q.ilog2() } else { q }, "{name}");
            }
        }
    }

    // the one range of a DAMM v2 pool: `(liquidity, lowest root, highest root)` around the root `2^64`
    let at_the_threshold = u128::from(1u64 << K) << 64;
    let ranges = [
        ("one below", (u128::from((1u64 << K) - 1) << 64, 0, u128::MAX)),
        ("at", (at_the_threshold, 0, u128::MAX)),
        ("one above", (u128::from((1u64 << K) + 1) << 64, 0, u128::MAX)),
        ("well above", (at_the_threshold * 3, 0, u128::MAX)),
        ("liquidity 2^85, range 2^63 to 2^65", (1 << 85, 1 << 63, 1 << 65)),
    ];
    for (row, (liquidity, low, high)) in ranges {
        for quote_first in [false, true] {
            let mut w = World::new();
            let mut pool = w.damm("cred", SYSTEM);
            if quote_first {
                pool = reversed(&mut w, &pool);
            }
            ranged(&mut w, &pool, 0, liquidity, low, high, 1 << 40);
            let name = format!("damm range {row}, quote first {quote_first}");
            let (depth, amount) = depth_is_the_programs(&mut w, &name, &pool, K);
            assert!(depth.is_power_of_two() && u128::from(depth) <= amount && u128::from(depth) * 4 > amount, "{name}");
            if row.starts_with("liquidity") {
                // the amount of the first token is `2^20` and the figure half of it: a minimum of `2^20` is not met
                assert_eq!((depth, amount), (1 << if quote_first { 19 } else { 20 }, 1 << K), "{name}");
            }
        }
    }
}

#[test]
fn the_client_refuses_a_permanent_delegate_as_the_program_does() {
    let mut w = World::new();
    let metadata = cpmm::mint_of("t22.mintPc");
    let p = cpmm::with_mint(&mut w, &metadata);
    assert!(agrees(&mut w, "metadata", &p, None, 0));
    let p = cpmm::with_mint(&mut w, &cpmm::mint_of("pyusd.mint"));
    assert!(!agrees(&mut w, "PYUSD", &p, None, 0));
    for (before, entries, taken) in [(0, 8, true), (0, 9, false), (7, 0, false), (8, 0, false)] {
        let mut data = metadata[..166].to_vec();
        for _ in 0..before.max(entries) {
            data.extend_from_slice(&[3, 0, 0, 0]);
        }
        if entries == 0 {
            data.extend_from_slice(&[12, 0, 0, 0]);
        }
        let p = cpmm::with_mint(&mut w, &data);
        assert_eq!(agrees(&mut w, "entries", &p, None, 0), taken, "{before} {entries}");
    }
    let p = w.pump("pumpusdc");
    assert!(!changed(&mut w, "beside PumpSwap", &p, 3, p.coin_mint, |a| {
        a.data.resize(166, 0);
        a.data[165] = 1;
        a.data.extend_from_slice(&[12, 0, 32, 0]);
        a.data.extend_from_slice(&[7; 32]);
    }));
}

/// The first pool's reserve is stated in USDC at the hop's price, in one word.
#[test]
fn the_client_refuses_a_reserve_that_does_not_fit_in_usdc() {
    let mut w = World::new();
    let hop = w.hop_pool((WSOL, 9), (USDC, 6), Reserves::of(1_000_000, 10_000_000));
    let base = Address::new_unique();
    for (held, taken) in [(u64::MAX / 20, true), (u64::MAX / 5, false)] {
        let first = w.cpmm((base, 9), (WSOL, 9), Reserves::of(held, held));
        assert_eq!(agrees(&mut w, "reserve", &first, Some(&hop), 0), taken, "{held}");
    }
}

/// Which two pools make a route.
#[test]
fn the_client_takes_the_routes_that_the_program_takes() {
    let mut w = World::new();
    let firsts = [
        ("v4", w.real("fart")), ("cpmm", w.real_cpmm("useless")), ("whirlpool", w.whirl("bonksol", TOKEN)),
        ("pumpswap", w.pump("troll")), ("dlmm", w.dlmm("jupsol")), ("clmm", w.clmm("raysol", TOKEN)),
        ("damm", w.damm("load", TOKEN)),
    ];
    let hops = [
        ("v4", w.real("solusdc")), ("cpmm", w.cpmm((WSOL, 9), (USDC, 6), Reserves::of(1_000_000_000_000, 100_000_000_000))),
        ("whirlpool", w.whirl("solusdc", SYSTEM)), ("dlmm", w.dlmm("solusdc")), ("clmm", w.clmm("solusdc", SYSTEM)),
        ("damm", w.damm("sol", SYSTEM)), ("pumpswap", w.pump("pumpusdc")),
    ];
    for (name, first) in &firsts {
        // BONK is so cheap that a larger unit fits it
        let unit = if ["whirlpool", "damm"].contains(name) { 6 } else { 3 };
        for (hop_name, hop) in &hops {
            let taken = agrees(&mut w, &format!("{name} through {hop_name}"), first, Some(hop), unit);
            // the second pool is one of the three listed ones
            let listed = ["v4", "whirlpool", "clmm"].contains(hop_name);
            assert_eq!(taken, listed && (*name != "pumpswap" || *hop_name == "whirlpool"), "{name} through {hop_name}");
            // the one route predicate of the client, which the start of a price account asks too
            let found = said(&w, base_of(first, WSOL), first, Some(hop), unit);
            assert_eq!((&found["allowed"], &found["built"]), (&json!(taken), &json!(taken)), "{name} through {hop_name}");
        }
        // a pool against wSOL alone is no USDC price
        assert!(!agrees(&mut w, name, first, None, 3));
        let found = said(&w, base_of(first, USDC), first, None, 3);
        assert_eq!((&found["allowed"], &found["built"]), (&json!(false), &json!(false)), "{name} alone");
    }
    // SOL is not priced through SOL, nor USDC; the second pool is SOL against USDC
    for (name, hop) in &hops {
        let other = if *name == "whirlpool" { &hops[0].1 } else { &hops[2].1 };
        assert!(!agrees(&mut w, &format!("{name} through SOL"), hop, Some(other), 3));
    }
    assert!(!agrees(&mut w, "a hop that is not SOL / USDC", &firsts[0].1, Some(&firsts[1].1), 3));
}

/// The components directory of the build under test: the price program, `cluster.log` and the delivered `client/`.
fn components() -> std::path::PathBuf {
    let elf = std::env::var("PERPUP_PRICE_ELF").expect("PERPUP_PRICE_ELF names no program");
    std::path::PathBuf::from(elf).parent().expect("a directory").to_path_buf()
}

const DELIVERED: &str = "protocol/generations/g0004/client";

/// What the client under `root` builds from these accounts to start a price account: its cluster's addresses, its
/// `Init` instruction and the price that it computes.
fn delivered(root: &std::path::Path, w: &World, price: Address, base: Address, pool: Option<&Pool>) -> Value {
    let input = json!({
        "priceProgram": PRICE.to_string(), "price": price.to_string(), "baseMint": pool.map(|_| account(w, base)),
        "pool": pool.map(|p| of_pool(w, p)), "time": w.time, "slot": w.slot,
    });
    let script = r#"
        const {readFileSync} = await import('node:fs');
        const at = name => `file://${process.argv[1]}/instructions/${name}.mjs`;
        const {ADDRESSES, CLUSTER} = await import(at('price-cluster'));
        const parse = of => Array.isArray(of) ? of.map(parse) : of && typeof of === 'object'
          ? Object.fromEntries(Object.entries(of).map(([k, v]) => [k, k === 'data' ? Buffer.from(v, 'hex') : parse(v)])) : of;
        const request = parse(JSON.parse(readFileSync(0, 'utf8')));
        const said = {cluster: CLUSTER, usdc: ADDRESSES.usdc, raydiumV4: ADDRESSES.raydiumV4};
        if (request.pool) {
          const {poolPrice} = await import(at('pool-price'));
          const {initPrice} = await import(at('price'));
          const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5, confCapBps: 500};
          const unit = 0;
          const found = poolPrice({baseMint: request.baseMint, pool: request.pool, unit, time: request.time, slot: request.slot,
            collateral: ADDRESSES.usdc});
          Object.assign(said, {price: found.price === undefined || found.price === null ? null : String(found.price), reason: found.reason});
          const ix = initPrice({priceProgram: request.priceProgram, price: request.price, pool: request.pool,
            baseMint: request.baseMint.address, unit, sampling, collateral: ADDRESSES.usdc});
          said.ix = {programId: ix.programId, data: Buffer.from(ix.data).toString('hex'),
            keys: ix.keys.map(k => [k.pubkey, k.isSigner, k.isWritable])};
        }
        console.log(JSON.stringify(said));
    "#;
    let mut child = std::process::Command::new("node").args(["--input-type=module", "-e", script])
        .arg(root.join(DELIVERED))
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped())
        .spawn().expect("node");
    std::io::Write::write_all(&mut child.stdin.take().unwrap(), input.to_string().as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

/// A recorded Raydium AMM v4 pool against USDC as it would stand on another cluster: that cluster's exchange owns it,
/// and that cluster's quote mint stands wherever Mainnet's stood.
fn pool_of(w: &mut World, cluster: &Value) -> Pool {
    let recorded = w.real("solusdc");
    let to: [(Address, Address); 2] = [(RAYDIUM, cluster["raydiumV4"].as_str().unwrap().parse().unwrap()),
        (USDC, cluster["usdc"].as_str().unwrap().parse().unwrap())];
    let moved = |key: Address| to.iter().find(|(from, _)| *from == key).map_or(key, |(_, to)| *to);
    for at in [recorded.pool, recorded.coin_vault, recorded.pc_vault, recorded.lp_mint, recorded.coin_mint, recorded.pc_mint] {
        let mut found = w.svm.get_account(&at).expect("a recorded account");
        for (from, new) in to {
            let mut i = 0;
            while i + 32 <= found.data.len() {
                if found.data[i..i + 32] == *from.as_ref() {
                    found.data[i..i + 32].copy_from_slice(new.as_ref());
                    i += 32;
                } else {
                    i += 1;
                }
            }
        }
        w.put(moved(at), moved(found.owner), found.data);
    }
    Pool { coin_mint: moved(recorded.coin_mint), pc_mint: moved(recorded.pc_mint), ..recorded }
}

/// Sends the client's `Init` behind the creation of its account.
fn start(w: &mut World, price: &Keypair, said: &Value) -> Result<(), String> {
    let ix = &said["ix"];
    let data = ix["data"].as_str().unwrap();
    let instruction = Instruction {
        program_id: ix["programId"].as_str().unwrap().parse().unwrap(),
        accounts: ix["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
            pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
        }).collect(),
        data: (0..data.len() / 2).map(|i| u8::from_str_radix(&data[2 * i..2 * i + 2], 16).unwrap()).collect(),
    };
    let create = w.create(price.pubkey(), 304, PRICE);
    w.send(&[create, instruction], &[price])
}

/// The client that the build delivered opens the program of its own cluster, on a pool with that cluster's quote mint,
/// and computes the price that the program stores. The client of the other cluster opens nothing on it.
///
/// Run it against the build of each cluster: `PERPUP_PRICE_ELF` names the program, and `cluster.log` and `client/`
/// stand beside it.
#[test]
fn the_delivered_client_opens_the_program_of_its_cluster_and_no_other() {
    let built = components();
    let cluster = std::fs::read_to_string(built.join("cluster.log")).expect("cluster.log beside the price program");
    let cluster = cluster.trim();
    let other = if cluster == "mainnet" { "devnet" } else { "mainnet" };
    let elsewhere = std::env::temp_dir().join(format!("perpup-client-{other}-{}", std::process::id()));
    let out = std::process::Command::new("node")
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../sources/deliver.mjs")).arg(other).arg(&elsewhere)
        .output().expect("node");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    for (root, name, opens) in [(built.join("client"), cluster, true), (elsewhere.clone(), other, false)] {
        let mut w = World::new();
        let none = delivered(&root, &w, PRICE, PRICE, None);
        assert_eq!(none["cluster"], name, "the client under {} is another cluster's", root.display());
        let pool = pool_of(&mut w, &none);
        let base = base_of(&pool, none["usdc"].as_str().unwrap().parse().unwrap());
        let price = Keypair::new();
        let said = delivered(&root, &w, price.pubkey(), base, Some(&pool));
        let sent = start(&mut w, &price, &said);
        if opens {
            sent.unwrap_or_else(|e| panic!("{name} client on the {cluster} program: {e}"));
            assert_eq!(Some(word(&w.data(price.pubkey()), 216).to_string().as_str()), said["price"].as_str(), "{said}");
        } else {
            let error = sent.expect_err("the program of another cluster takes nothing");
            assert!(error.contains("Custom"), "{error}");
        }
    }
    std::fs::remove_dir_all(elsewhere).unwrap();
}
