// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

const SPREAD_MATRIX: &str = include_str!("../../../../../../experiments/platform/fee-policy/fixtures/spread-matrix.json");

/// Encode the scalar fields of Matcher.InitOracleAmm v0, keeping the fixture's exact values.
fn encode_matcher_spreads(
    data: &mut [u8], defaults: &serde_json::Value, overrides: &serde_json::Value,
) -> Result<(), &'static str> {
    let value = |field: &'static str| overrides.get(field).unwrap_or(&defaults[field]).as_u64().ok_or(field);
    for (field, offset) in [("paused", 1), ("nMkts", 2)] {
        data[offset] = u8::try_from(value(field)?).map_err(|_| field)?;
    }
    for (field, offset) in [
        ("baseSpreadBps", 4), ("reduceSpreadBps", 12), ("maxSkewBps", 20),
        ("impactBps", 28), ("confMultBps", 36), ("maxUtilBps", 44), ("cooldownSlots", data.len() - 8),
    ] {
        put(data, offset, &value(field)?.to_le_bytes());
    }
    for (field, offset) in [
        ("crossBetaBps", 52), ("toxicFlowMaxBps", 54), ("basisSurchargeBps", 56),
        ("quadImpactBps", 58), ("volMultBps", 60), ("ewmaDecaySlots", 62),
    ] {
        put(data, offset, &u16::try_from(value(field)?).map_err(|_| field)?.to_le_bytes());
    }
    Ok(())
}

fn matcher_spread_cases(s: &mut Suite) {
    s.group = "LP-MATCHER-SPREADS";
    let fixture: serde_json::Value = serde_json::from_str(SPREAD_MATRIX).expect("spread matrix");
    let mut world = World::graduated();
    let mut pools = vec![world.graduation().pool];
    // Each market adds one 80-byte descriptor and a feed, market and adapter account.
    for i in 1..8 {
        let site = Site::new(&format!("spread matrix mint {i}"), 0);
        world.seed(site.mint, mint_bytes(named("issuer"), 1_000_000));
        world = world.full_at(&site);
        let g = world.graduation_of(site);
        world.must(&g.ixs(), &[]);
        pools.push(g.pool);
    }
    let context = wallet("spread matrix matcher context");
    let address = context.pubkey();
    let size = world.data(pools[0].matcher).len();
    let init = |markets: &[Pool]| {
        let mut data = vec![0; 64 + 80 * markets.len() + 8];
        let mut accounts = vec![ws(address), r(pools[0].portfolio), r(core())];
        for (i, p) in markets.iter().enumerate() {
            let at = 64 + 80 * i;
            let live_context = world.data(p.matcher);
            put(&mut data, at, &[1, 1]);
            put(&mut data, at + 8, &live_context[176..184]);
            put(&mut data, at + 16, &live_context[392..424]);
            put(&mut data, at + 48, p.site.mint.as_ref());
            accounts.extend([r(p.price()), r(p.market), r(p.adapter)]);
        }
        Instruction { program_id: matcher_program(), data, accounts }
    };

    for (key, name, proves, count, encodable) in [
        ("combinations", "Matcher spread combinations", "The pinned Matcher decides each spread pair", 126, 126),
        ("boundaryCases", "Matcher spread boundaries", "The pinned Matcher decides encodable boundaries and the encoder rejects out-of-width values", 38, 35),
    ] {
        let rows = fixture[key].as_array().expect("spread matrix rows");
        let row = s.sequence(name, proves, |steps| {
            steps.check(rows.len() == count, &format!("{key} has {count} fixture rows (got {})", rows.len()));
            for (i, row) in rows.iter().enumerate() {
                let overrides = row.get("overrides").unwrap_or(row);
                let label = row["id"].as_str().map_or_else(
                    || format!("pair {} (base {}, reduce {})", i + 1, row["baseSpreadBps"], row["reduceSpreadBps"]),
                    str::to_owned,
                );
                let expected = row["matcherAccepts"].as_bool().expect("matcherAccepts");
                let encoding_error = row["matcherRejection"].as_str().and_then(|reason| reason.strip_suffix(".encoding"));
                let n = overrides["nMkts"].as_u64().unwrap_or(1);
                // Invalid counts are tested against the one-market body.
                let count = usize::try_from(n).ok().filter(|n| (1..=pools.len()).contains(n)).unwrap_or(1);
                let markets = &pools[..count];
                let mut ix = init(markets);
                if let Err(field) = encode_matcher_spreads(&mut ix.data, &fixture["boundaryBase"], overrides) {
                    steps.check(!expected && encoding_error == Some(field), &format!("{label}: {field} cannot be encoded for Matcher.InitOracleAmm"));
                    continue;
                }

                let mut world = world.clone();
                world.sim.set_account(address, Account {
                    lamports: world.rent(size), data: vec![0; size],
                    owner: matcher_program(), executable: false, rent_epoch: 0,
                });
                let out = send(&mut world, &[&context], &[ix]);
                steps.transactions += 1;
                let state_ok = if out.accepted {
                    out.changed == [address] && world.data(address).starts_with(b"MRET")
                } else {
                    out.index == 0 && out.program == "Matcher" && out.changed.is_empty()
                };
                let actual = if out.accepted { "accepted" } else { &out.error };
                steps.check(encoding_error.is_none() && out.accepted == expected && state_ok,
                    &format!("{label}: matcherAccepts={expected}, got {actual} from {:?}, account changes valid: {state_ok}", out.program));
            }
            steps.check(steps.transactions == encodable,
                &format!("{key} sent {encodable} Matcher transactions (got {})", steps.transactions));
        });
        row.metric("fixtureRows", rows.len() as u64);
    }
}
