// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Wrappers with one line of the share accounting changed. Each scenario holds on the built Wrapper and
// fails on its faulty one. HARNESS_FAULTS is the directory that the build wrote.

/// A deposit of 100 quote into a flat pool mints what the buffer's price allows.
fn pays_for_the_buffer(replaced: &[(&str, &str)]) -> bool {
    let (mut world, p) = World::graduated_with(replaced);
    let amount = 100 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.priced_round(&p);
    let (m, total, held) = (world.money(&p), world.total(&p), world.held(&p, "alice"));
    world.executes(&p, request);
    world.held(&p, "alice") - held == part(amount, total, m.equity() + m.buffer)
}

/// A joiner pays the price of the minted shares rounded up.
fn rounds_against_the_joiner(replaced: &[(&str, &str)]) -> bool {
    let (mut world, p) = World::graduated_with(replaced);
    let amount = 100 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.priced_round(&p);
    let (m, total, cash) = (world.money(&p), world.total(&p), world.tokens(quote_of("alice")));
    let base = m.equity() + m.buffer;
    let cost = (u128::from(part(amount, total, base)) * u128::from(base)).div_ceil(u128::from(total));
    world.executes(&p, request);
    u128::from(amount - (world.tokens(quote_of("alice")) - cash)) == cost
}

/// A settlement of fees in a running market leaves its buffer.
fn keeps_the_buffer_while_running(replaced: &[(&str, &str)]) -> bool {
    let (world, p) = World::graduated_with(replaced);
    let buffer = world.u(p.market, mkt::BUFFER);
    let mut after = world.clone();
    let out = send(&mut after, &[], &[compute_limit(1_400_000), world.ix_settle_fees(&p)]);
    out.accepted && after.u(p.market, mkt::BUFFER) == buffer
}

/// A deposit after the price moved against the pool is priced with the loss booked.
fn books_the_loss_first(replaced: &[(&str, &str)]) -> bool {
    let (mut world, p) = World::positioned_with(replaced, 50_000_000);
    let amount = 10 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.mark_to(&p, 55_000_000);
    world.priced_round(&p);
    let mut booked = world.clone();
    booked.refresh(&p, p.portfolio);
    let m = booked.money(&p);
    assert!(m.equity() < world.money(&p).equity(), "the pool lost");
    let (total, held) = (world.total(&p), world.held(&p, "alice"));
    world.executes(&p, request);
    world.held(&p, "alice") - held == part(amount, total, m.equity() + m.profit + m.buffer)
}

#[test]
fn faulty_share_accounting_is_caught() {
    let directory = std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory");
    let cases: [(&str, fn(&[(&str, &str)]) -> bool); 4] = [
        ("lp_buffer", pays_for_the_buffer), ("lp_rounding", rounds_against_the_joiner),
        ("lp_early_buffer", keeps_the_buffer_while_running), ("lp_no_refresh", books_the_loss_first),
    ];
    for (fault, holds) in cases {
        assert!(holds(&[]), "{fault}: the scenario on the built Wrapper");
        let path = format!("{directory}/fault_{fault}.so");
        assert!(!holds(&[("WRAPPER", &path)]), "{fault} was not caught");
    }
}
