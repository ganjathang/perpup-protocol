// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Wrappers with one line of the share accounting changed. Each scenario runs on the built Wrapper and on its faulty one,
// and says what the first has to give and what the fault makes of it. HARNESS_FAULTS is the directory that the build wrote.

/// What a scenario came to: the amount, the right one, and the wrong one that its fault stands for.
struct Amounts { got: u64, right: u64, wrong: u64 }

/// A deposit of 100 quote into a flat pool mints what the buffer's price allows. The fault forgets the buffer.
fn pays_for_the_buffer(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let amount = 100 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.priced_round(&p);
    let (m, total, held) = (world.money(&p), world.total(&p), world.held(&p, "alice"));
    world.executes(&p, request);
    Amounts { got: world.held(&p, "alice") - held, right: part(amount, total, m.equity() + m.buffer), wrong: part(amount, total, m.equity()) }
}

/// A joiner pays the price of the minted shares rounded up. The fault rounds it down.
fn rounds_against_the_joiner(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let amount = 100 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.priced_round(&p);
    let (m, total, cash) = (world.money(&p), world.total(&p), world.tokens(quote_of("alice")));
    let base = m.equity() + m.buffer;
    let minted = part(amount, total, base);
    world.executes(&p, request);
    let right = (u128::from(minted) * u128::from(base)).div_ceil(u128::from(total)) as u64;
    Amounts { got: amount - (world.tokens(quote_of("alice")) - cash), right, wrong: part(minted, base, total) }
}

/// A deposit after the price moved against the pool is priced with the loss booked. The fault prices it with the money
/// that is written in the portfolio.
fn books_the_loss_first(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::positioned_with(replaced, 50_000_000);
    let amount = 10 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.mark_to(&p, 55_000_000);
    world.priced_round(&p);
    let mut booked = world.clone();
    booked.refresh(&p, p.portfolio);
    let (m, old) = (booked.money(&p), world.money(&p));
    assert!(m.equity() < old.equity(), "the pool lost");
    let (total, held) = (world.total(&p), world.held(&p, "alice"));
    world.executes(&p, request);
    let minted = |m: Money| part(amount, total, m.equity() + m.profit + m.buffer);
    Amounts { got: world.held(&p, "alice") - held, right: minted(m), wrong: minted(old) }
}

/// A settlement of fees in a running market leaves its buffer. The fault takes all of it into the pool.
fn keeps_the_buffer_while_running(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let right = world.u(p.market, mkt::BUFFER);
    world.ok("SettleFees", world.ix_settle_fees(&p), &[]);
    Amounts { got: world.u(p.market, mkt::BUFFER), right, wrong: 0 }
}

#[test]
fn faulty_share_accounting_is_caught() {
    let cases: [(&str, fn(&[(&str, &str)]) -> Amounts); 4] = [
        ("lp_buffer", pays_for_the_buffer), ("lp_rounding", rounds_against_the_joiner),
        ("lp_early_buffer", keeps_the_buffer_while_running), ("lp_no_refresh", books_the_loss_first),
    ];
    for (fault, scenario) in cases {
        let built = scenario(&[]);
        assert_eq!(built.got, built.right, "{fault}: the scenario on the built Wrapper");
        let faulty = scenario(&[("WRAPPER", &changed_build(fault))]);
        caught_by_amount(fault, faulty.got, faulty.right, faulty.wrong);
    }
}
