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

/// What an execution gives Carol: USDC and shares back.
fn gets(world: &mut World, p: &Pool, q: &Redemption) -> (u64, u64) {
    let request = world.requests_redemption(p, q);
    world.priced_round(p);
    let (cash, held) = (world.tokens(quote_of("carol")), world.held(p, "carol"));
    world.executes(p, request);
    (world.tokens(quote_of("carol")) - cash, world.held(p, "carol") - held)
}

/// Carol holds every share of a pool with a position, and asks for four fifths of them: more than is free, and less
/// than Core would let the pool pay.
fn more_than_free(replaced: &[(&str, &str)]) -> (World, Pool, Redemption) {
    let (mut world, p) = World::positioned_with(replaced, 50_000_000);
    world.all_to_carol(&p);
    let q = redemption("carol", world.total(&p) / 5 * 4);
    (world, p, q)
}
fn part_of(world: &World, p: &Pool, shares: u64) -> (u64, u64) { world.redeems_for(p, shares) }

fn keeps_the_reserve(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, q) = more_than_free(replaced);
    let right = part_of(&world, &p, q.shares).0;
    let gross = part(q.shares, world.expected_money(&p).expect("a refresh").equity(), world.total(&p));
    Amounts { got: gets(&mut world, &p, &q).0, right, wrong: gross - (gross * 20).div_ceil(10_000) }
}
fn keeps_the_fee(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let q = redemption("carol", world.held(&p, "carol") / 2);
    let gross = part(q.shares, world.money(&p).equity(), world.total(&p));
    Amounts { got: gets(&mut world, &p, &q).0, right: gross - (gross * 20).div_ceil(10_000), wrong: gross }
}
fn frees_the_last_share_of_the_fee(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    world.all_to_carol(&p);
    let (q, all) = (redemption("carol", world.total(&p)), world.capital(&p));
    Amounts { got: gets(&mut world, &p, &q).0, right: all, wrong: all - (all * 20).div_ceil(10_000) }
}
fn burns_only_what_is_free(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, q) = more_than_free(replaced);
    let right = part_of(&world, &p, q.shares).1;
    Amounts { got: gets(&mut world, &p, &q).1, right, wrong: 0 }
}
/// The least payment is what the whole redemption would pay: the free part is paid more than that for each share.
fn scales_the_least_payment(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, q) = more_than_free(replaced);
    let (pay, kept) = part_of(&world, &p, q.shares);
    let q = Redemption { min_out: part(pay, q.shares, q.shares - kept) - 1, ..q };
    assert!(q.min_out > pay);
    Amounts { got: gets(&mut world, &p, &q).0, right: pay, wrong: 0 }
}
/// The limit on the unpaid gain is what the free part gives up: too much for that part.
fn scales_the_limit_on_the_gain(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::positioned_with(replaced, DOWN);
    world.all_to_carol(&p);
    let q = redemption("carol", world.total(&p) / 100 * 99);
    let mut probe = world.clone();
    let request = probe.requests_redemption(&p, &q);
    probe.priced_round(&p);
    probe.refresh(&p, p.portfolio);
    let told = probe.asked(&p, Some(request), serde_json::json!({}))["outcome"].clone();
    let (pay, kept, unpaid) = (number(&told["pay"]), number(&told["kept"]), number(&told["givenUp"]["unpaidProfit"]));
    assert!(kept > 0 && unpaid > 0 && !told["returned"].as_bool().unwrap(), "{told}");
    Amounts { got: gets(&mut world, &p, &Redemption { max_forfeit: unpaid, ..q }).0, right: 0, wrong: pay }
}
fn takes_a_part_only_on_request(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, q) = more_than_free(replaced);
    let pay = part_of(&world, &p, q.shares).0;
    let request = world.requests_redemption(&p, &Redemption { flags: ACCEPT_ZERO, ..q });
    world.priced_round(&p);
    let cash = world.tokens(quote_of("carol"));
    world.ok("ExecuteLpRequest", world.ix_execute_by(&p, "carol", request), &[&wallet("carol")]);
    Amounts { got: world.tokens(quote_of("carol")) - cash, right: 0, wrong: pay }
}
fn returns_the_other_shares(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, q) = more_than_free(replaced);
    let kept = part_of(&world, &p, q.shares).1;
    Amounts { got: gets(&mut world, &p, &q).1, right: kept, wrong: 0 }
}
/// The pool has no money left: an accepted zero ends the shares.
fn ends_the_shares_of_an_empty_pool(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    world.patch_u64(p.portfolio, pfl::CAPITAL, 0);
    let q = redemption("carol", world.held(&p, "carol"));
    Amounts { got: gets(&mut world, &p, &q).1, right: 0, wrong: q.shares }
}
fn ends_the_pricing_window(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let q = redemption("carol", world.held(&p, "carol") / 2);
    let request = world.requests_redemption(&p, &q);
    world.pass(1_500);
    world.priced_round(&p);
    let (cash, gross) = (world.tokens(quote_of("carol")), part(q.shares, world.money(&p).equity(), world.total(&p)));
    world.executes(&p, request);
    Amounts { got: world.tokens(quote_of("carol")) - cash, right: 0, wrong: gross - (gross * 20).div_ceil(10_000) }
}

/// A deposit that signed one atom less than the figure: nothing is taken. `signed` below the figure by the exit fee too
/// catches a figure without it.
fn takes_no_shares_above(replaced: &[(&str, &str)], by_the_fee: bool) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let amount = 100 * USDC;
    world.priced_round(&p);
    let (minted, cost, loss) = world.figure(&p, amount);
    let gross = part(minted, world.money(&p).equity() + cost, world.total(&p) + minted);
    let fee = u64::try_from((u128::from(gross) * EXIT_FEE_BPS).div_ceil(10_000)).unwrap();
    let max_loss = if by_the_fee { loss - fee } else { loss - 1 };
    Amounts { got: world.joins_with(&p, &Deposit { max_loss, ..deposit("alice", amount) }), right: 0, wrong: minted }
}
fn holds_the_signed_loss(replaced: &[(&str, &str)]) -> Amounts { takes_no_shares_above(replaced, false) }
fn counts_the_exit_fee_in_the_loss(replaced: &[(&str, &str)]) -> Amounts { takes_no_shares_above(replaced, true) }

/// Carol asks for all in full or nothing while not all is free, and somebody else executes. `got` is what she holds again.
fn keeps_a_waiting_request(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, q) = more_than_free(replaced);
    let request = world.requests_redemption(&p, &Redemption { flags: ACCEPT_ZERO, ..q });
    world.priced_round(&p);
    let held = world.held(&p, "carol");
    let ix = world.ix_execute(&p, request);
    send(&mut world, &[], &[compute_limit(1_400_000), ix]);
    Amounts { got: world.held(&p, "carol") - held, right: 0, wrong: q.shares }
}
/// A redemption below its least payment, executed by somebody else: the request stays.
fn keeps_a_missed_redemption(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let q = redemption("carol", world.held(&p, "carol") / 2);
    let request = world.requests_redemption(&p, &Redemption { flags: TAKE_FREE, min_out: MAX, ..q });
    world.priced_round(&p);
    let held = world.held(&p, "carol");
    let ix = world.ix_execute(&p, request);
    send(&mut world, &[], &[compute_limit(1_400_000), ix]);
    Amounts { got: world.held(&p, "carol") - held, right: 0, wrong: q.shares }
}
/// A deposit one atom above its signed loss, executed by somebody else: the request stays.
fn keeps_a_missed_deposit(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::graduated_with(replaced);
    let amount = 100 * USDC;
    world.priced_round(&p);
    let (_, _, loss) = world.figure(&p, amount);
    let request = world.requests_deposit(&p, &Deposit { max_loss: loss - 1, ..deposit("alice", amount) });
    world.priced_round(&p);
    let cash = world.tokens(quote_of("alice"));
    let ix = world.ix_execute(&p, request);
    send(&mut world, &[], &[compute_limit(1_400_000), ix]);
    Amounts { got: world.tokens(quote_of("alice")) - cash, right: 0, wrong: amount }
}

/// Carol's redemption of a quarter from a short pool, and what it pays at a look 10 percent above the mark and at the mark.
fn loses_up_to_the_look(replaced: &[(&str, &str)], gain: u64) -> (World, Pool, Address, [u64; 2]) {
    let (mut world, p) = World::positioned_with(replaced, MARK);
    let shares = world.held(&p, "carol") / 4;
    let request = world.requests_redemption(&p, &redemption("carol", shares));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    if gain > 0 { world.owes_the_pool(&p, gain); }
    let level = world.redeems_for(&p, shares).0;
    world.looks_at(&p, MARK + MARK / 10);
    let below = world.redeems_for(&p, shares).0;
    assert!(0 < below && below < level);
    (world, p, request, [below, level])
}
fn pays_at_the_look(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, request, [right, wrong]) = loses_up_to_the_look(replaced, 0);
    Amounts { got: world.ends(&p, "carol", request).0, right, wrong }
}
/// The unpaid gain of a tenth of a quote covers that much of the loss up to the look.
fn takes_the_loss_from_the_gain_first(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, request, [right, _]) = loses_up_to_the_look(replaced, USDC / 10);
    let (m, shares) = (world.expected_money(&p).unwrap(), u64_at(&world.data(request), 144));
    let gross = part(shares, u64::try_from(i128::from(m.equity()) + m.moves).unwrap(), world.total(&p));
    Amounts { got: world.ends(&p, "carol", request).0, right, wrong: gross - (gross * 20).div_ceil(10_000) }
}
/// The look is that of the slot before. Carol executes, whom the bound on the look does not stop.
fn takes_no_earlier_look(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, request, [wrong, _]) = loses_up_to_the_look(replaced, 0);
    world.set_price_word(&p, 224, (world.now().0 - 1) << 16);
    let cash = world.tokens(quote_of("carol"));
    let ix = world.ix_execute_by(&p, "carol", request);
    send(&mut world, &[&wallet("carol")], &[compute_limit(1_400_000), ix]);
    Amounts { got: world.tokens(quote_of("carol")) - cash, right: 0, wrong }
}
/// The position has lost all of the equity at the look, and Carol accepts nothing: `got` is what she holds again.
fn ends_no_share_for_nothing(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, request, _) = loses_up_to_the_look(replaced, 0);
    let shares = u64_at(&world.data(request), 144);
    world.looks_at(&p, MARK + 1 + part(world.expected_money(&p).unwrap().equity(), 1_000_000, world.stands_for(&p, p.portfolio)));
    Amounts { got: world.ends(&p, "carol", request).1, right: shares, wrong: 0 }
}
/// Alice's deposit into a short pool, at a look 10 percent below the mark, which is the pool's gain.
fn pays_for_the_gain_up_to_the_look(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::positioned_with(replaced, MARK);
    let request = world.requests_deposit(&p, &deposit("alice", 100 * USDC));
    world.priced_round(&p);
    let wrong = world.figure(&p, 100 * USDC).0;
    world.looks_at(&p, MARK - MARK / 10);
    Amounts { right: world.figure(&p, 100 * USDC).0, wrong, got: world.ends(&p, "alice", request).1 }
}
/// A deposit that signed what leaving at once costs at the mark, at a look where it costs more. Alice executes it.
fn counts_the_look_in_the_loss(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::positioned_with(replaced, MARK);
    let mut probe = world.clone();
    probe.priced_round(&p);
    probe.looks_at(&p, MARK);
    let (minted, _, max_loss) = probe.figure(&p, 100 * USDC);
    let request = world.requests_deposit(&p, &Deposit { max_loss, ..deposit("alice", 100 * USDC) });
    world.priced_round(&p);
    world.looks_at(&p, MARK + MARK / 10);
    let held = world.held(&p, "alice");
    let ix = world.ix_execute_by(&p, "alice", request);
    world.ok("ExecuteLpRequest", ix, &[&wallet("alice")]);
    Amounts { got: world.held(&p, "alice") - held, right: 0, wrong: minted }
}

/// Somebody else executes Carol's redemption at a look where the pool has lost a tenth of the mark, and Alice's deposit at one
/// where it has gained as much: both requests stay.
fn keeps_a_far_redemption(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p, request, [wrong, _]) = loses_up_to_the_look(replaced, 0);
    let cash = world.tokens(quote_of("carol"));
    let ix = world.ix_execute(&p, request);
    send(&mut world, &[], &[compute_limit(1_400_000), ix]);
    Amounts { got: world.tokens(quote_of("carol")) - cash, right: 0, wrong }
}
fn keeps_a_far_deposit(replaced: &[(&str, &str)]) -> Amounts {
    let (mut world, p) = World::positioned_with(replaced, MARK);
    let request = world.requests_deposit(&p, &deposit("alice", 100 * USDC));
    world.priced_round(&p);
    world.looks_at(&p, MARK - MARK / 10);
    let (wrong, held) = (world.figure(&p, 100 * USDC).0, world.held(&p, "alice"));
    let ix = world.ix_execute(&p, request);
    send(&mut world, &[], &[compute_limit(1_400_000), ix]);
    Amounts { got: world.held(&p, "alice") - held, right: 0, wrong }
}

#[test]
fn faulty_share_accounting_is_caught() {
    let cases: [(&str, fn(&[(&str, &str)]) -> Amounts); 27] = [
        ("lp_buffer", pays_for_the_buffer), ("lp_rounding", rounds_against_the_joiner),
        ("lp_early_buffer", keeps_the_buffer_while_running), ("lp_no_refresh", books_the_loss_first),
        ("lp_reserve", keeps_the_reserve), ("lp_exit_fee", keeps_the_fee), ("lp_last_fee", frees_the_last_share_of_the_fee),
        ("lp_burn_all", burns_only_what_is_free), ("lp_least", scales_the_least_payment), ("lp_forfeit", scales_the_limit_on_the_gain),
        ("lp_whole", takes_a_part_only_on_request), ("lp_rest", returns_the_other_shares), ("lp_empty", ends_the_shares_of_an_empty_pool),
        ("lp_window", ends_the_pricing_window),
        ("lp_loss", holds_the_signed_loss), ("lp_loss_fee", counts_the_exit_fee_in_the_loss),
        ("lp_wait_stranger", keeps_a_waiting_request), ("lp_missed_deposit", keeps_a_missed_deposit),
        ("lp_missed_redemption", keeps_a_missed_redemption),
        ("lp_look", pays_at_the_look), ("lp_look_join", pays_for_the_gain_up_to_the_look), ("lp_look_loss", counts_the_look_in_the_loss),
        ("lp_look_gain", takes_the_loss_from_the_gain_first), ("lp_look_slot", takes_no_earlier_look), ("lp_look_empty", ends_no_share_for_nothing),
        ("lp_near", keeps_a_far_redemption), ("lp_near_way", keeps_a_far_deposit),
    ];
    for (fault, scenario) in cases {
        let built = scenario(&[]);
        assert_eq!(built.got, built.right, "{fault}: the scenario on the built Wrapper");
        let faulty = scenario(&[("WRAPPER", &changed_build(fault))]);
        caught_by_amount(fault, faulty.got, faulty.right, faulty.wrong);
    }
}
