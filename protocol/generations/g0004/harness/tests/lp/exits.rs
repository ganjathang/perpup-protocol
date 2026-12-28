// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What leaving a running market gives up, the last shares of one, the edges of the deposit rules and a
// cohort of several holders.

/// What a full exit out of a running market takes of its buffer. Nothing: the buffer stays in the market.
const LAST_SHARES_TAKE_OF_THE_BUFFER: u64 = 0;

impl World {
    /// Carol holds every share.
    fn all_to_carol(&mut self, p: &Pool) {
        for user in ["alice", "bob"] {
            let ix = ix_token_transfer(user, self.shares(p, user), self.shares(p, "carol"), self.held(p, user));
            self.must(&[ix], &[&wallet(user)]);
        }
    }
    fn warning(&self, p: &Pool, extinguished: u64, held: u64) -> serde_json::Value {
        self.answer(p, None, serde_json::json!({}), serde_json::json!({ "last": { "extinguished": extinguished.to_string(), "held": held.to_string() } }))["last"].clone()
    }
}

/// The one test that fixes what happens to the buffer when the last shares leave a running market: by a
/// redemption, and by the settlement of the last cohort.
#[test]
fn the_last_shares_out_of_a_running_market_leave_the_buffer() {
    let (mut world, p) = World::graduated();
    world.all_to_carol(&p);
    let (total, buffer, capital) = (world.total(&p), world.u(p.market, mkt::BUFFER), world.capital(&p));
    assert_eq!(number(&world.warning(&p, total, total)["buffer"]), buffer);
    assert!(world.warning(&p, total - 1, total).is_null());
    let q = Redemption { flags: NO_LOCK, ..redemption("carol", total) };
    let request = world.requests_redemption(&p, &q);
    world.priced_round(&p);
    let cash = world.tokens(quote_of("carol"));
    world.executes(&p, request);
    assert_eq!(world.tokens(quote_of("carol")) - cash, capital + LAST_SHARES_TAKE_OF_THE_BUFFER);
    assert_eq!((world.total(&p), world.u(p.market, mkt::BUFFER)), (0, buffer - LAST_SHARES_TAKE_OF_THE_BUFFER));

    // The same through a lock: the settlement burns the last shares.
    let (mut world, p) = World::positioned(50_000_000);
    world.all_to_carol(&p);
    let all = world.total(&p);
    let request = world.requests_redemption(&p, &redemption("carol", all));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    // A part is paid and the rest locks: the locked shares still hold the buffer, so there is no warning.
    let paid = number(&world.asked(&p, Some(request), serde_json::json!({}))["outcome"]["paid"]);
    assert!(paid > 0 && paid < all);
    assert!(world.warning(&p, paid, all).is_null());
    world.executes(&p, request);
    let locked = world.u(p.key, pol::LOCKED);
    assert_eq!(world.total(&p), locked, "the cohort is all that is left");
    world.closes(&p);
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let told = world.answer(&p, None, serde_json::json!({}), serde_json::json!({ "clock": world.clock_asked() }))["settlement"].clone();
    let buffer = world.u(p.market, mkt::BUFFER);
    assert_eq!(number(&told["givenUp"]["buffer"]), buffer);
    assert_eq!(number(&world.warning(&p, locked, locked)["buffer"]), buffer);
    world.must(&[world.ix_settle_fees(&p)], &[]);
    let equity = world.money(&p).equity();
    let ix = world.ix_settle_locked(&p);
    world.ok("SettleLocked", ix, &[&opener()]);
    assert_eq!(world.tokens(p.release_escrow), equity + LAST_SHARES_TAKE_OF_THE_BUFFER);
    assert_eq!((world.total(&p), world.u(p.market, mkt::BUFFER)), (0, buffer - LAST_SHARES_TAKE_OF_THE_BUFFER));
}

/// With the suggested rest the buffer still has a holder: all of it comes after the resolution, and who
/// joins before pays for it, to the atom.
#[test]
fn the_suggested_rest_keeps_the_buffer_and_prices_a_joiner() {
    let (mut world, p) = World::graduated();
    world.all_to_carol(&p);
    let (total, buffer) = (world.total(&p), world.u(p.market, mkt::BUFFER));
    let keep = number(&world.warning(&p, total, total)["keep"]);
    assert_eq!(keep, total.div_ceil(100).max(buffer).min(total));
    assert!(keep >= buffer && keep < total, "{keep} of {total}");
    let q = Redemption { flags: NO_LOCK, ..redemption("carol", total - keep) };
    let request = world.requests_redemption(&p, &q);
    world.priced_round(&p);
    world.executes(&p, request);
    assert_eq!((world.total(&p), world.held(&p, "carol")), (keep, keep));
    let capital = world.capital(&p);

    let mut ended = world.clone();
    ended.wind_down(&p);
    ended.resolve(&p, &[]);
    let cash = ended.tokens(quote_of("carol"));
    let ix = ended.ix_redeem_resolved(&p, "carol", keep);
    ended.ok("RedeemResolved", ix, &[&wallet("carol")]);
    assert_eq!(ended.tokens(quote_of("carol")) - cash, capital + buffer, "the whole buffer");

    let amount = 100 * USDC;
    let request = world.requests_deposit(&p, &deposit("alice", amount));
    world.priced_round(&p);
    let base = capital + buffer;
    let minted = part(amount, keep, base);
    let cost = u64::try_from((u128::from(minted) * u128::from(base)).div_ceil(u128::from(keep))).unwrap();
    assert!(minted > 0 && amount - cost <= base.div_ceil(keep), "the step of a share: {cost} of {amount}");
    let cash = world.tokens(quote_of("alice"));
    world.executes(&p, request);
    assert_eq!((world.held(&p, "alice"), world.tokens(quote_of("alice")) - cash), (minted, amount - cost));
    assert_eq!(world.capital(&p), capital + cost);
}

/// The client's two figures for what a redemption gives up, against the program: the unpaid gain is the
/// bound that the program compares, and the payment and both figures are the shares' part of everything.
#[test]
fn the_figures_given_up_are_the_ones_the_program_bounds() {
    let (world, p) = World::positioned(DOWN);
    let mine = world.held(&p, "alice") / 10;
    let mut probe = world.clone();
    let request = probe.requests_redemption(&p, &redemption("alice", mine));
    probe.priced_round(&p);
    probe.refresh(&p, p.portfolio);
    let told = probe.asked(&p, Some(request), serde_json::json!({}))["outcome"].clone();
    let (m, total) = (probe.money(&p), probe.total(&p));
    let (pay, unpaid, buffer, paid) = (number(&told["pay"]), number(&told["givenUp"]["unpaidProfit"]), number(&told["givenUp"]["buffer"]), number(&told["paid"]));
    assert!(unpaid > 0 && buffer > 0, "{told}");
    assert_eq!(pay + unpaid, part(paid, m.equity() + m.profit, total));
    assert_eq!(pay + unpaid + buffer, part(paid, m.equity() + m.profit + m.buffer, total));
    for (limit, returned) in [(unpaid, false), (unpaid - 1, true)] {
        let mut world = world.clone();
        let request = world.requests_redemption(&p, &Redemption { max_forfeit: limit, ..redemption("alice", mine) });
        world.priced_round(&p);
        let (cash, held) = (world.tokens(quote_of("alice")), world.held(&p, "alice"));
        world.executes(&p, request);
        let got = (world.tokens(quote_of("alice")) - cash, world.held(&p, "alice") - held);
        assert_eq!(got, if returned { (0, mine) } else { (pay, 0) }, "limit {limit}");
    }
}

/// An unpaid gain of exactly a twentieth of a share's price lets a deposit in; one atom less of everything
/// else sends it back.
#[test]
fn the_cap_on_the_unpaid_gain_holds_to_the_atom() {
    let (mut world, p) = World::positioned(10_000_000);
    world.trader("dana", 50 * USDC);
    let request = world.requests_deposit(&p, &deposit("alice", 10 * USDC));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let m = world.money(&p);
    let base = m.equity() + m.profit + m.buffer;
    let missing = (20 * m.profit).checked_sub(base).expect("the gain is above the cap");
    for (gift, joins) in [(missing, true), (missing - 1, false)] {
        let mut world = world.clone();
        world.donate(&p, "dana", false, gift);
        let (held, cash) = (world.held(&p, "alice"), world.tokens(quote_of("alice")));
        world.executes(&p, request);
        assert_eq!(world.held(&p, "alice") > held, joins, "gift {gift}");
        assert_eq!(world.tokens(quote_of("alice")) - cash < 10 * USDC, joins);
    }
}

/// Every settlement splits its own reward; the carry makes the pool's parts add up to four fifths of all.
#[test]
fn the_fee_carry_holds_over_several_settlements() {
    let (mut world, p) = World::graduated();
    world.trader("tom", 1_000 * USDC);
    // At a mark of 50 every reward of a high fee is a multiple of ten.
    world.mark_to(&p, 49_999_990);
    let (mut income, mut pooled, mut odd) = (0, 0, 0);
    for step in 0..6 {
        let quantity = world.capacity(&p) / 17 + 1_000_003 * step;
        world.priced_round(&p);
        world.trade(&p, "tom", true, false, quantity);
        world.priced_round(&p);
        world.trade(&p, "tom", false, true, quantity);
        world.refresh(&p, p.portfolio);
        let reward = world.u(p.market, mkt::REWARD);
        let capital = world.capital(&p);
        world.must(&[world.ix_settle_fees(&p)], &[]);
        income += reward;
        pooled += world.capital(&p) - capital;
        odd += u64::from(reward % 5 != 0);
        assert_eq!(pooled, income * 8_000 / 10_000, "step {step}");
        assert_eq!(world.u(p.key, pol::FEE_CARRY), income * 8_000 % 10_000);
        assert_eq!(world.u(p.key, pol::HELD), income - pooled);
    }
    assert!(odd >= 2, "rewards that leave a carry: {odd}");
}

/// Three holders lock in one epoch. Their lots split the settled payment to the atom, in any order.
#[test]
fn a_cohort_of_several_holders_is_paid_in_full() {
    let (mut world, p) = World::positioned(50_000_000);
    let users = ["alice", "bob", "carol"];
    let requests: Vec<Address> = users.iter().enumerate().map(|(i, user)| {
        world.requests_redemption(&p, &Redemption { nonce: i as u32, ..redemption(user, world.held(&p, user)) })
    }).collect();
    world.priced_round(&p);
    let mut locks = vec![];
    for (user, request) in users.iter().zip(&requests) {
        world.executes(&p, *request);
        let lot = p.lot(at(user), 7);
        locks.push((world.u(lot, 88), world.u(lot, 96)));
    }
    let locked = world.u(p.key, pol::LOCKED);
    assert!(locks.iter().all(|(_, lock)| *lock > 0));
    assert_eq!(locks.iter().map(|(_, lock)| lock).sum::<u64>(), locked);
    world.closes(&p);
    world.priced_round(&p);
    let ix = world.ix_settle_locked(&p);
    world.ok("SettleLocked", ix, &[&opener()]);
    let payment = world.tokens(p.release_escrow);
    let mut sum = 0;
    for i in [2, 0, 1] {
        let (start, lock) = locks[i];
        let cash = world.tokens(quote_of(users[i]));
        let ix = world.ix_collect_locked(&p, users[i], 0, 7);
        world.ok("CollectLocked", ix, &[&wallet(users[i])]);
        let got = world.tokens(quote_of(users[i])) - cash;
        assert_eq!(got, part(payment, start + lock, locked) - part(payment, start, locked), "{}", users[i]);
        sum += got;
    }
    assert_eq!((sum, world.tokens(p.release_escrow), world.u(p.key, pol::UNPAID)), (payment, 0, 0));
}

/// The curve's price rises along the way and the pool pays every share the average: the same shares bring more in a sale
/// just before the market starts than in a redemption right after it.
#[test]
fn a_late_sale_can_bring_more_than_a_redemption() {
    let site = Site::with(named("mint A"), Offer { target: 1_000 * USDC, curve_fee: 80, ..OFFER }, 0);
    let mut world = World::with_head(&[]);
    world.run(|w| step_open_at(w, &site));
    world.run(|w| step_buy(w, &site, "alice", site.terms.target));
    world.init_reference(site.mint);
    world.init_price(site.mint, 1);
    world.pass(600);
    world.run(|w| step_reopen(w, &site));
    let shares = world.supply(site.shares(0)) / 100;
    assert_eq!(shares, 2_000 * USDC);
    let gained = |after: &World, before: &World| after.tokens(quote_of("alice")) - before.tokens(quote_of("alice"));

    let mut sold = world.clone();
    sold.run(|w| step_sell(w, &site, "alice", shares, false));
    assert_eq!(gained(&sold, &world), 10_437_284);

    world.round_at(&site, 5_000_000, DEPTH);
    world.publish(&site);
    world.must(&[world.ix_reserve(&site, 7)], &[]);
    world.pass(1);
    let g = world.graduation_of(site, 7);
    world.must(&g.ixs(), &[]);
    let p = g.pool;
    assert_eq!((world.capital(&p), world.total(&p)), (1_000 * USDC, 100 * shares));
    let before = world.clone();
    let request = world.requests_redemption(&p, &redemption("alice", shares));
    world.priced_round(&p);
    world.executes(&p, request);
    assert_eq!((gained(&world, &before), world.u(p.key, pol::LOCKED)), (10_000_000, 0));
}
