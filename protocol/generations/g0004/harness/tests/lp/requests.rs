// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Requests in a flat pool: exact prices, cancellation and the returns.

const ERR_NO_ROUND: u32 = 1432;

#[test]
fn a_deposit_pays_the_buffer_and_a_redemption_leaves_it() {
    let (mut world, p) = World::graduated();
    let before = world.money(&p);
    let full = World::reserved().curve(&site_a());
    let (capital, buffer) = full.pays_out(full.issued() as u64);
    assert_eq!(buffer, 4 * USDC);
    assert_eq!(before, Money { free: capital, locked: 0, profit: 0, buffer, im: 0, value: 0, open: 0, moves: 0 });
    let total = world.total(&p);

    let request = world.requests_deposit(&p, &deposit("alice", 100 * USDC));
    world.refused("before a later round", world.ix_execute(&p, request), &[], "Wrapper", ERR_NO_ROUND);
    world.priced_round(&p);
    let (held, cash) = (world.held(&p, "alice"), world.tokens(quote_of("alice")));
    world.executes(&p, request);
    let base = before.equity() + before.buffer;
    let minted = part(100 * USDC, total, base);
    let cost = u64::try_from((u128::from(minted) * u128::from(base)).div_ceil(u128::from(total))).unwrap();
    assert_eq!(world.held(&p, "alice") - held, minted);
    assert_eq!(world.tokens(quote_of("alice")) - cash, 100 * USDC - cost, "what the shares do not cost goes back");
    assert_eq!(world.capital(&p), before.free + cost);
    assert!(!world.exists(request));
    assert_eq!((world.u(p.key, pol::PENDING_DEPOSIT), world.tokens(p.deposit_escrow)), (0, 0));

    let (total, equity) = (world.total(&p), world.money(&p).equity());
    let request = world.requests_redemption(&p, &redemption("alice", minted));
    world.priced_round(&p);
    let cash = world.tokens(quote_of("alice"));
    world.executes(&p, request);
    let gross = part(minted, equity, total);
    let pay = gross - (gross * 20).div_ceil(10_000);
    assert_eq!(world.tokens(quote_of("alice")) - cash, pay);
    assert!(gross < cost, "the buffer share stays behind: {gross} of {cost}");
    assert_eq!(world.capital(&p), equity - pay, "and so does the exit fee");
    assert_eq!(world.total(&p), total - minted);
    assert!(!world.exists(request));
}

#[test]
fn a_deposit_below_its_minimum_goes_back() {
    let (mut world, p) = World::graduated();
    let q = Deposit { min_out: u64::MAX, ..deposit("bob", 10 * USDC) };
    let cash = world.tokens(quote_of("bob"));
    let request = world.requests_deposit(&p, &q);
    world.priced_round(&p);
    let (capital, total) = (world.capital(&p), world.total(&p));
    world.executes(&p, request);
    assert_eq!(world.tokens(quote_of("bob")), cash);
    assert_eq!((world.capital(&p), world.total(&p)), (capital, total));
}

#[test]
fn the_owner_cancels_while_no_round_came_and_nobody_else_does() {
    let (mut world, p) = World::graduated();
    let cash = world.tokens(quote_of("carol"));
    let request = world.requests_deposit(&p, &deposit("carol", 25 * USDC));
    let ix = world.ix_cancel(&p, at("carol"), request);
    world.refused("at once", ix.clone(), &[&wallet("carol")], "Wrapper", 1434);
    world.pass(200);
    let stranger = world.ix_cancel(&p, at("bob"), request);
    world.refused("by a stranger", stranger, &[&wallet("bob")], "Wrapper", 1437);
    world.ok("CancelLpRequest", ix, &[&wallet("carol")]);
    assert_eq!(world.tokens(quote_of("carol")), cash);
    assert!(!world.exists(request));
    assert_eq!(world.u(p.key, pol::PENDING_DEPOSIT), 0);
}

#[test]
fn what_an_account_cannot_take_stays_owed_and_is_collected() {
    let (mut world, p) = World::graduated();
    let held = world.held(&p, "bob");
    let request = world.requests_redemption(&p, &redemption("bob", held / 4));
    world.priced_round(&p);
    let (total, equity) = (world.total(&p), world.money(&p).equity());
    world.patch(quote_of("bob"), |a| a.data[108] = 2);
    world.executes(&p, request);
    let gross = part(held / 4, equity, total);
    let pay = gross - (gross * 20).div_ceil(10_000);
    assert_eq!(world.u(p.key, pol::OWED_QUOTE), pay);
    assert_eq!(world.tokens(p.deposit_escrow), pay);
    world.patch(quote_of("bob"), |a| a.data[108] = 1);
    let cash = world.tokens(quote_of("bob"));
    let ix = world.ix_collect_request(&p, "bob", request);
    world.ok("CollectRequest", ix, &[&wallet("bob")]);
    assert_eq!(world.tokens(quote_of("bob")) - cash, pay);
    assert_eq!((world.u(p.key, pol::OWED_QUOTE), world.tokens(p.deposit_escrow)), (0, 0));
    assert!(!world.exists(request));
}

/// Neither the payment nor the shares that stay can arrive: the one request holds both until its owner collects them.
#[test]
fn the_payment_and_the_unburned_shares_stay_owed_together() {
    let (mut world, p) = World::positioned(50_000_000);
    for user in ["alice", "bob"] {
        let ix = ix_token_transfer(user, world.shares(&p, user), world.shares(&p, "carol"), world.held(&p, user));
        world.must(&[ix], &[&wallet(user)]);
    }
    let shares = world.held(&p, "carol");
    let request = world.requests_redemption(&p, &redemption("carol", shares));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let (pay, kept) = world.redeems_for(&p, shares);
    assert!(pay > 0 && kept > 0);
    let own = world.shares(&p, "carol");
    for account in [quote_of("carol"), own] { world.patch(account, |a| a.data[108] = 2); }
    world.executes(&p, request);
    assert_eq!((world.u(p.key, pol::OWED_QUOTE), world.u(p.key, pol::OWED_SHARES)), (pay, kept));
    assert_eq!((world.tokens(p.deposit_escrow), world.tokens(p.share_escrow), world.u(p.key, pol::PENDING_REDEEM)), (pay, kept, 0));
    for account in [quote_of("carol"), own] { world.patch(account, |a| a.data[108] = 1); }
    let (cash, held) = (world.tokens(quote_of("carol")), world.held(&p, "carol"));
    let ix = world.ix_collect_request(&p, "carol", request);
    world.ok("CollectRequest", ix, &[&wallet("carol")]);
    assert_eq!((world.tokens(quote_of("carol")) - cash, world.held(&p, "carol") - held), (pay, kept));
    assert_eq!((world.u(p.key, pol::OWED_QUOTE), world.u(p.key, pol::OWED_SHARES)), (0, 0));
    assert!(!world.exists(request));
}
