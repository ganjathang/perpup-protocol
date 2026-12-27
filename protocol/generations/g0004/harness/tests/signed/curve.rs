// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The curve: the least shares of a buy, the most USDC of a buy, the least payment of a sale.

const BUY_SPEND: usize = 1;
const BUY_MINIMUM: usize = 9;
const SELL_MINIMUM: usize = 9;
const ERR_BUY_SHARES: u32 = 1174;
const ERR_SELL_MINIMUM: u32 = 1178;

/// Mint A's curve, open and bound, with a purchase of alice.
fn open_curve() -> (World, Site) {
    let mut world = World::with_head(&[]);
    let site = site_a();
    world.bound(&site);
    (world, site)
}

/// What a purchase that costs `net` and its fee takes from the buyer.
fn cost_of(curve: &CurveV1, net: u64) -> u64 { net + ceil_of(net, curve.u(crv::FEE_BPS), 10_000) }

/// The amounts that a buy moves: what the buyer pays and gets, and what the two escrows get.
#[track_caller]
fn bought(before: &World, after: &World, site: &Site, user: &str, net: u64, fee: u64, minted: u64) {
    let shares = shares_of(user, site.shares(0));
    assert_eq!(before.tokens(quote_of(user)) - after.tokens(quote_of(user)), net + fee, "paid");
    assert_eq!(after.tokens(shares) - before.tokens(shares), minted, "shares");
    assert_eq!(after.tokens(site.escrow()) - before.tokens(site.escrow()), net, "reserve");
    assert_eq!(after.tokens(site.fee_escrow()) - before.tokens(site.fee_escrow()), fee, "fee");
}

#[test]
fn the_least_shares_of_a_buy() {
    let (world, site) = open_curve();
    let spend = 7_777_777;
    let expected = world.curve(&site).purchase(spend).ok().expect("a purchase");
    let alice = wallet("alice");
    let ix = signing(&ix_buy(&world, &site, "alice", spend), BUY_MINIMUM, expected.minted);
    world.refused_untouched("one share more", &[signing(&ix, BUY_MINIMUM, expected.minted + 1)], &[&alice], Expect::Code("Curve", ERR_BUY_SHARES));
    let mut after = world.clone();
    after.takes("exactly the shares", &[ix], &[&alice]);
    bought(&world, &after, &site, "alice", expected.net, expected.fee, expected.minted);
}

#[test]
fn the_most_usdc_of_a_buy() {
    let (world, site) = open_curve();
    let curve = world.curve(&site);
    let alice = wallet("alice");
    let room = curve.u(crv::TARGET) - curve.u(crv::RESERVE);
    // One purchase in the middle of the curve and the one that fills it: each costs exactly the signed maximum.
    for (name, net) in [("a purchase", 5_000_003), ("the filling purchase", room)] {
        let spend = cost_of(&curve, net);
        let expected = curve.purchase(spend).ok().expect("a purchase");
        assert_eq!(expected.net + expected.fee, spend, "{name}");
        let less = curve.purchase(spend - 1).ok().expect("a purchase");
        assert!(less.net + less.fee <= spend - 1 && less.minted < expected.minted, "{name}: one atom less buys less");
        let ix = signing(&ix_buy(&world, &site, "alice", spend), BUY_MINIMUM, expected.minted);
        world.refused_untouched(&format!("{name}, one atom less"), &[signing(&ix, BUY_SPEND, spend - 1)], &[&alice], Expect::Code("Curve", ERR_BUY_SHARES));
        let mut after = world.clone();
        after.takes(name, &[ix], &[&alice]);
        bought(&world, &after, &site, "alice", expected.net, expected.fee, expected.minted);
        // Without a minimum the maximum is still the most that is taken.
        let mut cheaper = world.clone();
        cheaper.takes(name, &[ix_buy(&world, &site, "alice", spend - 1)], &[&alice]);
        bought(&world, &cheaper, &site, "alice", less.net, less.fee, less.minted);
    }
}

#[test]
fn the_least_payment_of_a_sale() {
    let (world, site) = open_curve();
    let mint = site.shares(0);
    let shares = world.tokens(shares_of("alice", mint)) / 3;
    let sale = world.curve(&site).sale(shares, world.supply(mint), false).ok().expect("a sale");
    let payment = sale.out - sale.fee;
    let alice = wallet("alice");
    let ix = signing(&ix_sell(&world, &site, "alice", shares, false), SELL_MINIMUM, payment);
    world.refused_untouched("one atom more", &[signing(&ix, SELL_MINIMUM, payment + 1)], &[&alice], Expect::Code("Curve", ERR_SELL_MINIMUM));
    let mut after = world.clone();
    after.takes("exactly the payment", &[ix], &[&alice]);
    assert_eq!(after.tokens(quote_of("alice")) - world.tokens(quote_of("alice")), payment);
    assert_eq!(world.tokens(shares_of("alice", mint)) - after.tokens(shares_of("alice", mint)), shares);
    assert_eq!(world.tokens(site.escrow()) - after.tokens(site.escrow()), sale.out);
    assert_eq!(after.tokens(site.fee_escrow()) - world.tokens(site.fee_escrow()), sale.fee);
}
