// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The curve: the least shares of a purchase, the most USDC of a purchase, the least payment of a sale.

const BUY_MOST: usize = 9;
const BUY_LEAST: usize = 17;
const SELL_MINIMUM: usize = 9;
const ERR_BUY_SPEND: u32 = 1169;
const ERR_BUY_SHARES: u32 = 1174;
const ERR_SELL_MINIMUM: u32 = 1178;

/// Mint A's curve, open and bound, with a purchase of alice.
fn open_curve() -> (World, Site) {
    let mut world = World::with_head(&[]);
    let site = site_a();
    world.bound(&site);
    (world, site)
}

/// The purchase is taken with exactly these limits, and moves exactly the amounts of `p`.
#[track_caller]
fn takes_at_its_limits(world: &World, site: &Site, label: &str, p: &Purchase) {
    let alice = wallet("alice");
    let ix = signing(&signing(&ix_buy(world, site, "alice", p.net), BUY_LEAST, p.minted), BUY_MOST, p.total());
    world.refused_untouched(&format!("{label}: one share more"), &[signing(&ix, BUY_LEAST, p.minted + 1)], &[&alice], Expect::Code("Curve", ERR_BUY_SHARES));
    world.refused_untouched(&format!("{label}: one unit less"), &[signing(&ix, BUY_MOST, p.total() - 1)], &[&alice], Expect::Code("Curve", ERR_BUY_SPEND));
    let mut after = world.clone();
    after.takes(label, &[ix], &[&alice]);
    let shares = shares_of("alice", site.shares(0));
    assert_eq!(world.tokens(quote_of("alice")) - after.tokens(quote_of("alice")), p.total(), "{label}: paid");
    assert_eq!(after.tokens(shares) - world.tokens(shares), p.minted, "{label}: shares");
    assert_eq!(after.tokens(site.escrow()) - world.tokens(site.escrow()), p.net, "{label}: reserve");
    assert_eq!(after.tokens(site.fee_escrow()) - world.tokens(site.fee_escrow()), p.fee + p.entry, "{label}: fee and entry");
}

#[test]
fn the_two_limits_of_a_purchase() {
    let (world, site) = open_curve();
    let curve = world.curve(&site);
    let room = curve.u(crv::TARGET) - curve.u(crv::RESERVE);
    for (label, net) in [("a purchase", 7_777_777), ("the smallest purchase", 1), ("the filling purchase", room)] {
        let p = curve.purchase(net, world.supply(site.shares(0))).ok().expect("a purchase");
        assert!(p.net == net && p.entry > 0, "{label}: the pot has something, so an entry is due");
        takes_at_its_limits(&world, &site, label, &p);
    }
}

/// The curve takes what it still needs, and the buyer pays for that alone.
#[test]
fn a_purchase_beyond_the_target_is_cut() {
    let (world, site) = open_curve();
    let curve = world.curve(&site);
    let room = curve.u(crv::TARGET) - curve.u(crv::RESERVE);
    let p = curve.purchase(room, world.supply(site.shares(0))).ok().expect("a purchase");
    let mut after = world.clone();
    after.takes("everything", &[ix_buy(&world, &site, "alice", u64::MAX)], &[&wallet("alice")]);
    assert_eq!(world.tokens(quote_of("alice")) - after.tokens(quote_of("alice")), p.total());
    assert_eq!(after.curve(&site).phase(), FROZEN);
}

/// The layout of the released line, under its opcode, is no purchase here, whatever its amounts.
#[test]
fn an_earlier_purchase_packet_is_refused() {
    let (world, site) = open_curve();
    let new = ix_buy(&world, &site, "alice", 1_000_000);
    let old = edited(&new, |data, _| {
        let terms = data.split_off(25);
        data.truncate(17);
        data[0] = 1;
        data[9..17].fill(0);
        data.extend(&terms[..2]);
        data.extend([0; 2]); // the released line's reset number
        data.extend(&terms[2..]);
    });
    assert_eq!(old.data.len(), 29);
    let mut long = new.clone();
    long.data[0] = 1;
    let mut short = old.clone();
    short.data[0] = 2;
    let unknown = Expect::Runtime("Curve", "InvalidInstructionData");
    for (label, ix, expect) in [("opcode 1", old, unknown.clone()), ("opcode 1 with the new data", long, unknown),
        ("the earlier data under opcode 2", short, Expect::Code("Curve", ERR_MALFORMED))] {
        world.refused_untouched(label, &[ix], &[&wallet("alice")], expect);
    }
}

#[test]
fn the_least_payment_of_a_sale() {
    let (world, site) = open_curve();
    let mint = site.shares(0);
    let shares = world.tokens(shares_of("alice", mint)) / 3;
    let sale = world.curve(&site).sale(shares, world.supply(mint), false).ok().expect("a sale");
    let payment = sale.total();
    assert!(sale.part > 0, "the pot pays a part");
    let alice = wallet("alice");
    let ix = signing(&ix_sell(&world, &site, "alice", shares, false), SELL_MINIMUM, payment);
    world.refused_untouched("one atom more", &[signing(&ix, SELL_MINIMUM, payment + 1)], &[&alice], Expect::Code("Curve", ERR_SELL_MINIMUM));
    let mut after = world.clone();
    after.takes("exactly the payment", &[ix], &[&alice]);
    assert_eq!(after.tokens(quote_of("alice")) - world.tokens(quote_of("alice")), payment);
    assert_eq!(world.tokens(shares_of("alice", mint)) - after.tokens(shares_of("alice", mint)), shares);
    assert_eq!(world.tokens(site.escrow()) - after.tokens(site.escrow()), sale.out);
    assert_eq!(after.tokens(site.fee_escrow()) + sale.part, world.tokens(site.fee_escrow()) + sale.fee);
}
