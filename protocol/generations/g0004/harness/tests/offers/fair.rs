// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A fair launch: one price for every purchase before the start, everybody can leave, and no part of the collected fees
// goes to a seller. Every step is compared with the model byte for byte.

const FAIR: Offer = Offer { kind: 1, ..OFFER };

fn fair() -> Site { Site::with(named("mint A"), FAIR, 0) }

fn opened_fair(target: u64, curve_fee: u16) -> (World, Site) {
    let mut world = World::with_head(&[]);
    let site = Site::with(named("mint A"), Offer { target, curve_fee, ..FAIR }, 0);
    world.modelled(|w| step_open_at(w, &site));
    (world, site)
}

impl World {
    fn shares_held(&self, site: &Site, user: &str) -> u64 { self.tokens(shares_of(user, site.shares(0))) }
}

#[test]
fn a_fair_launch_sells_at_one_price() {
    let (mut world, site) = opened_fair(TARGET, FEE_BPS as u16);
    world.modelled(|w| step_buy(w, &site, "alice", 10_000_000));
    world.modelled(|w| step_buy(w, &site, "bob", 200_000_000));
    world.modelled(|w| step_buy(w, &site, "carol", 10_000_000));
    assert_eq!((world.shares_held(&site, "alice"), world.shares_held(&site, "bob"), world.shares_held(&site, "carol")), (2_000_000_000, 40_000_000_000, 2_000_000_000));
    let c = world.curve(&site);
    assert_eq!((c.u(crv::POT), c.u(crv::RESERVE)), (0, 220_000_000));
}

#[test]
fn everybody_can_leave_a_fair_launch_and_it_fills_again() {
    let (mut world, site) = opened_fair(TARGET, FEE_BPS as u16);
    world.modelled(|w| step_buy(w, &site, "alice", 100_000_000));
    world.modelled(|w| step_buy(w, &site, "bob", 100_000_000));
    for shares in [199, 200, 201] {
        world.modelled(|w| step_sell(w, &site, "alice", shares, true));
    }
    let ix = ix_sell(&world, &site, "alice", 1, false);
    world.refused_untouched("a sale that brings nothing, not accepted as zero", &[ix], &[&wallet("alice")], Expect::Code("Curve", 1179));
    world.modelled(|w| step_sell(w, &site, "alice", 1, true));
    let half = world.shares_held(&site, "alice") / 2;
    world.modelled(|w| step_sell(w, &site, "alice", half, false));
    world.modelled(|w| step_buy(w, &site, "carol", 50_000_000));
    let rest = world.shares_held(&site, "alice");
    world.modelled(|w| step_sell(w, &site, "alice", rest, false));
    let carol = world.shares_held(&site, "carol");
    world.modelled(|w| step_sell(w, &site, "carol", carol, false));
    let before = world.curve(&site).u(crv::POOL_PART);
    let last = world.shares_held(&site, "bob");
    world.modelled(|w| step_sell(w, &site, "bob", last, false));
    let c = world.curve(&site);
    assert_eq!((c.u(crv::RESERVE), c.u(crv::POT), c.u(crv::VS)), (0, 0, 2_000 * TARGET));
    assert!(c.u(crv::POOL_PART) >= before);
    world.modelled(|w| step_buy(w, &site, "alice", 10_000_000));
    assert_eq!(world.shares_held(&site, "alice"), 2_000_000_000);
}

#[test]
fn shares_burned_outside_leave_the_last_seller_the_whole_reserve() {
    let (mut world, site) = opened_fair(TARGET, FEE_BPS as u16);
    world.modelled(|w| step_buy(w, &site, "alice", 100_000_000));
    world.modelled(|w| step_buy(w, &site, "bob", 100_000_000));
    let half = world.shares_held(&site, "alice") / 2;
    world.must(&[ix_token_burn("alice", site.shares(0), half)], &[&wallet("alice")]);
    let all = world.shares_held(&site, "bob");
    world.modelled(|w| step_sell(w, &site, "bob", all, false));
    let rest = world.shares_held(&site, "alice");
    world.modelled(|w| step_sell(w, &site, "alice", rest, false));
    assert_eq!(world.curve(&site).u(crv::RESERVE), 0);
}

/// The smallest and the largest target, each at the lowest and the highest fee: one unit short of it, filled, and reopened.
#[test]
fn the_target_is_missed_by_one_and_then_met_at_both_ends() {
    for (target, curve_fee) in [(2_000_000, 80), (2_000_000, 9_999), (1_000_000_000_000, 80), (1_000_000_000_000, 9_999)] {
        let (mut world, site) = opened_fair(target, curve_fee);
        world.modelled(|w| step_buy(w, &site, "alice", target - 1));
        assert_eq!(world.curve(&site).phase(), OPEN);
        world.modelled(|w| step_buy(w, &site, "bob", 10));
        let c = world.curve(&site);
        assert_eq!((c.phase(), c.u(crv::RESERVE), world.shares_held(&site, "bob")), (FROZEN, target, 200));
        let ix = ix_sell(&world, &site, "bob", 200, true);
        world.refused_untouched("a sale while the curve is full", &[ix], &[&wallet("bob")], Expect::Code("Curve", 1176));
        let ix = ix_buy(&world, &site, "bob", 10);
        world.refused_untouched("a purchase while the curve is full", &[ix], &[&wallet("bob")], Expect::Code("Curve", 1172));
        world.pass(600);
        world.modelled(|w| step_reopen(w, &site));
        let all = world.shares_held(&site, "alice");
        world.modelled(|w| step_sell(w, &site, "alice", all, false));
        world.modelled(|w| step_sell(w, &site, "bob", 200, false));
        assert_eq!(world.curve(&site).u(crv::RESERVE), 0);
    }
}

/// The kind is part of the offer: a purchase signed for one kind is not taken by the curve of the other.
#[test]
fn a_purchase_signed_for_one_kind_is_not_taken_for_the_other() {
    let mut world = World::with_head(&[]);
    let (curve, fair) = (site_a(), fair());
    assert!(curve.key != fair.key && curve.offer != fair.offer);
    world.modelled(|w| step_open_at(w, &curve));
    world.modelled(|w| step_open_at(w, &fair));
    world.share_account("alice", curve.shares(0));
    world.share_account("alice", fair.shares(0));
    for (signed, other) in [(curve, fair), (fair, curve)] {
        let mut crossed = ix_buy(&world, &signed, "alice", 1_000_000);
        crossed.accounts[1] = w(other.key);
        let before = (world.curve(&curve), world.curve(&fair));
        let out = send(&mut world.clone(), &[&wallet("alice")], &[crossed]);
        assert!(!out.accepted);
        assert_eq!((world.curve(&curve), world.curve(&fair)), before);
    }
}

/// With fees above the fee rate of the target, the capital takes that much of them and the buffer receiver the rest.
fn started_after_heavy_trading(replaced: &[(&str, &str)]) -> (u64, u64, u64) {
    let mut world = World::with_head(replaced);
    let site = Site::with(named("mint A"), Offer { curve_fee: 9_999, ..FAIR }, 0);
    world.modelled(|w| step_open_at(w, &site));
    world.modelled(|w| step_buy(w, &site, "alice", TARGET - 1));
    let all = world.shares_held(&site, "alice");
    world.modelled(|w| step_sell(w, &site, "alice", all, false));
    world.modelled(|w| step_buy(w, &site, "carol", TARGET));
    let c = world.curve(&site);
    let fees = c.u(crv::POT) + c.u(crv::POOL_PART);
    let pool = world.starts(site, 1);
    (u64_at(&world.data(pool.portfolio), 104), fees, TARGET * 9_999 / 10_000)
}

#[test]
fn a_fair_launch_starts_with_at_most_the_fee_rate_of_its_target() {
    let (capital, fees, limit) = started_after_heavy_trading(&[]);
    assert!(fees > limit, "{fees} of fees, {limit} at most");
    assert_eq!(capital, TARGET + limit);
}

/// The same scenarios against builds that leave one rule out each.
#[test]
fn faulty_fair_rules_are_caught() {
    let net = 100_000_000;
    let bought = |fault: &str| {
        let mut world = World::with_head(&[("CURVE", &changed_build(fault))]);
        let site = fair();
        let open = ix_open(&mut world, &site);
        world.must(&[compute_limit(1_400_000), open], &[&opener()]);
        world.share_account("alice", site.shares(0));
        let buy = ix_buy(&world, &site, "alice", net);
        world.must(&[buy], &[&wallet("alice")]);
        (world, site)
    };

    let mut world = World::with_head(&[("CURVE", &changed_build("kind_range"))]);
    let site = Site::with(named("mint A"), Offer { kind: 2, ..OFFER }, 0);
    let open = ix_open(&mut world, &site);
    world.must(&[compute_limit(1_400_000), open], &[&opener()]);
    assert_eq!(world.curve(&site).0[crv::KIND], 2);
    caught("kind_range");

    let (world, site) = bought("fair_pot");
    assert_ne!(world.curve(&site).u(crv::POT), 0);
    caught("fair_pot");

    let (world, site) = bought("fair_shares");
    let along_the_path = (u128::from(net) * 2_000 * u128::from(TARGET) / (9 * u128::from(TARGET) + u128::from(net))) as u64;
    caught_by_amount("fair_shares", world.shares_held(&site, "alice"), 200 * net, along_the_path);

    let (mut world, site) = bought("fair_out");
    let c = world.curve(&site);
    let half = world.shares_held(&site, "alice") / 2;
    let along_the_path = (u128::from(half) * c.w(crv::VQ) / (c.w(crv::VS) + u128::from(half))) as u64;
    let sell = ix_sell(&world, &site, "alice", half, false);
    world.must(&[sell], &[&wallet("alice")]);
    caught_by_amount("fair_out", c.u(crv::RESERVE) - world.curve(&site).u(crv::RESERVE), half / 200, along_the_path);

    let (capital, fees, limit) = started_after_heavy_trading(&[("CURVE", &changed_build("fair_capital"))]);
    caught_by_amount("fair_capital", capital, TARGET + limit, TARGET + fees);
}
