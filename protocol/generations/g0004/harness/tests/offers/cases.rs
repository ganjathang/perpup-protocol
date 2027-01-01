// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Two offers of one coin beside each other. They differ in their terms, and nothing of one moves the other.

const LARGER: Offer = Offer { target: 600_000_000, curve_fee: 120, trading_fee: 1_000, leverage: 2, kind: 0 };

fn first() -> Site { Site::new("mint A", 0) }
fn second() -> Site { Site::with(named("mint A"), LARGER, 0) }

impl World {
    /// One modelled step: accepted or refused as the model says, with exactly the bytes it says.
    #[track_caller]
    fn modelled(&mut self, step: impl FnOnce(&mut World) -> Step) {
        let step = step(self);
        let mut steps = Steps::default();
        steps.step(self, &step);
        for (ok, what) in steps.checks { assert!(ok, "{what}"); }
    }
    /// What belongs to the offer of `site` alone while its curve is open.
    fn curve_side(&self, site: &Site) -> Vec<Vec<u8>> {
        [site.key, site.shares(0), site.escrow(), site.fee_escrow(), slot_key(site.offer), site.record().0].map(|k| self.data(k)).to_vec()
    }
    /// What belongs to a pool alone.
    fn pool_side(&self, p: &Pool) -> Vec<Vec<u8>> {
        [p.key, p.market, p.portfolio, p.matcher, p.adapter, p.deposit_escrow, p.share_escrow, p.release_escrow, p.fee_escrow, p.site.record().0,
            p.site.key, slot_key(p.site.offer), self.share_mint(p)].map(|k| self.data(k)).to_vec()
    }
    /// The full curve of `site` graduates under the reservation `number`; the coin's reference and price account exist.
    fn starts(&mut self, site: Site, number: u64) -> Pool {
        self.pass(61);
        self.round_at(&site, 5_000_000);
        self.publish(&site);
        let reserve = self.ix_reserve(&site, number);
        self.must(&[reserve], &[]);
        self.pass(1);
        let g = self.graduation_of(site, number);
        self.must(&g.ixs(), &[]);
        g.pool
    }
}

#[test]
fn two_offers_of_a_coin_go_all_the_way_side_by_side() {
    let mut world = World::with_head(&[]);
    let (a, b) = (first(), second());
    assert!(a.mint == b.mint && a.epoch == b.epoch);
    for (one, other) in [(a.key, b.key), (a.offer, b.offer), (slot_key(a.offer), slot_key(b.offer)), (a.record().0, b.record().0),
        (a.pool_under(wrapper()).0, b.pool_under(wrapper()).0)] {
        assert_ne!(one, other);
    }
    world.modelled(|w| step_open_at(w, &a));
    let alone = world.curve_side(&a);
    world.modelled(|w| step_open_at(w, &b));
    assert_eq!(world.curve_side(&a), alone, "the second opening leaves the first curve alone");
    for (site, terms) in [(&a, OFFER), (&b, LARGER)] {
        let c = world.curve(site);
        assert_eq!((c.key(crv::MINT), c.u(crv::TARGET), c.u(crv::FEE_BPS), c.u(crv::TRADING_FEE), c.key(crv::OFFER)),
            (site.mint, terms.target, terms.curve_fee.into(), terms.trading_fee.into(), terms.id(site.mint)));
        // The coin stands where a listing of a coin's curves filters.
        assert_eq!(key_at(&c.0, 16), site.mint);
    }

    // Purchase and sale on each, at each curve's own fee, with the other untouched.
    for (site, other) in [(a, b), (b, a)] {
        let still = world.curve_side(&other);
        world.modelled(|w| step_buy(w, &site, "alice", 10_000_000));
        world.modelled(|w| step_buy(w, &site, "bob", 7_000_001));
        let half = world.tokens(shares_of("alice", site.shares(0))) / 2;
        world.modelled(|w| step_sell(w, &site, "alice", half, false));
        assert_eq!(world.curve_side(&other), still);
    }
    // The shares of one curve are not those of the other.
    let mut crossed = ix_sell(&world, &a, "alice", 1_000, false);
    crossed.accounts[2] = w(b.shares(0));
    crossed.accounts[3] = w(shares_of("alice", b.shares(0)));
    world.refused_untouched("shares of the other offer", &[crossed], &[&wallet("alice")], Expect::Code("Curve", 1168));

    // Both start. The coin has one reference and one price for its unit.
    world.round_at(&a, 5_000_000);
    for site in [&a, &b] {
        world.modelled(|w| step_buy(w, site, "carol", 2 * site.terms.target));
        assert_eq!(world.curve(site).phase(), FROZEN);
    }
    let waiting = world.curve_side(&b);
    let p = world.starts(a, 0);
    assert_eq!(world.curve_side(&b), waiting, "the first start leaves the second curve alone");
    let started = world.pool_side(&p);
    let q = world.starts(b, 0);
    assert_eq!(world.pool_side(&p), started, "the second start leaves the first market alone");
    for (pool, site) in [(&p, &a), (&q, &b)] {
        assert_eq!((pool.key, key_at(&world.data(pool.key), 48)), (site.pool_under(wrapper()).0, site.key));
        assert_eq!(world.curve(site).phase(), GRADUATED);
        let paid = world.curve(site).u(crv::CAPITAL_PAID);
        assert!(paid > site.terms.target, "the holders' part of the fees joins the reserve");
        assert_eq!((world.capital(pool), world.curve(site).u(crv::BUFFER_PAID)), (paid, site.terms.target * 80 / 10_000));
        assert_eq!(world.curve(site).key(crv::POOL), pool.key);
    }
    // The market's margins are those of the leverage in its offer: 3 and 2.
    for (pool, margins) in [(&p, (3_334, 1_667)), (&q, (5_000, 2_500))] {
        let market = world.data(pool.market);
        assert_eq!((u64_at(&market, 208), u64_at(&market, 216)), margins);
    }

    // Trades and redemptions, each in its own market.
    for (pool, other, trader) in [(p, q, "tom"), (q, p, "erin")] {
        world.trader(trader, 200 * USDC);
        let still = world.pool_side(&other);
        let quantity = world.capacity(&pool) / 8;
        world.trade(&pool, trader, true, false, quantity);
        assert!(world.position(&pool, portfolio_of(trader)).is_some() && world.position(&other, portfolio_of(trader)).is_none());
        world.trade(&pool, trader, false, true, quantity);
        let before = world.tokens(quote_of("carol"));
        world.leaves(&pool, "carol", 0);
        assert!(world.tokens(quote_of("carol")) > before && world.held(&pool, "carol") == 0);
        let now = world.pool_side(&other);
        assert_eq!(now, still, "the other market is not written");
    }
    // The Register does not take one offer's pool for the other's.
    let mut crossed = world.ix_mark_emptied(&p);
    crossed.accounts[5] = r(q.key);
    world.refused("the pool of the other offer", crossed, &[], "Register", 1272);
}

#[test]
fn a_newer_release_overtakes_one_offer_and_the_other_stays() {
    let mut world = World::with_head(&[]);
    let (a, b) = (first(), second());
    for site in [&a, &b] {
        world.modelled(|w| step_open_at(w, site));
        world.modelled(|w| step_buy(w, site, "alice", 10_000_000));
    }
    let again = Site::at(a.mint, 1);
    let opener = opener();
    // One curve collects for an offer at a time.
    let ix = ix_open(&mut world, &again);
    world.refused("the offer has its curve", ix, &[&opener], "Register", 1217);
    let release = world.head();
    world.release(wrapper());
    // The curve that gives way is the one of the same offer.
    let mut foreign = ix_open(&mut world, &again);
    foreign.accounts[12] = w(b.key);
    world.refused("the curve of the other offer as the one that gives way", foreign, &[&opener], "Register", 1217);

    let still = world.curve_side(&b);
    world.modelled(|w| step_open_at(w, &again));
    assert_eq!(world.curve_side(&b), still);
    assert_eq!([&a, &b, &again].map(|site| world.data(site.key)[crv::OVERTAKEN]), [1, 0, 0]);
    assert_eq!(key_at(&world.data(slot_key(a.offer)), 48), again.key);
    assert_eq!(key_at(&world.data(slot_key(b.offer)), 48), b.key);

    // The offer that stays goes on under the release that its money is bound to, and the overtaken curve pays its holders out.
    world.modelled(|w| step_buy(w, &b, "bob", 5_000_003));
    assert_eq!(world.curve(&b).key(crv::RELEASE), release);
    world.modelled(|w| step_buy(w, &a, "bob", 5_000_001));
    assert_eq!(world.curve(&a).key(crv::RELEASE), release);
    for owner in ["alice", "bob"] {
        let shares = world.tokens(shares_of(owner, a.shares(0)));
        world.modelled(|w| step_sell(w, &a, owner, shares, false));
    }
    let late = ix_buy(&world, &a, "bob", 5_000_000);
    world.refused_untouched("a purchase on the overtaken curve", &[late], &[&wallet("bob")], Expect::Code("Curve", 1198));
    // Its next epoch is open to it as before.
    world.modelled(|w| step_open_at(w, &Site::with(b.mint, LARGER, 1)));
    assert_eq!(world.data(b.key)[crv::OVERTAKEN], 1);
}

/// Epochs count for each offer: neither a second first curve nor a skipped epoch, whatever other offers of the coin did.
#[test]
fn epochs_count_for_each_offer() {
    let mut world = World::with_head(&[]);
    let (a, b) = (first(), second());
    let opener = opener();
    let ix = ix_open(&mut world, &Site::at(a.mint, 1));
    world.refused("an offer begins with epoch 0", ix, &[&opener], "Register", 1216);
    world.modelled(|w| step_open_at(w, &a));
    world.release(wrapper());
    let ix = ix_open(&mut world, &Site::at(a.mint, 2));
    world.refused("an epoch is not skipped", ix, &[&opener], "Register", 1217);
    let ix = ix_open(&mut world, &Site::with(b.mint, LARGER, 1));
    world.refused("epochs of another offer do not count", ix, &[&opener], "Register", 1216);
    world.modelled(|w| step_open_at(w, &b));
    // A third offer that differs by one basis point.
    world.modelled(|w| step_open_at(w, &Site::with(a.mint, OTHER_FEE, 0)));
}
