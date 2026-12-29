// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Shares are priced at the worse of mark and look. The mark follows the source in small steps; while the pool holds a
// position and the price comes from looks, a deposit also pays for what the position gains up to the look, and a
// redemption is paid less by what it loses up to it. How many shares may end stays counted at the mark. The looks are
// written here, so that every case is exact; `exits/shares.rs` has the same through swaps and the price program.

const ERR_LOOK: u32 = 1474;
const MARK: u64 = 50_000_000;

impl World {
    /// The request as the program ends it now, by anybody and else by its holder: cash and shares that arrive.
    fn ends(&mut self, p: &Pool, user: &'static str, request: Address) -> (u64, u64) {
        let before = (self.tokens(quote_of(user)), self.held(p, user));
        self.executes(p, request);
        assert!(!self.exists(request));
        (self.tokens(quote_of(user)) - before.0, self.held(p, user) - before.1)
    }
    /// The pool gets an unpaid gain that the market cannot pay yet, as a refresh leaves it.
    fn owes_the_pool(&mut self, p: &Pool, gain: u64) {
        let l = self.position(p, p.portfolio).unwrap();
        self.patch_u64(p.portfolio, pfl::LEGS + usize::from(l.place) * pfl::LEG + 64, gain);
        let debt = self.u(p.market, mkt::TOTAL_PROFIT) + gain;
        self.patch_u64(p.market, mkt::TOTAL_PROFIT, debt + 1_000_000 * USDC);
    }
    /// Nobody but the holder ends the request now, and the holder gets everything back.
    #[track_caller]
    fn waits(&self, p: &Pool, user: &'static str, request: Address, asset: (u64, u64)) {
        self.refused("cannot be filled", self.ix_execute(p, request), &[], "Wrapper", ERR_NOT_FREE);
        let mut own = self.clone();
        let before = (own.capital(p), own.total(p));
        assert_eq!(own.ends(p, user, request), asset);
        assert_eq!((own.capital(p), own.total(p)), before);
    }
    /// Carol's request for `shares` and Alice's deposit of `amount`, both executable at the mark, with a look at `look`.
    fn two_requests(&mut self, p: &Pool, shares: u64, amount: u64) -> (Address, Address) {
        let leave = self.requests_redemption(p, &redemption("carol", shares));
        let join = self.requests_deposit(p, &deposit("alice", amount));
        self.priced_round(p);
        (leave, join)
    }
    /// The same world with the pool's position closed by hand of its trader.
    fn without_position(&self, p: &Pool) -> World {
        let mut flat = self.clone();
        flat.closes(p);
        assert!(flat.position(p, p.portfolio).is_none_or(|l| l.side == 0));
        flat
    }
}

/// For a long and a short pool and a look on either side of the mark: who asks pays the worse of the two, to the atom, and
/// on the side that is no better than the mark nothing changes.
#[test]
fn shares_are_priced_at_the_worse_of_mark_and_look() {
    for long in [true, false] {
        let (mut world, p) = World::positioned_on(long, MARK);
        let (shares, amount) = (world.held(&p, "carol") / 4, 100 * USDC);
        let (leave, join) = world.two_requests(&p, shares, amount);
        let at = |look: u64| {
            let mut leaving = world.clone();
            leaving.looks_at(&p, look);
            let mut joining = leaving.clone();
            let (m, total) = (leaving.expected_money(&p).unwrap(), leaving.total(&p));
            let told = redeemed(m, total, shares);
            let client = |request| leaving.asked(&p, Some(request), serde_json::json!({}))["outcome"].clone();
            let (leaves, joins) = (client(leave), client(join));
            assert_eq!((number(&leaves["pay"]), number(&leaves["kept"])), told, "the client: long {long}, look {look}");
            assert_eq!(leaving.ends(&p, "carol", leave), told, "long {long}, look {look}");
            let (minted, cost, loss) = joining.figure(&p, amount);
            assert_eq!(["minted", "cost", "loss"].map(|name| number(&joins[name])), [minted, cost, loss], "the client: long {long}, look {look}");
            assert_eq!(joining.ends(&p, "alice", join), (amount - cost, minted), "long {long}, look {look}");
            // Nobody who stays is worse off at the look or at the mark.
            for after in [&leaving, &joining] {
                let (now, left) = (after.money(&p), after.total(&p));
                for (before, behind) in [(m.equity(), now.equity()), (m.worth(), now.worth())] {
                    assert!(u128::from(behind) * u128::from(total) >= u128::from(before) * u128::from(left), "long {long}, look {look}");
                }
            }
            (told, (minted, cost))
        };
        let level = at(MARK);
        let (rises, falls) = (at(MARK + MARK / 10), at(MARK - MARK / 10));
        let (gains, loses) = if long { (rises, falls) } else { (falls, rises) };
        assert_eq!(gains.0, level.0, "a gain up to the look is not paid out");
        assert_eq!(loses.1, level.1, "a loss up to the look makes no share cheaper");
        assert!(gains.1 .0 < level.1 .0 && loses.0 .0 < level.0 .0 && loses.0 .1 == level.0 .1, "long {long}: {level:?} {gains:?} {loses:?}");
        // The figures by hand: the contracts times a tenth of the mark, out of the equity that the shares share.
        let m = world.expected_money(&p).unwrap();
        let moves = u64::try_from((u128::from(world.stands_for(&p, p.portfolio)) * u128::from(MARK / 10)).div_ceil(1_000_000)).unwrap();
        let gross = part(shares, m.equity() + m.profit - moves, world.total(&p));
        assert_eq!(loses.0 .0, gross - (gross * 20).div_ceil(10_000), "long {long}: {m:?} {moves}");
        println!("[measure] long {long}: {shares} shares pay {} at the mark and {} where the position loses {moves}; {amount} buys {} and {}",
            level.0 .0, loses.0 .0, level.1 .0, gains.1 .0);
    }
}

/// With the ceiling full the reserve decides how many shares end, by the mark alone; what they are paid follows the look.
#[test]
fn the_look_changes_what_is_paid_and_not_how_many_shares_end() {
    for long in [true, false] {
        let (mut world, p) = World::pool_of_a_thousand(FEES[0]);
        world.priced_round(&p);
        for _ in 0..64 {
            let quantity = world.capacity(&p).min(world.u(p.market, 248) - world.u(p.market, 320).max(world.u(p.market, 328)));
            if quantity == 0 { break; }
            let out = send(&mut world.clone(), &[&wallet("tom")], &world.clone().packet_of(&p, "tom", !long, quantity));
            if !out.accepted { break; }
            world.trade(&p, "tom", !long, false, quantity);
        }
        world.priced_round(&p);
        let mark = world.mark(&p);
        let all = world.total(&p);
        let request = world.requests_redemption(&p, &redemption("carol", all));
        world.priced_round(&p);
        let at = |look: u64| { let mut w = world.clone(); w.looks_at(&p, look); let told = w.redeems_for(&p, all); assert_eq!(w.ends(&p, "carol", request), told); (told, w) };
        let (level, _) = at(mark);
        assert!(level.0 > 0 && level.1 > 0, "the reserve holds shares back: {level:?}");
        for percent in [90, 99, 101, 110] {
            let (found, after) = at(mark / 100 * percent);
            assert_eq!(found.1, level.1, "long {long}, {percent} %: the shares that stay");
            assert_eq!(found.0 < level.0, (percent < 100) == long, "long {long}, {percent} %: {found:?} {level:?}");
            let m = after.money(&p);
            assert!(m.equity() >= m.reserve(), "{m:?}");
        }
    }
}

/// Core takes a loss from the unpaid gain before it takes it from capital, so only the rest lowers a redemption.
#[test]
fn unpaid_gains_cover_a_loss_up_to_the_look_first() {
    let (mut world, p) = World::positioned(MARK);
    let shares = world.held(&p, "carol") / 4;
    let request = world.requests_redemption(&p, &redemption("carol", shares));
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let gain = 5 * USDC;
    world.owes_the_pool(&p, gain);
    let per_contract = |loss: u64| part(loss, 1_000_000, world.stands_for(&p, p.portfolio));
    let pays = |look: u64| {
        let mut w = world.clone();
        w.looks_at(&p, look);
        let m = w.expected_money(&p).unwrap();
        assert_eq!(m.profit, gain, "{m:?}");
        let told = w.redeems_for(&p, shares);
        assert_eq!(w.ends(&p, "carol", request), told);
        (told.0, m)
    };
    let (level, m) = pays(MARK);
    let (within, inside) = pays(MARK + per_contract(gain) - 1);
    assert!(inside.moves < 0 && -inside.moves <= i128::from(gain));
    assert_eq!(within, level, "the gain covers it");
    let (beyond, outside) = pays(MARK + 2 * per_contract(gain));
    let gross = part(shares, u64::try_from(i128::from(m.equity() + gain) + outside.moves).unwrap(), world.total(&p));
    assert_eq!(beyond, gross - (gross * 20).div_ceil(10_000));
    assert!(beyond < level);
}

/// A pool that has equity at the mark and none at the look ends no share, whatever the holder accepts: the request waits,
/// and its holder can take the shares back.
#[test]
fn a_pool_without_value_at_the_look_ends_no_share() {
    let (mut world, p) = World::positioned(MARK);
    let shares = world.held(&p, "carol") / 4;
    let (leave, join) = world.two_requests(&p, shares, 10 * USDC);
    let m = world.expected_money(&p).unwrap();
    let most = MARK + part(m.equity() + m.profit, 1_000_000, world.stands_for(&p, p.portfolio));
    let mut last = world.clone();
    last.looks_at(&p, most - 1);
    let told = last.redeems_for(&p, shares);
    assert!(last.money(&p).worth() > 0 && last.ends(&p, "carol", leave) == told);
    world.looks_at(&p, most + 1);
    assert_eq!(world.money(&p).worth(), 0);
    let client = world.asked(&p, Some(leave), serde_json::json!({}))["outcome"].clone();
    assert!(client["waits"].as_bool() == Some(true) && client["returnReason"].as_str().is_some_and(|why| why.starts_with("nothing is left at the price")), "{client}");
    world.waits(&p, "carol", leave, (0, shares));
    // A joiner's loss on leaving at once is then nearly all of the cost, and the signed limit holds it.
    let (minted, cost, loss) = world.figure(&p, 10 * USDC);
    assert!(loss > cost / 10 * 5, "{loss} of {cost}");
    assert_eq!(world.ends(&p, "alice", join), (10 * USDC - cost, minted));
}

/// Only a look of the executing slot counts, and only one with a price. The next look, whoever asks for it, serves.
#[test]
fn a_position_is_valued_only_at_a_look_of_the_same_slot() {
    let (mut world, p) = World::positioned(MARK);
    let shares = world.held(&p, "carol") / 4;
    let requests = world.two_requests(&p, shares, 10 * USDC);
    let slot = world.now().0;
    for request in [requests.0, requests.1] {
        for (what, price, looked) in [("a look of the slot before", MARK, slot - 1), ("a look of a later slot", MARK, slot + 1), ("no look", MARK, 0), ("a look without a price", 0, slot)] {
            let mut w = world.clone();
            w.set_price_word(&p, 216, price);
            w.set_price_word(&p, 224, looked << 16 | 7);
            w.refused(what, w.ix_execute(&p, request), &[], "Wrapper", ERR_LOOK);
            // Not even its holder's execution uses it or gives anything back by it.
            let (user, ix) = if request == requests.0 { ("carol", w.ix_execute_by(&p, "carol", request)) } else { ("alice", w.ix_execute_by(&p, "alice", request)) };
            w.refused(what, ix, &[&wallet(user)], "Wrapper", ERR_LOOK);
            // The same request with a look of this slot.
            w.looks_at(&p, MARK);
            w.executes(&p, request);
        }
    }
    // The last look of the slot is the one that counts.
    let mut w = world.clone();
    w.looks_at(&p, MARK + MARK / 10);
    let lower = w.redeems_for(&p, shares);
    w.looks_at(&p, MARK);
    assert!(lower.0 < w.redeems_for(&p, shares).0);
    w.looks_at(&p, MARK + MARK / 10);
    assert_eq!(w.ends(&p, "carol", requests.0), lower);
}

/// Without a position nothing depends on a look: not for a pool that has closed, and not for the last holder.
#[test]
fn a_flat_pool_needs_no_look() {
    let (world, p) = World::positioned(MARK);
    let mut world = world.without_position(&p);
    world.all_to_carol(&p);
    let shares = world.total(&p);
    let (leave, join) = world.two_requests(&p, shares, 10 * USDC);
    let level = (world.redeems_for(&p, shares), world.figure(&p, 10 * USDC));
    for at in [216, 224] { world.set_price_word(&p, at, 0); }
    let mut joined = world.clone();
    let ix = joined.ix_execute(&p, join);
    joined.ok("ExecuteLpRequest", ix, &[]);
    assert_eq!(joined.held(&p, "alice"), level.1 .0);
    let (cash, capital) = (world.tokens(quote_of("carol")), world.expected_money(&p).unwrap().equity());
    let ix = world.ix_execute(&p, leave);
    world.ok("ExecuteLpRequest", ix, &[]);
    assert_eq!((world.tokens(quote_of("carol")) - cash, world.total(&p)), (level.0 .0, 0));
    assert_eq!(level.0, (capital, 0), "the last holder takes everything and pays no fee");
}

/// A Pyth price has no looks: its pool is priced at the mark alone.
#[test]
fn a_pyth_price_is_the_only_price_of_its_shares() {
    let (mut world, p) = World::positioned(MARK);
    let shares = world.held(&p, "carol") / 4;
    let (leave, join) = world.two_requests(&p, shares, 10 * USDC);
    let level = world.redeems_for(&p, shares);
    let (minted, cost, _) = world.figure(&p, 10 * USDC);
    world.set_price_word(&p, 8, 2 | 6 << 16 | 1 << 24);
    for at in [216, 224] { world.set_price_word(&p, at, 0); }
    assert_eq!(world.clone().ends(&p, "carol", leave), level);
    assert_eq!(world.ends(&p, "alice", join), (10 * USDC - cost, minted));
}

/// Everything that needs no price goes on without a look: taking a request back, what a market that ends pays, and the
/// return of a request that nobody priced in time.
#[test]
fn no_way_out_without_a_price_asks_for_a_look() {
    let (mut world, p) = World::positioned(MARK);
    let held = world.held(&p, "carol");
    let (leave, join) = world.two_requests(&p, held / 4, 10 * USDC);
    let (cash, start) = (world.tokens(quote_of("alice")), world.clone());
    let forget = |w: &mut World| for at in [216, 224] { w.set_price_word(&p, at, 0); };
    // Past the pricing window anybody gives both back.
    let mut late = start.clone();
    late.pass(generation_4_harness::seconds_of(1_500) + 1);
    forget(&mut late);
    for request in [leave, join] { let ix = late.ix_execute(&p, request); late.ok("ExecuteLpRequest", ix, &[]); }
    assert_eq!((late.held(&p, "carol"), late.tokens(quote_of("alice"))), (held, cash + 10 * USDC));
    // So does a market that winds down, and a resolved one pays without a price.
    let mut ended = start.clone();
    ended.wind_down(&p);
    forget(&mut ended);
    for request in [leave, join] { let ix = ended.ix_execute(&p, request); ended.ok("ExecuteLpRequest", ix, &[]); }
    ended.resolve(&p, &["tom"]);
    ended.claim(&p, portfolio_of("tom"));
    let ix = ended.ix_redeem_resolved(&p, "carol", held);
    ended.ok("RedeemResolved", ix, &[&wallet("carol")]);
    assert_eq!(ended.held(&p, "carol"), 0);
    // The owner takes a request back while no price came for it.
    let mut own = start;
    let request = own.requests_redemption(&p, &Redemption { nonce: 9, ..redemption("bob", 1_000) });
    own.pass(200);
    forget(&mut own);
    let ix = own.ix_cancel(&p, at("bob"), request);
    own.ok("CancelLpRequest", ix, &[&wallet("bob")]);
}

/// The limits that were signed hold for what the look makes of the payment and of the loss on leaving at once.
#[test]
fn signed_limits_hold_at_the_worse_price() {
    for long in [true, false] {
        let (mut world, p) = World::positioned_on(long, MARK);
        let (shares, amount) = (world.held(&p, "carol") / 4, 100 * USDC);
        let worse = if long { MARK - MARK / 20 } else { MARK + MARK / 20 };
        let dearer = if long { MARK + MARK / 20 } else { MARK - MARK / 20 };
        let mut probe = world.clone();
        probe.priced_round(&p);
        probe.looks_at(&p, worse);
        let (pay, _) = probe.redeems_for(&p, shares);
        for (over, taken) in [(0, true), (1, false)] {
            let mut w = world.clone();
            let request = w.requests_redemption(&p, &Redemption { min_out: pay + over, flags: 0, ..redemption("carol", shares) });
            w.priced_round(&p);
            w.looks_at(&p, worse);
            if taken { assert_eq!(w.ends(&p, "carol", request), (pay, 0)); } else { w.waits(&p, "carol", request, (0, shares)); }
        }
        for look in [worse, dearer] {
            probe.looks_at(&p, look);
            let (minted, cost, loss) = probe.figure(&p, amount);
            for (under, taken) in [(0, true), (1, false)] {
                let mut w = world.clone();
                let request = w.requests_deposit(&p, &Deposit { max_loss: loss - under, ..deposit("alice", amount) });
                w.priced_round(&p);
                w.looks_at(&p, look);
                if taken { assert_eq!(w.ends(&p, "alice", request), (amount - cost, minted), "long {long}, look {look}"); } else { w.waits(&p, "alice", request, (amount, 0)); }
            }
        }
        // The least number of shares, at the dearer look.
        probe.looks_at(&p, dearer);
        let (minted, _, _) = probe.figure(&p, amount);
        let request = world.requests_deposit(&p, &Deposit { min_out: minted + 1, ..deposit("alice", amount) });
        world.priced_round(&p);
        world.looks_at(&p, dearer);
        world.waits(&p, "alice", request, (amount, 0));
    }
}

/// A price of the look so far away that its figure fits no word takes no deposit and ends no share.
#[test]
fn the_largest_moves_are_refused_and_not_wrapped() {
    let (mut world, p) = World::positioned_on(true, MARK);
    let shares = world.held(&p, "carol") / 4;
    let (leave, join) = world.two_requests(&p, shares, 10 * USDC);
    let level = world.redeems_for(&p, shares);
    world.looks_at(&p, MAX);
    world.waits(&p, "alice", join, (10 * USDC, 0));
    assert_eq!(world.ends(&p, "carol", leave), level, "a gain up to the look is not paid out");
}
