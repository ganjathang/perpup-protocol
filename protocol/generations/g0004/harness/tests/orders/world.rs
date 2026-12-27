// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The state every run starts from.

const HOLDERS: [&str; 3] = ["alice", "bob", "carol"];
const TRADERS: [&str; 3] = ["tom", "sue", "vera"];
/// What each trader puts in. Tom's is just above the margin of his position.
const PAID_IN: [u64; 3] = [12 * USDC, 100 * USDC, 100 * USDC];
/// The number of every request and lot of the runs.
const NONCE: u32 = 1;
const LOT: u32 = 7;
/// The mark at graduation and the one the pool's market falls to.
const ENTRY: u64 = 50_000_000;
const FALLEN: u64 = 30_000_000;
/// The kind of a request that asks for collateral back, and Core's sides of a position.
const REDEMPTION: u8 = 1;
const LONG: u8 = 1;
const SHORT: u8 = 2;
/// Where a request records the slot it was made in.
const REQUEST_SLOT: usize = 160;
/// The age from which an owner may cancel a request, and up to which a price serves a settlement (`Policy.lean`).
const CANCEL_MIN_SLOTS: u64 = 286;
const SETTLE_MAX_AGE_SLOTS: u64 = 286;
/// Core's booked gains that losers have paid, and the state byte of a token account that is frozen or not.
const REALIZED: usize = 360;
const STATE: usize = 108;
const THAWED: u8 = 1;
const FROZEN_STATE: u8 = 2;
/// Core's scale of a position.
const POS: u64 = 1_000_000;
/// The matcher's depth, half-spread and slope in its account (`client/matcher.mjs`), and its divisor of the money.
const DEPTH_AT: usize = 184;
const HALF_SPREAD_AT: usize = 192;
const SKEW_AT: usize = 200;
const INVENTORY_DEN: u64 = 15;
/// Where Core stores the margin of one position.
const LEG_IM: usize = 80;

#[derive(Clone)]
struct Start { world: World, p: Pool, other: Pool }

/// Tom (long), Sue (short) and Vera (long, and long in a second market) trade against the pool. Alice has asked for all
/// her shares and part of them is locked. The pool's market then falls: Tom owes more than the margin of his position
/// and than all he has, and nobody has refreshed him, so that Sue's and the pool's gains are booked and not paid. Bob
/// has asked for all his shares after the last price. Carol holds her shares and has asked for nothing.
fn start() -> Start {
    let (mut world, p, other) = two_markets();
    for (user, amount) in TRADERS.into_iter().zip(PAID_IN) { world.trader(user, amount); }
    world.priced_round(&p);
    world.priced_round(&other);
    let largest = world.capacity(&p);
    world.trade(&p, "tom", true, false, largest);
    world.trade(&p, "sue", false, false, largest / 4);
    world.trade(&p, "vera", true, false, largest / 8);
    let second = world.capacity(&other) / 8;
    also_long(&mut world, &p, &other, "vera", second);
    let all = redemption("alice", world.held(&p, "alice"));
    let request = world.requests_redemption(&p, &all);
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    world.executes(&p, request);
    world.mark_to(&p, FALLEN);
    world.priced_round(&p);
    world.priced_round(&other);
    world.refresh(&p, p.portfolio);
    world.refresh(&p, portfolio_of("sue"));
    let all = redemption("bob", world.held(&p, "bob"));
    world.requests_redemption(&p, &all);

    assert!(world.position(&p, p.portfolio).is_some_and(|l| l.side != 0 && l.profit > 0), "an open position of the pool");
    assert!(world.u(p.key, pol::LOCKED) > 0 && world.u(p.lot(at("alice"), LOT), 96) > 0, "locked shares");
    assert!(world.held(&p, "carol") > 0 && world.held(&p, "alice") == 0, "free shares");
    let request = p.request(at("bob"), NONCE);
    let asked = world.u(request, 144);
    assert_eq!(world.data(request)[req::KIND], REDEMPTION, "a pending redemption");
    assert!(asked > 0 && world.tokens(p.share_escrow) == asked && world.held(&p, "bob") == 0, "its shares are in escrow");
    let tom = portfolio_of("tom");
    let leg = world.position(&p, tom).unwrap();
    let loss = part(leg.raw, ENTRY - FALLEN, POS);
    let margin = world.u(tom, pfl::LEGS + usize::from(leg.place) * pfl::LEG + LEG_IM);
    assert!(loss > margin, "a loss above the position's margin: {loss} and {margin}");
    assert!(loss > world.u(tom, pfl::CAPITAL) + world.u(tom, pfl::LOCKED), "and above all he has");
    let exposed = |m: &Pool, k: Address, side: u8| world.position(m, k).is_some_and(|l| l.side == side && l.raw > 0);
    assert!(exposed(&p, tom, LONG) && exposed(&p, portfolio_of("sue"), SHORT), "traders on both sides");
    assert!(exposed(&p, portfolio_of("vera"), LONG) && exposed(&other, portfolio_of("vera"), LONG), "two markets");
    assert!(exposed(&p, p.portfolio, SHORT), "a pool with an open position");
    assert!(world.position(&p, portfolio_of("sue")).is_some_and(|l| l.profit > 0), "an unpaid gain");
    Start { world, p, other }
}
