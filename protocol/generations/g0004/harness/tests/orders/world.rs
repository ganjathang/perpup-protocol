// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The state every run starts from.

const HOLDERS: [&str; 3] = ["alice", "bob", "carol"];
const TRADERS: [&str; 3] = ["tom", "sue", "vera"];
/// The value of the first pool's largest opening, to a few cents: a fifteenth of the reserve in its capital.
const FIRST_FILL: u64 = TARGET / 15;
/// What each trader puts in. Tom's is just above the margin of his position.
const PAID_IN: [u64; 3] = [12 * USDC + more_fee(FIRST_FILL), 100 * USDC, 100 * USDC];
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
/// Where Core stores the margin of one position.
const LEG_IM: usize = 80;

/// The net amounts of the purchases of each curve (`World::fill`), and the depth risk of a graduation at twice `DEPTH`.
const PURCHASES: [u64; 3] = [10_000_000, 5_000_003, 2 * TARGET];
const DEPTH_RISK: u64 = 2 * DEPTH / 100 * 15;

/// The state in the accounts, and the books of the same steps.
#[derive(Clone)]
struct Start { world: World, p: Pool, other: Pool, books: Books }

/// The places of a participant in the books.
fn holder(user: &str) -> usize { HOLDERS.iter().position(|u| *u == user).expect("a holder") }
fn trader(user: &str) -> usize { TRADERS.iter().position(|u| *u == user).expect("a trader") }

/// The steps of `start` in the books, at a trading fee of `bps`.
fn books_at_start(bps: u64) -> Books {
    let mut books = Books::graduated(TARGET, ENTRY, DEPTH_RISK, bps, PURCHASES, PAID_IN);
    let [tom, sue, vera] = [0, 1, 2];
    let pool = books::TRADERS;
    let largest = books.markets[0].line.base;
    for (who, buys, quantity) in [(tom, true, largest), (sue, false, largest / 4), (vera, true, largest / 8)] {
        books.refresh(pool);
        books.trade(who, 0, buys, quantity);
    }
    books.refresh(vera);
    books.trade(vera, 1, true, largest / 8);
    books.ask(holder("alice"));
    books.execute(holder("alice"), false);
    books.moves_to(0, FALLEN);
    books.refresh(pool);
    books.refresh(sue);
    books.ask(holder("bob"));
    // What was paid before the start is no part of a run.
    for h in &mut books.holders { h.paid = 0; }
    books.forgone.clear();
    books
}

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
    let books = books_at_start(TRADING_FEE_BPS);
    same_books(&world, &[p, other], &world, &books);
    Start { world, p, other, books }
}

/// The accounts say what the books say: every portfolio and position, both markets, the pool's shares, lots and escrows.
#[track_caller]
fn same_books(start: &World, pools: &[Pool; 2], world: &World, books: &Books) {
    let portfolios: Vec<(&str, Address)> = TRADERS.into_iter().map(|u| (u, portfolio_of(u))).chain([("pool A", pools[0].portfolio), ("pool B", pools[1].portfolio)]).collect();
    for ((name, k), purse) in portfolios.into_iter().zip(&books.purses) {
        assert_eq!((world.u(k, pfl::CAPITAL), world.u(k, pfl::LOCKED)), (purse.free, purse.locked()), "money of {name}");
        for (m, leg) in pools.iter().zip(&purse.legs) {
            let found = world.position(m, k).map_or([0; 5], |l| {
                let at = pfl::LEGS + usize::from(l.place) * pfl::LEG;
                [l.raw, l.profit, world.u(k, at + 72), world.u(k, at + LEG_IM), world.u(k, at + 88)]
            });
            assert_eq!(found, [leg.units, leg.unpaid, leg.mm, leg.im, leg.lock], "a position of {name}");
            if leg.units > 0 { assert_eq!(usize::from(world.position(m, k).unwrap().side) - 1, leg.side, "the side of {name}"); }
        }
    }
    for (p, (m, treasury)) in pools.iter().zip(books.markets.iter().zip(books.treasury)) {
        let at = |o| world.u(p.market, o);
        assert_eq!([at(mkt::MARK), at(REALIZED), at(mkt::TOTAL_PROFIT), at(mkt::BUFFER), at(mkt::REWARD), at(mkt::INSURANCE)],
            [m.mark, m.cash, m.owed, m.buffer, m.rewards, 0], "a market's money");
        assert_eq!([at(OI_LONG), at(OI_LONG + 8), at(RAW_LONG), at(RAW_LONG + 8)], [m.contracts[0], m.contracts[1], m.units[0], m.units[1]], "a market's sides");
        assert_eq!((world.u(p.key, pol::FEE_CARRY), world.tokens(p.fee_escrow)), (m.carry, treasury), "a pool's fees");
        let line = PriceLine::read(&world.data(p.matcher));
        assert_eq!([line.depth, line.half_spread, line.skew, line.slope, line.max_oi, line.base],
            [m.line.depth, m.line.half_spread, m.line.skew, m.line.slope, m.line.max_oi, m.line.base], "the matcher's settings");
    }
    let p = &pools[0];
    for (user, h) in HOLDERS.into_iter().zip(&books.holders) { assert_eq!(world.held(p, user), h.free, "the shares of {user}"); }
    let gained = |k| world.tokens(k) - start.tokens(k);
    assert_eq!(world.tokens(p.release_escrow), books.holders.iter().map(|h| h.settled).sum::<u64>(), "settled lots");
    assert_eq!(world.tokens(p.deposit_escrow), books.holders.iter().map(|h| h.owed).sum::<u64>(), "payouts that are owed");
    assert_eq!(world.u(p.key, pol::LOCKED), books.holders.iter().map(|h| h.locked).sum::<u64>(), "locked shares");
    assert_eq!(world.tokens(vault()), books.vault(), "the vault");
    if !std::ptr::eq(start, world) {
        for (user, paid) in HOLDERS.into_iter().zip(books.holders.map(|h| h.paid)).chain(TRADERS.into_iter().zip(books.withdrawn)) {
            assert_eq!(gained(quote_of(user)), paid, "what {user} was paid");
        }
        assert_eq!(gained(treasury()), books.treasury_paid, "what the treasury was paid");
    }
}
