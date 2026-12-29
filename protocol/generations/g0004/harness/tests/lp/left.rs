// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a redemption leaves in the pool while positions are open in its market, against the compiled programs.

/// The moves after which every holder closes, as multiples of the price: from the price at which the positions were
/// opened, and the narrower set where the coin had doubled or tripled before they were.
const MOVES: [(u64, u64); 5] = [(1, 1), (2, 1), (3, 1), (1, 2), (1, 3)];
const MOVES_AFTER_A_RISE: [(u64, u64); 2] = [(1, 1), (1, 2)];

impl World {
    /// Alice holds every share; `tom` and `una` trade.
    fn two_traders() -> (Self, Pool) {
        let (mut world, p) = World::one_holder();
        world.trader("una", 1_000 * USDC);
        for user in ["tom", "una"] {
            world.seed(quote_of(user), token_bytes(quote(), at(user), WALLET_QUOTE));
            world.must(&[ix_collateral(user, portfolio_of(user), 4_000 * USDC)], &[&wallet(user)]);
        }
        (world, p)
    }
    /// Alice asks for all her shares and takes what is free.
    #[track_caller]
    fn all_of_alice_leaves(&mut self, p: &Pool, nonce: u32) {
        let all = self.held(p, "alice");
        let request = self.requests_redemption(p, &Redemption { nonce, ..redemption("alice", all) });
        self.priced_round(p);
        self.executes(p, request);
    }
    /// The open contracts of the larger side.
    fn larger_side(&self, p: &Pool) -> u64 { self.u(p.market, 320).max(self.u(p.market, 328)) }
    /// One fill against the pool, behind the check of its slot and the refreshes, or nothing where it is refused.
    fn tries(&mut self, p: &Pool, user: &str, buys: bool, only_reduces: bool, quantity: u64) -> bool {
        let mut world = self.clone();
        world.checked(p);
        for k in [p.portfolio, portfolio_of(user)] { world.refresh(p, k); }
        let trade = world.ix_trade(p, user, buys, only_reduces, quantity);
        let out = send(&mut world, &[&wallet(user)], &[compute_limit(1_400_000), trade]);
        if out.accepted { *self = world; }
        out.accepted
    }
    /// The largest fill of at most `most` that is taken, found by halving; the contracts it gave.
    fn takes_what_it_can(&mut self, p: &Pool, user: &str, buys: bool, most: u64) -> u64 {
        let before = self.stands_for(p, portfolio_of(user));
        let mut quantity = most;
        while quantity > 0 && !self.tries(p, user, buys, false, quantity) { quantity /= 2; }
        self.stands_for(p, portfolio_of(user)).abs_diff(before)
    }
    /// After each move, each of `users` alone closes all of its position. A fill takes at most what the pool offsets or
    /// what it may still add, so a close takes up to four fills in turn.
    #[track_caller]
    fn every_position_closes_whole(&self, p: &Pool, moves: &[(u64, u64)], users: &[&str], label: &str) {
        let start = self.mark(p);
        for &(up, down) in moves {
            let mut moved = self.clone();
            moved.mark_to(p, start * up / down / 10 * 10);
            for &user in users {
                let mut world = moved.clone();
                let Some(held) = world.position(p, portfolio_of(user)).filter(|l| l.side != 0) else { continue };
                let quantity = world.stands_for(p, portfolio_of(user));
                for _ in 0..4 {
                    let rest = world.stands_for(p, portfolio_of(user));
                    if rest == 0 || !world.tries(p, user, held.side == 2, true, rest) { break; }
                }
                assert!(world.stands_for(p, portfolio_of(user)) == 0,
                    "{label}, price x{up}/{down}: {user} keeps {} of {quantity}, {:?}", world.stands_for(p, portfolio_of(user)), world.money(p));
            }
        }
    }
    /// The pool keeps the reserve and at most the step of one share more.
    #[track_caller]
    fn keeps_the_reserve(&self, p: &Pool) {
        let left = self.money(p);
        assert!(left.equity() >= left.reserve() && left.equity() - left.reserve() <= 1 + left.reserve() / 100, "{left:?}");
    }
}

#[test]
fn with_nothing_open_a_redemption_takes_everything() {
    let (mut world, p) = World::two_traders();
    world.priced_round(&p);
    let paid_before = world.tokens(quote_of("alice"));
    let money = world.money(&p).equity();
    world.all_of_alice_leaves(&p, 1);
    assert_eq!((world.capital(&p), world.total(&p), world.tokens(quote_of("alice")) - paid_before), (0, 0, money));
}

#[test]
fn one_contract_open_beside_a_flat_pool_holds_back_the_part_of_the_ceiling() {
    let (mut world, p) = World::two_traders();
    world.priced_round(&p);
    // The smallest quantity that Core opens at this price.
    let smallest = (1..=1_000_000u64).map(|k| k * 100).find(|&q| world.clone().tries(&p, "tom", true, false, q)).expect("an opening");
    assert!(world.tries(&p, "tom", true, false, smallest) && world.tries(&p, "una", false, false, smallest));
    assert!(world.position(&p, p.portfolio).is_none_or(|l| l.side == 0), "the pool is flat");
    let ceiling = u128::from(world.u(p.market, 248)) * u128::from(world.mark(&p));
    let expected = u64::try_from((ceiling.div_ceil(1_000_000) * 25_000).div_ceil(10_000)).unwrap();
    assert_eq!(world.money(&p).reserve(), expected);
    world.all_of_alice_leaves(&p, 1);
    world.keeps_the_reserve(&p);
    assert!(world.held(&p, "alice") > 0 && world.capital(&p) >= expected);
    println!("[measure] smallest {smallest}: kept {} of the reserve {expected}", world.capital(&p));
}

/// The pool is flat, others hold the positions: the redemption waits for the mark that the evidence shows.
#[test]
fn a_flat_pool_is_priced_only_at_the_mark_while_others_hold_positions() {
    let (mut world, p) = World::two_traders();
    world.priced_round(&p);
    let quantity = world.capacity(&p) / 8;
    assert!(world.tries(&p, "tom", true, false, quantity) && world.tries(&p, "una", false, false, quantity));
    let request = world.requests_redemption(&p, &redemption("alice", world.held(&p, "alice")));
    world.next_round(&p, world.mark(&p) / 1_000 * 1_001);
    world.refused("the mark has not taken the price", world.ix_execute(&p, request), &[], "Wrapper", ERR_MARK);
    world.crank(&p);
    world.executes(&p, request);
    world.keeps_the_reserve(&p);
}

/// The holders of the pool leave with little open; then the pool's side is filled and both sides grow in turns.
#[test]
fn positions_filled_after_the_holders_left_close_whole() {
    let (mut world, p) = World::two_traders();
    world.priced_round(&p);
    let first = world.capacity(&p) / 200;
    assert!(world.tries(&p, "tom", true, false, first));
    world.all_of_alice_leaves(&p, 1);
    world.keeps_the_reserve(&p);
    let ceiling = world.u(p.market, 248);
    for _ in 0..40 {
        let before = world.larger_side(&p);
        world.priced_round(&p);
        let got = world.takes_what_it_can(&p, "tom", true, ceiling - before);
        let mut left = got;
        while left > 0 {
            let sold = world.takes_what_it_can(&p, "una", false, left);
            if sold == 0 { break; }
            left -= sold;
        }
        if world.larger_side(&p) <= before || left > 0 { break; }
    }
    println!("[measure] filled after: side {} of {ceiling}, {:?}", world.larger_side(&p), world.money(&p));
    assert!(world.larger_side(&p) > ceiling / 2, "the sides grew");
    world.every_position_closes_whole(&p, &MOVES, &["tom", "una"], "filled after");
}

/// Positions are opened after the holders left, with the price as it is, doubled and tripled.
#[test]
fn positions_opened_after_the_holders_left_close_whole() {
    for times in [1, 2, 3] {
        let (mut world, p) = World::two_traders();
        world.priced_round(&p);
        let first = world.capacity(&p) / 8;
        assert!(world.tries(&p, "tom", true, false, first));
        world.all_of_alice_leaves(&p, 1);
        world.mark_to(&p, times * world.mark(&p));
        world.priced_round(&p);
        let ceiling = world.u(p.market, 248);
        let more = world.takes_what_it_can(&p, "una", false, ceiling / 2);
        world.priced_round(&p);
        let again = world.takes_what_it_can(&p, "tom", true, ceiling / 2);
        println!("[measure] opened after x{times}: {more} sold, {again} bought, {:?}", world.money(&p));
        assert!(more + again > 0);
        let moves: &[(u64, u64)] = if times == 1 { &MOVES } else { &MOVES_AFTER_A_RISE };
        world.every_position_closes_whole(&p, moves, &["tom", "una"], &format!("opened after x{times}"));
    }
}

/// A figure that does not fit the program's word takes the largest one: nothing is free.
#[test]
fn at_the_largest_mark_nothing_is_free_while_anything_is_open() {
    const LARGEST_MARK: u64 = 1_000_000_000_000;
    const LARGEST_SIDE: u64 = 10_000_000_000_000;
    for (side, ceiling) in [(LARGEST_SIDE, 1), (1, LARGEST_SIDE), (LARGEST_SIDE, LARGEST_SIDE)] {
        let (mut world, p) = World::two_traders();
        let all = world.held(&p, "alice");
        let request = world.requests_redemption(&p, &redemption("alice", all));
        world.priced_round(&p);
        world.patch_u64(p.market, mkt::MARK, LARGEST_MARK);
        world.patch_u64(p.price(), 73, LARGEST_MARK);
        world.patch_u64(p.market, 320, side);
        world.patch_u64(p.market, 248, ceiling);
        assert_eq!(world.money(&p).available(), 0);
        let (cash, money) = (world.tokens(quote_of("alice")), world.capital(&p));
        world.executes(&p, request);
        assert_eq!((world.tokens(quote_of("alice")), world.capital(&p), world.held(&p, "alice")), (cash, money, all), "{side} {ceiling}");
    }
}

/// The reserve of the pool's own position takes the largest word where its multiple does not fit. It alone counts beside
/// a part for the open sides that is smaller, so the state is written into the accounts: a position of the largest sizes
/// beside one open contract per side, and money to cover its margin.
#[test]
fn the_reserve_of_the_own_position_does_not_shrink_at_the_largest_values() {
    const FIRST_VALUE_TOO_LARGE: u64 = 5_539_562_784_898;
    const MONEY: u64 = 10_000_000_000_000_000_000;
    let (mut world, p) = World::graduated();
    world.trader("dana", 1_000 * USDC);
    world.priced_round(&p);
    world.trade(&p, "dana", true, false, world.capacity(&p) / 10);
    let request = world.requests_redemption(&p, &Redemption { flags: ACCEPT_ZERO | TAKE_FREE, ..redemption("carol", world.held(&p, "carol")) });
    world.priced_round(&p);
    let held = world.position(&p, p.portfolio).expect("a position");
    let (leg, side) = (pfl::LEGS + usize::from(held.place) * pfl::LEG, 8 * usize::from(held.side - 1));
    world.patch_u64(p.market, mkt::MARK, 1_000_000_000_000);
    world.patch_u64(p.price(), 73, 1_000_000_000_000);
    for at in [320, 328] { world.patch_u64(p.market, at, 1); }
    for at in [248, 256, mkt::REWARD, 336, 344] { world.patch_u64(p.market, at, 0); }
    let k = world.u(p.market, 304 + side);
    for (at, value) in [(48, FIRST_VALUE_TOO_LARGE), (56, k), (64, 0), (72, 0), (80, 0), (88, 0)] { world.patch_u64(p.portfolio, leg + at, value); }
    world.patch_u64(p.portfolio, pfl::CAPITAL, MONEY);
    for at in [pfl::LOCKED, pfl::IM] { world.patch_u64(p.portfolio, at, 0); }
    world.patch_u64(vault(), 64, MONEY);
    // At the first value whose multiple does not fit, and well above it: nothing is free, so nothing is withdrawn.
    for raw in [FIRST_VALUE_TOO_LARGE, 6_000_000_000_000] {
        let mut sized = world.clone();
        sized.patch_u64(p.portfolio, leg + 48, raw);
        let ix = sized.ix_execute(&p, request);
        sized.refused("nothing is free", ix, &[], "Wrapper", ERR_NOT_FREE);
    }
}
