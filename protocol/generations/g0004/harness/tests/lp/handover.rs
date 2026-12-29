// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Two accounts cross and one hands its side to the pool: the most that a pool is made to take over, at
// several prices, and what a depositor can still take out afterwards.

/// The lowest price a graduation takes, so that the FEED's band leaves nearly tenfold above it.
const GRADUATION: u64 = 10_000_000;

impl World {
    /// Core Trade (11): `buyer` takes `quantity` from `seller` at the mark.
    fn ix_pair(&self, p: &Pool, buyer: &str, seller: &str, quantity: u64) -> Instruction {
        core_ix([&[11, 0, 0][..], &quantity.to_le_bytes(), &0u64.to_le_bytes()].concat(),
            vec![r(dex()), w(portfolio_of(buyer)), w(portfolio_of(seller)), rs(at(buyer)), rs(at(seller)), w(p.market)])
    }
    /// The largest quantity of at most `wanted` that Core's ceiling lets `buyer` and `seller` cross.
    fn crossed(&mut self, p: &Pool, buyer: &str, seller: &str, wanted: u64) -> u64 {
        for user in [buyer, seller] { self.trader(user, 100_000 * USDC); }
        let mut quantity = wanted;
        loop {
            let ix = self.ix_pair(p, buyer, seller, quantity);
            if send(&mut self.clone(), &[&wallet(buyer), &wallet(seller)], &[ix.clone()]).accepted {
                self.must(&[ix], &[&wallet(buyer), &wallet(seller)]);
                return quantity;
            }
            quantity = quantity / 20 * 19;
            assert_ne!(quantity, 0, "the two cannot cross anything");
        }
    }
    /// As `graduated`, at `GRADUATION`: the FEED moves there in steps.
    fn graduated_low() -> (Self, Pool) {
        let mut world = Self::ready_with(&[]);
        let mut shown = 50_000_000;
        // A new round and its publication, a minute after the last.
        let show = |world: &mut Self, price: u64| {
            world.pass(61);
            world.round_at(&site_a(), price / 10);
            world.publish(&site_a());
        };
        while shown > GRADUATION {
            shown = (shown * 5 / 6 / 10 * 10).max(GRADUATION);
            show(&mut world, shown);
        }
        world.must(&[world.ix_reserve(&site_a(), 7)], &[]);
        world.pass(1);
        show(&mut world, GRADUATION);
        let g = world.graduation();
        world.must(&g.ixs(), &[]);
        let pool = g.pool;
        (world, pool)
    }
    /// Rounds until the mark is `price`, a sixth at a time.
    fn moves_to(&mut self, p: &Pool, price: u64) {
        while self.mark(p) != price {
            let mark = self.mark(p);
            self.mark_to(p, price.clamp(mark - mark / 6, mark + mark / 6) / 10 * 10);
        }
    }
    /// A pool at `price` with no position, then `ann` hands it as much as she can of two capacities at
    /// graduation. Returns what she asked for and what the pool's capacity was.
    fn handed_over(price: u64) -> (Self, Pool, u64, u64) {
        let (mut world, p) = Self::graduated_low();
        world.moves_to(&p, price);
        let capacity = u64::try_from(u128::from(world.capital(&p)) * 1_000_000 / (15 * u128::from(world.mark(&p)))).unwrap();
        let asked = world.crossed(&p, "ann", "ben", 2 * world.capacity(&p));
        world.trade(&p, "ann", false, true, asked);
        (world, p, asked, capacity)
    }
    fn pool_holds(&self, p: &Pool) -> u64 { self.position(p, p.portfolio).map_or(0, |l| l.raw) }
    /// An ordinary redemption of all of alice's shares gives her money at once.
    #[track_caller]
    fn pays_a_redemption(&mut self, p: &Pool) {
        self.refresh(p, p.portfolio);
        let request = self.requests_redemption(p, &redemption("alice", self.held(p, "alice")));
        let before = self.tokens(quote_of("alice"));
        self.priced_round(p);
        self.executes(p, request);
        assert!(self.tokens(quote_of("alice")) > before, "nothing was free to pay");
    }
    /// The same request with no money free: it pays nothing, and the shares are the owner's again.
    #[track_caller]
    fn gets_its_shares_back(&mut self, p: &Pool) {
        self.refresh(p, p.portfolio);
        let shares = self.held(p, "alice");
        let request = self.requests_redemption(p, &redemption("alice", shares));
        let before = self.tokens(quote_of("alice"));
        self.priced_round(p);
        self.executes(p, request);
        assert_eq!((self.tokens(quote_of("alice")), self.tokens(p.share_escrow), self.held(p, "alice")), (before, 0, shares));
    }
}

/// The room of a close is `maxOi`, the market's ceiling: after a rise as after a fall the pool takes the whole handover.
/// A redemption is paid from what the position leaves free; after a large rise that is nothing, and the shares go back.
#[test]
fn a_handover_is_taken_whole_and_a_redemption_gets_its_shares_back_without_free_money() {
    // 99_990_000 is the top of the FEED's band.
    for (price, pays) in [(GRADUATION, true), (2 * GRADUATION, true), (9 * GRADUATION / 2, false), (15 * GRADUATION / 2, false), (99_990_000, false)] {
        let (mut world, p, asked, capacity) = World::handed_over(price);
        println!("price {price}: asked {asked}, capacity {capacity}, taken {}", world.pool_holds(&p));
        assert_eq!(world.pool_holds(&p), asked, "price {price}");
        if pays { world.pays_a_redemption(&p); } else { world.gets_its_shares_back(&p); }
    }
}

/// A position that stands far above the pool's capacity after a rise still grows with a close, up to the ceiling, and can
/// be reduced.
#[test]
fn above_the_capacity_a_close_is_taken_and_a_reducing_fill_works() {
    let (mut world, p, ..) = World::handed_over(GRADUATION);
    let held = world.pool_holds(&p);
    world.moves_to(&p, 4 * GRADUATION);
    let small = world.crossed(&p, "cat", "dan", world.capacity(&p) / 100);
    for user in ["cat", "ben"] { world.refresh(&p, portfolio_of(user)); }
    world.refresh(&p, p.portfolio);
    world.mark_checked(&p);
    let more = world.ix_trade(&p, "cat", false, true, small);
    let out = send(&mut world.clone(), &[&wallet("cat")], &[compute_limit(1_400_000), more]);
    assert!(out.accepted, "{}", out.error);
    world.trade(&p, "cat", false, true, small);
    assert_eq!(world.pool_holds(&p), held + small);
    let held = held + small;
    world.trade(&p, "ben", true, true, held / 2);
    assert_eq!(world.pool_holds(&p), held - held / 2);
}

/// After a price fall the capacity is larger than at graduation, and `maxOi` binds a close.
#[test]
fn after_a_fall_a_handover_ends_at_max_oi() {
    let (mut world, p) = World::graduated();
    world.moves_to(&p, 25_000_000);
    let asked = world.crossed(&p, "ann", "ben", 4 * world.capacity(&p));
    world.trade(&p, "ann", false, true, asked);
    assert_eq!(world.pool_holds(&p), asked.min(2 * world.capacity(&p)));
    world.pays_a_redemption(&p);
}
