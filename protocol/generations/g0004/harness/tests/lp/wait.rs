// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How long locked shares wait while a trader keeps the position and prices keep coming, and the four things
// that end the wait: the trader closes, somebody takes the pool's side, a deposit, or nobody updates the price.

/// The settlement attempts of the wait, one after each stretch of nearly the wind-down age.
const ATTEMPTS: u64 = 24;
const STRETCH_SLOTS: u64 = 8_900;
const LOCKERS: [&str; 3] = ["alice", "bob", "carol"];

impl World {
    /// Tom is long one largest opening and keeps `kept` of it; every holder has asked for every share.
    /// What could not be paid is locked, each holder's part in their lot 7.
    fn locked_behind(kept: Option<u64>) -> (Self, Pool) {
        let (mut world, p) = Self::positioned(50_000_000);
        for user in LOCKERS {
            let request = world.requests_redemption(&p, &redemption(user, world.held(&p, user)));
            world.priced_round(&p);
            world.refresh(&p, p.portfolio);
            world.executes(&p, request);
        }
        assert!(world.u(p.key, pol::LOCKED) > 0, "nothing is locked");
        if let Some(units) = kept {
            let raw = world.position(&p, portfolio_of("tom")).unwrap().raw;
            world.priced_round(&p);
            world.trade(&p, "tom", false, true, raw - units);
            assert_eq!(world.position(&p, p.portfolio).unwrap().raw, units);
        }
        (world, p)
    }
    /// Rounds keep coming and somebody tries to settle after each: refused every time.
    fn waits(&mut self, p: &Pool) {
        let early = core_ix(vec![14], vec![w(p.market)]);
        self.refused("a wind-down of a market with prices", early, &[], "Core", 105);
        let (locked, from) = (self.u(p.key, pol::LOCKED), self.now().0);
        for _ in 0..ATTEMPTS {
            self.pass(STRETCH_SLOTS as i64 * 2 / 5);
            self.priced_round(p);
            self.refresh(p, p.portfolio);
            self.refused("SettleLocked while the position is open", self.ix_settle_locked(p), &[&opener()], "Wrapper", ERR_ILLIQUID);
        }
        assert_eq!((self.u(p.key, pol::LOCKED), self.u(p.key, pol::EPOCH)), (locked, 0));
        assert!(self.now().0 - from >= ATTEMPTS * STRETCH_SLOTS, "{} slots", self.now().0 - from);
    }
    /// The settlement pays the cohort its part of the pool to the atom, and the lots take all of it.
    fn settles_the_cohort(&mut self, p: &Pool) -> u64 {
        self.must(&[self.ix_settle_fees(p)], &[]);
        let (locked, total, equity) = (self.u(p.key, pol::LOCKED), self.total(p), self.money(p).equity());
        let expected = part(locked, equity, total);
        let release = self.tokens(p.release_escrow);
        let ix = self.ix_settle_locked(p);
        self.ok("SettleLocked", ix, &[&opener()]);
        assert_eq!(self.tokens(p.release_escrow) - release, expected);
        assert_eq!((self.u(p.key, pol::LOCKED), self.u(p.key, pol::EPOCH), self.u(p.key, pol::UNPAID)), (0, 1, expected));
        let mut paid = 0;
        for user in LOCKERS {
            let lot = p.lot(at(user), 7);
            if !self.exists(lot) { continue; }
            let (start, lock) = (self.u(lot, 88), self.u(lot, 96));
            let due = part(expected, start + lock, locked) - part(expected, start, locked);
            let cash = self.tokens(quote_of(user));
            let ix = self.ix_collect_locked(p, user, 0, 7);
            self.ok("CollectLocked", ix, &[&wallet(user)]);
            assert_eq!(self.tokens(quote_of(user)) - cash, due, "{user}");
            assert!(!self.exists(lot), "{user}");
            paid += due;
        }
        assert_eq!((paid, self.tokens(p.release_escrow), self.u(p.key, pol::UNPAID)), (expected, 0, 0));
        expected
    }
    /// Whether the cohort can be settled after alice deposits `amount`.
    fn deposit_frees(&self, p: &Pool, amount: u64) -> (Self, bool) {
        let mut world = self.clone();
        let request = world.requests_deposit(p, &deposit("alice", amount));
        world.priced_round(p);
        world.refresh(p, p.portfolio);
        world.executes(p, request);
        let out = send(&mut world.clone(), &[&opener()], &[compute_limit(1_400_000), world.ix_settle_locked(p)]);
        assert!(out.accepted || out.matches(&Expect::Code("Wrapper", ERR_ILLIQUID)), "{} from {}", out.error, out.program);
        (world, out.accepted)
    }

    // The four ways out, each from the same blocked state.

    fn the_trader_closes(&self, p: &Pool) {
        let mut world = self.clone();
        world.closes(p);
        world.priced_round(p);
        assert!(world.position(p, p.portfolio).is_none_or(|l| l.side == 0));
        assert!(world.settles_the_cohort(p) > 0);
    }
    fn somebody_takes_the_pools_side(&self, p: &Pool) {
        let mut world = self.clone();
        world.trader("uma", 100 * USDC);
        let (raw, tom) = (world.position(p, p.portfolio).unwrap().raw, world.position(p, portfolio_of("tom")).unwrap().raw);
        world.priced_round(p);
        world.trade(p, "uma", false, false, raw);
        world.refresh(p, p.portfolio);
        assert!(world.position(p, p.portfolio).is_none_or(|l| l.side == 0));
        assert_eq!(world.position(p, portfolio_of("tom")).unwrap().raw, tom, "the trader keeps the position");
        world.priced_round(p);
        assert!(world.settles_the_cohort(p) > 0);
    }
    fn a_deposit(&self, p: &Pool) {
        let (mut low, mut high) = (1, 900 * USDC);
        assert!(self.deposit_frees(p, high).1);
        while high - low > 1 {
            let mid = low + (high - low) / 2;
            if self.deposit_frees(p, mid).1 { high = mid } else { low = mid }
        }
        assert!(!self.deposit_frees(p, low).1, "a deposit of {low} already frees");
        let (mut world, freed) = self.deposit_frees(p, high);
        assert!(freed);
        println!("[measure] the smallest deposit that frees the locked shares: {high}");
        assert!(world.settles_the_cohort(p) > 0);
    }
    fn nobody_updates_the_price(&self, p: &Pool) {
        let mut world = self.clone();
        world.pass(STALE_SLOTS as i64 * 2 / 5 + 1);
        world.refused("once the wind-down is possible", world.ix_settle_locked(p), &[&opener()], "Wrapper", ERR_WIND_DOWN);
        world.wind_down(p);
        world.refused("in the wind-down", world.ix_settle_locked(p), &[&opener()], "Wrapper", ERR_WIND_DOWN);
        world.resolve(p, &["tom"]);
        world.claim(p, portfolio_of("tom"));
        assert!(world.settles_the_cohort(p) > 0);
    }
    fn four_ways_out(&self, p: &Pool) {
        self.the_trader_closes(p);
        self.somebody_takes_the_pools_side(p);
        self.a_deposit(p);
        self.nobody_updates_the_price(p);
    }
}

#[test]
fn locked_shares_wait_as_long_as_the_position_stays_open() {
    let (mut world, p) = World::locked_behind(None);
    world.waits(&p);
    world.four_ways_out(&p);
}

#[test]
fn a_leftover_position_of_one_unit_holds_the_locked_shares_back() {
    let (mut world, p) = World::locked_behind(Some(1));
    world.waits(&p);
    world.four_ways_out(&p);
}
