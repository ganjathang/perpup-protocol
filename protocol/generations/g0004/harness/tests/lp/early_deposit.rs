// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A deposit executed while fees wait to be settled gets the same shares as one executed after the settlement:
// its execution settles them before it prices.

/// What an execution leaves, for the depositor and for the pool.
#[derive(Debug, PartialEq)]
struct Joined { shares: u64, returned: u64, capital: u64, total: u64, treasury: u64, carry: u64, reward: u64 }

/// The pool as it stands before the settlement, and what the settlement will give it.
struct Pending { reward: u64, pooled: u64, total: u64, base: u64 }

impl World {
    /// Tom opens and closes `quantity`; the fees wait in the market.
    fn fees_wait(&mut self, p: &Pool, quantity: u64) {
        self.priced_round(p);
        self.trade(p, "tom", true, false, quantity);
        self.priced_round(p);
        self.trade(p, "tom", false, true, quantity);
        self.refresh(p, p.portfolio);
    }
    fn pending(&self, p: &Pool) -> Pending {
        let (reward, carry, m) = (self.u(p.market, mkt::REWARD), self.u(p.key, pol::FEE_CARRY), self.money(p));
        let pooled = (reward * 8_000 + carry) / 10_000;
        Pending { reward, pooled, total: self.total(p), base: m.equity() + pooled + m.profit + m.buffer }
    }
    /// The execution of `request`, at once or after a SettleFees of its own. A SettleFees behind it finds nothing.
    fn joins(&self, p: &Pool, request: Address, settle_first: bool) -> Joined {
        let mut world = self.clone();
        if settle_first {
            let ix = world.ix_settle_fees(p);
            world.ok("SettleFees", ix, &[]);
            assert_eq!(world.u(p.market, mkt::REWARD), 0);
        }
        let (held, cash) = (world.held(p, "alice"), world.tokens(quote_of("alice")));
        world.executes(p, request);
        let joined = |world: &World| Joined {
            shares: world.held(p, "alice") - held, returned: world.tokens(quote_of("alice")) - cash, capital: world.capital(p), total: world.total(p),
            treasury: world.u(p.key, pol::HELD), carry: world.u(p.key, pol::FEE_CARRY), reward: world.u(p.market, mkt::REWARD),
        };
        let out = joined(&world);
        world.must(&[world.ix_settle_fees(p)], &[]);
        assert_eq!(joined(&world), out, "a later settlement changes nothing");
        out
    }
    /// Both orders for a deposit of `amount`, checked against the program's own figures. Returns the shares.
    fn joins_either_way(&self, p: &Pool, amount: u64, what: &Pending) -> u64 {
        let mut world = self.clone();
        let request = world.requests_deposit(p, &deposit("alice", amount));
        world.priced_round(p);
        world.refresh(p, p.portfolio);
        assert_eq!(world.u(p.market, mkt::REWARD), what.reward, "the fees still wait");
        let (before, after) = (world.joins(p, request, false), world.joins(p, request, true));
        assert_eq!(before, after);
        let minted = part(amount, what.total, what.base);
        let cost = u64::try_from((u128::from(minted) * u128::from(what.base)).div_ceil(u128::from(what.total))).unwrap();
        assert_eq!((before.shares, before.returned), (minted, amount - cost));
        assert_eq!((before.total, before.reward), (what.total + minted, 0));
        println!("[measure] reward {}, to the pool {}: {minted} shares for {cost} of {amount}, both ways", what.reward, what.pooled);
        minted
    }
}

#[test]
fn a_deposit_before_the_fee_settlement_gets_the_shares_of_one_after_it() {
    for open in [false, true] {
        let (mut world, p) = World::graduated();
        world.trader("tom", 1_000 * USDC);
        if open {
            world.trade(&p, "tom", true, false, world.capacity(&p) / 2);
            world.refresh(&p, p.portfolio);
        } else {
            world.fees_wait(&p, world.capacity(&p) / 2);
        }
        let what = world.pending(&p);
        assert!(what.pooled > 0, "fees wait");
        let amount = 100 * USDC;
        let minted = world.joins_either_way(&p, amount, &what);
        // Fees that were left out of the price would give the depositor more.
        assert!(part(amount, what.total, what.base - what.pooled) > minted, "position open: {open}");
    }
}

/// A fee carry from an earlier settlement rounds one more atom to the pool. A share is much finer than an atom,
/// so that one atom shows in the share count, and both orders still agree to the share.
#[test]
fn the_same_holds_where_the_fee_carry_decides_one_atom() {
    let (mut world, p) = World::graduated();
    world.trader("tom", 1_000 * USDC);
    // At a mark of 50 every reward of a high fee is a multiple of ten.
    world.mark_to(&p, 49_999_990);
    let step = world.capacity(&p) / 17;
    let rounds_up = |world: &World| {
        let reward = world.u(p.market, mkt::REWARD);
        (reward * 8_000 + world.u(p.key, pol::FEE_CARRY)) / 10_000 > reward * 8_000 / 10_000
    };
    let found = (0..40).any(|i| {
        world.fees_wait(&p, step + 1_000_003 * i);
        if rounds_up(&world) { return true; }
        world.must(&[world.ix_settle_fees(&p)], &[]);
        false
    });
    assert!(found, "no settlement in which the carry adds an atom");
    let what = world.pending(&p);
    assert_eq!(what.pooled, what.reward * 8_000 / 10_000 + 1);
    let amount = 100 * USDC;
    let minted = world.joins_either_way(&p, amount, &what);
    assert!(part(amount, what.total, what.base - 1) > minted, "without the carried atom");
}
