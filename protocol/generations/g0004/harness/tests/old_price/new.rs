// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How this line's harness does the steps of cases.rs.

/// The markets of mint A and mint B on one DEX.
fn two_markets() -> (World, Pool, Pool) {
    let (mut world, p) = World::graduated();
    world.bound(&site_b());
    world.complete(&site_b());
    world.must(&[world.ix_reserve(&site_b(), 8)], &[]);
    world.pass(1);
    let g = world.graduation_of(site_b(), 8);
    world.must(&g.ixs(), &[]);
    (world, p, g.pool)
}

/// A long in the other market, beside the one the user has in the pool's.
fn also_long(world: &mut World, p: &Pool, other: &Pool, user: &str, quantity: u64) {
    let order = |quantity: u64| [&[0, 1][..], &quantity.to_le_bytes(), &1_000_000_000_000u64.to_le_bytes()].concat();
    let data = [vec![23], order(0), order(quantity)].concat();
    let ix = core_ix(data, vec![r(dex()), w(portfolio_of(user)), rs(at(user)), w(other.portfolio), r(matcher_program()), w(other.matcher),
        r(INSTRUCTIONS), w(p.market), w(other.market)]);
    let refresh = core_ix(vec![10], vec![r(dex()), w(portfolio_of(user)), w(p.market)]);
    world.refresh(other, other.portfolio);
    world.mark_checked(other);
    world.must(&[compute_limit(1_400_000), refresh, ix], &[&wallet(user)]);
}

impl World {
    fn asks(&mut self, p: &Pool, d: &Deposit) -> Address { self.requests_deposit(p, d) }
    fn asks_back(&mut self, p: &Pool, q: &Redemption) -> Address { self.requests_redemption(p, q) }
    fn execution(&self, p: &Pool, request: Address) -> Instruction { self.ix_execute(p, request) }
    fn cancellation(&self, p: &Pool, caller: Address, request: Address) -> Instruction { self.ix_cancel(p, caller, request) }
    fn collection(&self, p: &Pool, user: &str, request: Address) -> Instruction { self.ix_collect_request(p, user, request) }
    /// A new price at the mark, taken in by the market, with the pool's position settled and a look of this slot.
    fn priced(&mut self, p: &Pool) {
        self.priced_round(p);
        self.refresh(p, p.portfolio);
        self.looks_again(p);
    }
    /// This line's client makes a look at the price in the transaction that executes a request.
    fn looked_at(&mut self, p: &Pool) { self.looks_again(p); }
    /// This line's matcher adds only after its check of the slot.
    fn checks_for(&mut self, p: &Pool) { self.mark_checked(p); }
    fn open_position(&self, p: &Pool, portfolio: Address) -> Option<Position> { self.position(p, portfolio).filter(|l| l.raw > 0) }
    fn ix_end(&self, p: &Pool) -> Instruction { core_ix(vec![14], vec![w(p.market)]) }
    fn resolved_with(&mut self, p: &Pool, user: &'static str) { self.resolve(p, &[user]); }
    fn dex_meta() -> AccountMeta { r(dex()) }
    fn redemption_after(&self, p: &Pool, user: &str, shares: u64) -> Instruction { self.ix_redeem_resolved(p, user, shares) }
    fn largest(&self, p: &Pool) -> u64 { self.capacity(p) }
    /// One fill against the pool, only to reduce where the trader holds the other side.
    fn fill_of(&self, p: &Pool, user: &str, buys: bool, quantity: u64) -> Instruction {
        let closes = self.open_position(p, portfolio_of(user)).is_some_and(|l| (l.side == 1) != buys);
        self.ix_trade(p, user, buys, closes, quantity)
    }
}
