// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A trader of the pinned Core against the pool.

/// Core refuses a fill whose market would hold more contracts than its ceiling.
const OI_LIMIT: u32 = 114;

#[derive(Clone, Copy)]
struct Trader { user: &'static str, portfolio: Address, pool: Pool }

impl World {
    /// A portfolio of `user` with `money` in the DEX.
    fn trader(&mut self, user: &'static str, pool: Pool, money: u64) -> Trader {
        let owner = wallet(user);
        let portfolio = wallet(&format!("{user}'s portfolio"));
        let create = self.create_account(portfolio.pubkey(), 904, core());
        let init = Instruction { program_id: core(), accounts: vec![r(dex()), ws(portfolio.pubkey()), rs(owner.pubkey())], data: vec![5] };
        let deposit = Instruction { program_id: core(), data: [&[6][..], &money.to_le_bytes()].concat(),
            accounts: vec![r(dex()), w(portfolio.pubkey()), rs(owner.pubkey()), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)] };
        accepted(self, &[create, init, deposit], &[&portfolio, &owner]);
        Trader { user, portfolio: portfolio.pubkey(), pool }
    }
    fn contracts(&self, p: &Pool) -> (u64, u64) { (self.word(p.market, 320), self.word(p.market, 328)) }
}

impl Trader {
    /// TradeWithMatcher at any price.
    fn fill(&self, buys: bool, only_reduces: bool, quantity: u64) -> [Instruction; 2] {
        self.fill_within(buys, only_reduces, quantity, if buys { 1_000_000_000_000 } else { 1 })
    }
    fn fill_within(&self, buys: bool, only_reduces: bool, quantity: u64, limit: u64) -> [Instruction; 2] {
        let data = [&[23, only_reduces as u8, buys as u8][..], &quantity.to_le_bytes(), &limit.to_le_bytes()].concat();
        let p = self.pool;
        [compute_limit(1_400_000), Instruction { program_id: core(), data, accounts: vec![
            r(dex()), w(self.portfolio), rs(wallet(self.user).pubkey()), w(p.portfolio), r(matcher_program()), w(p.matcher), r(INSTRUCTIONS), w(p.market),
        ] }]
    }
    #[track_caller]
    fn trades(&self, world: &mut World, buys: bool, only_reduces: bool, quantity: u64) -> Outcome {
        accepted(world, &self.fill(buys, only_reduces, quantity), &[&wallet(self.user)])
    }
    #[track_caller]
    fn refused(&self, world: &World, buys: bool, quantity: u64) {
        refused(world, &self.fill(buys, false, quantity), &[&wallet(self.user)], "Core", OI_LIMIT);
    }
}
