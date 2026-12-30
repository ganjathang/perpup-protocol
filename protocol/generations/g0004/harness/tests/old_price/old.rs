// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How the released line's harness does the steps of cases.rs.

const ROLES: &[(&str, &str)] = &[("WRAPPER", "G3_WRAPPER"), ("VERIFIER", "G3_VERIFIER"), ("CORE", "G3_CORE"),
    ("ADAPTER", "G3_ADAPTER"), ("MATCHER", "G3_MATCHER")];

/// The markets of mint A and mint B on one DEX.
fn two_markets() -> (World, Pool, Pool) {
    let recorded: serde_json::Value =
        serde_json::from_str(include_str!("../../../../g0003/harness/candidates/graduation.sha256.json")).unwrap();
    for (name, role) in ROLES {
        let digest: String = Sha256::digest(elf(role)).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(recorded["sha256"][name.to_lowercase()].as_str(), Some(digest.as_str()), "{role} is not the released program");
    }
    let mut world = World::programs(ROLES).started(TARGET);
    let pools = [site_a(), site_b()].map(|site| {
        world = world.clone().full_at(&site);
        let g = world.graduation_of(site);
        world.must(&g.ixs(), &[]);
        g.pool
    });
    (world, pools[0], pools[1])
}

impl World {
    fn asks(&mut self, p: &Pool, d: &Deposit) -> Address { self.deposits(p, d) }
    fn asks_back(&mut self, p: &Pool, q: &Redemption) -> Address { self.redeems(p, q) }
    fn execution(&self, p: &Pool, request: Address) -> Instruction { self.ix_execute(p, keeper().pubkey(), request) }
    fn cancellation(&self, p: &Pool, caller: Address, request: Address) -> Instruction { self.ix_cancel(p, caller, request, None) }
    fn collection(&self, p: &Pool, user: &str, request: Address) -> Instruction {
        self.ix_collect_request(p, at(user), request, quote_of(user), self.shares(p, user))
    }
    /// A new price at the mark, taken in by the market, with the pool's position settled.
    fn priced(&mut self, p: &Pool) { self.market_at(p, self.mark(p)); }
    fn ix_end(&self, p: &Pool) -> Instruction { core_ix(vec![14], vec![w(p.market), rs(keeper().pubkey())]) }
    fn resolved_with(&mut self, p: &Pool, user: &str) { self.resolve(p, &[portfolio_of(user), p.portfolio]); }
    fn dex_meta() -> AccountMeta { w(dex()) }
    fn redemption_after(&self, p: &Pool, user: &str, shares: u64) -> Instruction {
        self.ix_redeem_resolved(p, user, shares, 0, ACCEPT_ZERO)
    }
    fn largest(&self, p: &Pool) -> u64 { self.u(key_at(&self.data(p.portfolio), 112), 400) }
    /// One fill against the pool, in the mode its two positions need.
    fn checks_for(&mut self, _: &Pool) {}
    fn looked_at(&mut self, _: &Pool) {}
    fn fill_of(&self, p: &Pool, user: &str, buys: bool, quantity: u64) -> Instruction {
        let own = portfolio_of(user);
        let (mine, pool) = (self.open_position(p, own), self.open_position(p, p.portfolio));
        let (closes, reduces) = (mine.is_some_and(|l| l.long != buys), pool.is_some_and(|l| l.long == buys));
        let (mode, side) = if closes && reduces { (1, !buys) } else if closes || reduces { (4, buys) } else { (0, buys) };
        let mark = self.mark(p);
        let limit = if buys { mark + mark / 20 } else { mark - mark / 20 };
        let data = [&[23, 1, mode, u8::from(side)][..], &quantity.to_le_bytes(), &limit.to_le_bytes()].concat();
        let context = key_at(&self.data(p.portfolio), 112);
        core_ix(data, vec![w(dex()), w(own), rs(at(user)), w(p.portfolio), r(matcher_program()), w(context), w(p.market),
            r(p.price())])
    }
}

const BACK_FLAGS: u8 = ACCEPT_ZERO | NO_LOCK;

impl World {
    /// Carol's locked shares are settled and not collected; a part of Alice's stays locked. Returns what Carol collects.
    fn before_the_requests(&mut self, p: &Pool) -> u64 {
        self.trades(p, "tom");
        self.leaves_all(p, "carol");
        self.reduces(p, "tom", 0);
        self.priced(p);
        self.must(&[compute_limit(1_400_000), self.ix_settle_locked(p)], &[&opener()]);
        let lot = self.u(p.key, pol::UNPAID);
        assert!(lot > 0);
        self.trades(p, "tom");
        self.leaves_all(p, "alice");
        self.reduces(p, "tom", 8);
        assert!(self.u(p.key, pol::LOCKED) > 0);
        lot
    }
    fn before_the_last_shares(&mut self, p: &Pool) { self.must(&[compute_limit(1_400_000), self.ix_settle_locked(p)], &[&opener()]); }
    /// The rows that only this line has.
    fn line_acts(&self, p: &Pool, lot: u64) -> Vec<Act> {
        let due = self.position(p, p.portfolio).is_some() && self.status(p) != 2;
        let settle = due.then(|| self.ix_refresh(p, p.portfolio)).into_iter().chain([self.ix_settle_locked(p)]).collect();
        vec![
            Act { name: "collect settled shares", ixs: vec![self.ix_collect_locked(p, "carol", 0, 7)], by: "carol", gets: Some((quote_of("carol"), lot)), fills: None },
            Act { name: "settle locked shares", ixs: settle, by: "opener", gets: None, fills: None },
        ]
    }
}
