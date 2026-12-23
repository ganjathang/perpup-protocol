// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// GRAD-UNIT: the first market ends through Core, the Register records it, and the mint's next curve
// graduates in the unit its price then selects.

/// Core refuses to wind a market down before its price is older than this many slots.
const STALE_SLOTS: u64 = WIND_DOWN_AFTER_SLOTS + 1;

impl World {
    /// Core instructions anyone may send once the market's price is old.
    fn end_market(&mut self, p: &Pool) {
        let (slot, now) = self.now();
        self.clock(slot + STALE_SLOTS, now + 3_601);
        self.must(&[Instruction { program_id: core(), accounts: vec![w(p.market), rs(keeper().pubkey())], data: vec![14] }], &[]);
        self.must(&[Instruction { program_id: core(), accounts: vec![w(dex()), w(p.market)], data: vec![16] }], &[]);
    }
    /// One accepted round per minute, each at most 35 % from the last, until `price`.
    fn drift(&mut self, mint: Address, mut from: u64, price: u64) -> u64 {
        let mut rounds = 0;
        while from != price {
            from = if price < from { (from - from * 34 / 100).max(price) } else { (from + from * 34 / 100).min(price) };
            self.pass(61);
            let round = self.round(mint, 0, from);
            self.deliver(&round);
            assert_eq!(u64_at(&self.data(ref_key(mint)), 64) as i64, round.time, "the round at {from} was accepted");
            rounds += 1;
        }
        rounds
    }
}

fn lifecycle_cases(s: &mut Suite) {
    for (name, last, finer, unit, shown) in [
        ("second market at 9.90 of the first unit", 990_000, None, 2, 99_000_000),
        ("second market at 1,124 of the first unit", 99_000_000, Some(11_240_000), 0, 112_400_000),
    ] {
        s.group = "GRAD-UNIT";
        let mut world = World::graduated();
        let first = Pool::new(site_a(), 1);
        world.drift(site_a().mint, 5_000_000, last);
        world.end_market(&first);
        let release = world.head();
        s.case(&mut world, &format!("{name}: the first market is resolved"), "The Register closes the epoch after the real Verifier confirmed the terminal form", &[ix_mark_resolved(&site_a(), release, first.market, first.key)], &[], Expect::Ok, "");
        let site = Site::new("mint A", 1);
        world.run(|w| step_open_at(w, &site));
        world.fill(&site);
        world.pass(61);
        let mut round = world.round(site.mint, 0, last);
        if let Some(price) = finer { round = Round { unit: -1, price, conf: price / 1_000, ..round }; }
        world.deliver(&round);
        assert_eq!(world.selected(site.mint), unit);
        world.init_price(site.mint, unit);
        let g = world.graduation_of(site);
        assert_ne!(g.pool.key, first.key);

        let old = world.graduation_in(site, 1);
        let shown_before = if finer.is_none() { 9_900_000 } else { 1_124_000_000 };
        s.graduation(&world, &format!("{name}: in the first unit"), &old, Expect::Code("Verifier", 1380),
            &format!("the mint selects unit {unit}; the first unit would show {shown_before}"));
        s.graduates(&mut world, name, "The new market opens in the unit the price selects, beside the resolved one", &g, shown, 2 * DEPTH);
    }
}
