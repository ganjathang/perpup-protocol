// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What stays in a small pool while a position is open: Core takes no position below its least margin, so the pool keeps
// that and the fee of taking a position over.

impl World {
    /// A market with `target`, Tom long and Una short the same contracts, so that the pool is flat, with every share in
    /// Carol's hands and the fees split. `whole`: as much as the pool takes at once, or the smallest quantity.
    fn facing(target: u64, leverage: u8, trading_fee: u16, whole: bool) -> (Self, Pool) {
        let site = Site::with(named("mint A"), Offer { target, leverage, trading_fee, ..OFFER }, 0);
        let mut world = Self::with_head(&[]);
        world.run(|w| step_open_at(w, &site));
        world.run(|w| step_buy(w, &site, "carol", target / 3));
        world.round_at(&site, 5_000_000);
        world.run(|w| step_buy(w, &site, "carol", 2 * target));
        let reserve = world.ix_reserve(&site, 7);
        world.must(&[reserve], &[]);
        world.pass(1);
        let g = world.graduation_of(site, 7);
        world.must(&g.ixs(), &[]);
        let p = g.pool;
        for user in ["tom", "una"] { world.trader(user, 100 * USDC); }
        world.priced_round(&p);
        let most = world.u(p.market, 248).min(world.capacity(&p));
        let quantity = if whole { world.takes_what_it_can(&p, "tom", true, most) } else {
            (1..=most / 100).map(|k| k * 100).find(|&q| world.tries(&p, "tom", true, false, q)).unwrap_or(0)
        };
        assert!(quantity > 0, "nothing opens");
        assert!(world.tries(&p, "una", false, false, quantity), "the pool hands its side over");
        assert!(world.position(&p, p.portfolio).is_none_or(|l| l.side == 0), "the pool is flat");
        let fees = world.ix_settle_fees(&p);
        world.ok("SettleFees", fees, &[]);
        (world, p)
    }
    #[track_caller]
    fn all_of_carol_leaves(&mut self, p: &Pool, nonce: u32) {
        let request = self.requests_redemption(p, &Redemption { nonce, ..redemption("carol", self.held(p, "carol")) });
        self.priced_round(p);
        let ix = self.ix_execute_by(p, "carol", request);
        self.ok("ExecuteLpRequest", ix, &[&wallet("carol")]);
    }
    /// Whether each of the two can close whole against the pool, alone.
    fn both_close(&self, p: &Pool) -> [bool; 2] {
        [("tom", false), ("una", true)].map(|(user, buys)| {
            let mut world = self.clone();
            world.priced_round(p);
            world.tries(p, user, buys, true, world.stands_for(p, portfolio_of(user))) && world.stands_for(p, portfolio_of(user)) == 0
        })
    }
}

/// Both traders of a flat pool can close after every holder took what is free, at the price of the start and after a
/// fall by four fifths.
#[test]
fn a_small_pool_keeps_what_a_close_needs() {
    let mut failed = vec![];
    for target in [1, 2, 3, 15] {
        for leverage in [2, 3] {
            for fee in [10, 1_000] {
                for whole in [false, true] {
                    let label = format!("target {target}, {leverage}x, fee {fee}, whole side {whole}");
                    let (mut world, p) = World::facing(target * USDC, leverage, fee, whole);
                    let full = world.money(&p).equity();
                    let could = world.both_close(&p);
                    world.all_of_carol_leaves(&p, 1);
                    let (kept, start) = (world.money(&p), world.both_close(&p));
                    let mark = world.mark(&p);
                    world.mark_to(&p, mark / 5 / 10 * 10);
                    world.all_of_carol_leaves(&p, 2);
                    let fallen = world.both_close(&p);
                    println!("[measure] {label}: {full} before, closes {could:?}; {} kept, closes {start:?}; after the fall {} kept, closes {fallen:?}",
                        kept.equity(), world.money(&p).equity());
                    if [could, start, fallen] != [[true; 2]; 3] { failed.push(label); }
                }
            }
        }
    }
    assert!(failed.is_empty(), "{failed:#?}");
}
