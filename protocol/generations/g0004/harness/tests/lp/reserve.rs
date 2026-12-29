// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The reference model of `../../model/redeem.mjs` against the compiled program, on real pools: a pool of 1,000 with a
// position worth nothing, 33, 66 and 132, the last one about the matcher's limit, at both ends of the trading fee. The
// matcher's limit follows from the capital at the graduation, so these pools start from a curve of that size. The model
// is asked with what the accounts hold at the execution, so it decides and the program has to agree to the atom.

impl World {
    /// The model's answer for a redemption from this pool as it stands after the settlement and the refresh.
    fn model(&self, p: &Pool, shares: u64, flags: u8) -> serde_json::Value {
        let mut world = self.clone();
        world.settles(p);
        world.refresh(p, p.portfolio);
        let m = world.money(p);
        let contracts = world.contracts(p, p.portfolio);
        let case = serde_json::json!({
            "state": { "capital": m.free.to_string(), "locked": m.locked.to_string(), "margin": m.im.to_string(), "profit": m.profit.to_string(),
                "contracts": contracts.to_string(), "mark": world.mark(p).to_string(), "supply": world.total(p).to_string() },
            "order": { "shares": shares.to_string(), "flags": flags }, "reserveBps": reserve_bps().to_string(),
        });
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../model/redeem.mjs");
        let out = std::process::Command::new("node").arg(script).arg(case.to_string()).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice(&out.stdout).unwrap()
    }
    /// Carol asks for `shares`; the program does what the model says. Returns her payment and the shares that stayed.
    #[track_caller]
    fn redeems_as_the_model_says(&mut self, p: &Pool, shares: u64, flags: u8, nonce: u32) -> (u64, u64) {
        let request = self.requests_redemption(p, &Redemption { flags, nonce, ..redemption("carol", shares) });
        self.priced_round(p);
        let told = self.model(p, shares, flags);
        let (cash, held, total) = (self.tokens(quote_of("carol")), self.held(p, "carol"), self.total(p));
        self.executes(p, request);
        let got = (self.tokens(quote_of("carol")) - cash, self.held(p, "carol") - held);
        let expected = if told["returned"].is_null() { (number(&told["pay"]), number(&told["kept"])) } else { (0, shares) };
        assert_eq!(got, expected, "{told}");
        assert_eq!(total - self.total(p), shares - got.1, "{told}");
        got
    }
    /// A pool whose curve raised about 1,000, topped up to exactly that, Carol holding every share.
    fn pool_of_a_thousand(fee: u16) -> (Self, Pool) {
        let site = Site::with(named("mint A"), Offer { target: 985 * USDC, trading_fee: fee, ..OFFER }, 0);
        let mut world = Self::reserved_with_capital(&site, &[], 0);
        let g = world.graduation_of(site, 7);
        world.must(&g.ixs(), &[]);
        let p = g.pool;
        world.all_to_carol(&p);
        world.trader("dana", 1_000 * USDC);
        let short = (1_000 * USDC).checked_sub(world.capital(&p)).expect("the curve raised less than 1,000");
        world.donate(&p, "dana", false, short);
        world.trader("tom", 1_000 * USDC);
        // At twice the price the market's ceiling lies above what the pool's money allows.
        world.mark_to(&p, 2 * world.mark(&p));
        (world, p)
    }
    /// Tom opens contracts worth `value` at the mark, or all the matcher gives if that is less.
    fn open(&mut self, p: &Pool, value: u64) {
        for _ in 0..2 {
            let held = self.money(p).value;
            if held >= value * USDC { return; }
            let quantity = part(value * USDC - held, 1_000_000, self.mark(p)).min(self.capacity(p));
            self.priced_round(p);
            self.trade(p, "tom", true, false, quantity);
            self.refresh(p, p.portfolio);
        }
    }
}

#[test]
fn the_program_redeems_what_the_model_says() {
    for fee in FEES {
        for value in [0, 33, 66, 132] {
            let (mut world, p) = World::pool_of_a_thousand(fee);
            world.open(&p, value);
            assert!(world.money(&p).value.abs_diff(value * USDC) <= USDC, "{value}: {}", world.money(&p).value);
            let all = world.total(&p);
            for (shares, flags) in [(all, ACCEPT_ZERO), (all, TAKE_FREE), (all / 10, 0), (all / 10 * 8, TAKE_FREE), (1, 0), (1, ACCEPT_ZERO | TAKE_FREE)] {
                world.clone().redeems_as_the_model_says(&p, shares, flags, 1);
            }
            let mut pool = world.clone();
            let (paid, kept) = pool.redeems_as_the_model_says(&p, all, TAKE_FREE, 1);
            pool.refresh(&p, p.portfolio);
            let after = pool.money(&p);
            assert!(after.equity() >= after.reserve(), "{after:?}");
            println!("[measure] {fee} basis points, position {value}: value {}, free {paid} paid, {} stays, {kept} shares kept", after.value, after.equity());
        }
    }
}

/// Carol's deposit is 780 of 1,000: the others are at 220, she deposits, the position is opened to the matcher's
/// limit, and she takes what is free. What stays still covers the position by the reserve's multiple.
#[test]
fn deposit_open_to_the_limit_redeem_leaves_the_reserve() {
    for fee in FEES {
        let (mut world, p) = World::pool_of_a_thousand(fee);
        let early = part(world.total(&p), 780 * USDC, world.capital(&p));
        world.redeems_as_the_model_says(&p, early, 0, 1);
        let before = world.held(&p, "carol");
        world.trader("erin", 780 * USDC);
        let ix = ix_token_transfer("erin", quote_of("erin"), quote_of("carol"), 780 * USDC);
        world.must(&[ix], &[&wallet("erin")]);
        let request = world.requests_deposit(&p, &deposit("carol", 780 * USDC));
        world.priced_round(&p);
        world.executes(&p, request);
        let minted = world.held(&p, "carol") - before;
        world.open(&p, 132);
        let value = world.money(&p).value;
        assert!(value >= 131 * USDC, "{value}");
        let (paid, kept) = world.redeems_as_the_model_says(&p, minted, TAKE_FREE, 2);
        world.refresh(&p, p.portfolio);
        let after = world.money(&p);
        assert!(after.equity() >= after.reserve(), "{after:?}");
        println!("[measure] {fee} basis points, deposit and redeem: position {value}, {paid} paid, {} stays, {kept} shares kept", after.equity());
    }
}

/// Requests that wait when the market winds down go back whole, whatever they asked for.
#[test]
fn a_wind_down_returns_every_pending_request() {
    let (mut world, p) = World::positioned(50_000_000);
    let held = ["alice", "bob"].map(|user| world.held(&p, user));
    let cash = world.tokens(quote_of("carol"));
    let requests = [
        world.requests_redemption(&p, &redemption("alice", held[0])),
        world.requests_redemption(&p, &Redemption { flags: 0, ..redemption("bob", held[1]) }),
        world.requests_deposit(&p, &deposit("carol", 25 * USDC)),
    ];
    let (capital, total) = (world.capital(&p), world.total(&p));
    world.wind_down(&p);
    for request in requests { world.executes(&p, request); }
    assert_eq!(["alice", "bob"].map(|user| world.held(&p, user)), held);
    assert_eq!((world.tokens(quote_of("carol")), world.capital(&p), world.total(&p)), (cash, capital, total));
    assert_eq!((world.u(p.key, pol::PENDING_REDEEM), world.u(p.key, pol::PENDING_DEPOSIT), world.tokens(p.share_escrow), world.tokens(p.deposit_escrow)), (0, 0, 0, 0));
}
