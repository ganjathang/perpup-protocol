// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The reference model of `../../model/redeem.mjs` against the compiled program: its committed vectors, written into the
// accounts of a pool, and real pools: a pool of 1,000 with a
// position worth nothing, 33, 66 and 132, the last one about the matcher's limit, at both ends of the trading fee. The
// matcher's limit follows from the capital at the graduation, so these pools start from a curve of that size. The model
// is asked with what `expected_money` calculates from the accounts, so it decides and the program has to agree to the
// atom.

impl World {
    /// The model's answer for a redemption from this pool if it is executed now.
    fn model(&self, p: &Pool, shares: u64, flags: u8) -> serde_json::Value {
        let m = self.expected_money(p).expect("a refresh");
        let case = serde_json::json!({
            "state": { "capital": m.free.to_string(), "locked": m.locked.to_string(), "margin": m.im.to_string(), "profit": m.profit.to_string(),
                "contracts": self.stands_for(p, p.portfolio).to_string(), "side": self.u(p.market, 320).max(self.u(p.market, 328)).to_string(),
                "long": self.position(p, p.portfolio).is_some_and(|l| l.side == 1), "look": self.u(p.price(), 216).to_string(),
                "ceiling": self.u(p.market, 248).to_string(), "mark": self.mark(p).to_string(), "supply": self.total(p).to_string() },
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
        if told["waits"].as_bool().unwrap() {
            self.refused("not all of it is free", self.ix_execute(p, request), &[], "Wrapper", ERR_NOT_FREE);
            self.ok("ExecuteLpRequest", self.ix_execute_by(p, "carol", request), &[&wallet("carol")]);
            let got = (self.tokens(quote_of("carol")) - cash, self.held(p, "carol") - held);
            assert_eq!(got, (0, shares), "{told}");
            return got;
        }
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

/// Every committed vector of the reserve this program was built with: its state is written into the accounts of a
/// pool between the request and the execution, and the program has to give what the vector says.
#[test]
fn the_program_gives_what_the_vectors_say() {
    let all: serde_json::Value = serde_json::from_str(include_str!("../../../model/redeem-vectors.json")).unwrap();
    let set = all.as_array().unwrap().iter().find(|set| u128::from(set["reserveBps"].as_u64().unwrap()) == reserve_bps()).expect("vectors of this reserve");
    let cases = set["cases"].as_array().unwrap();
    let (flat, flat_pool) = World::graduated();
    let sides = [false, true].map(|long| World::positioned_on(long, 50_000_000));
    let (mut run, mut paid) = (0, 0);
    let mut returned: std::collections::BTreeMap<String, u64> = Default::default();
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let word = |field: &str| case[field].as_u64().unwrap_or_else(|| panic!("{name}: {field}"));
        let [capital, supply, contracts, mark, shares, min_out] = ["capital", "supply", "contracts", "mark", "shares", "minOut"].map(word);
        let [open, ceiling] = ["side", "ceiling"].map(word);
        let (mut world, p) = if contracts == 0 { (flat.clone(), flat_pool) } else { sides[usize::from(case["long"].as_bool().unwrap())].clone() };
        let (mint, carols) = (world.share_mint(&p), world.shares(&p, "carol"));
        world.patch_u64(mint, 36, supply);
        world.patch_u64(carols, 64, shares);
        let request = world.requests_redemption(&p, &Redemption { min_out, flags: u8::try_from(word("flags")).unwrap(), ..redemption("carol", shares) });
        world.priced_round(&p);
        assert_eq!(world.mark(&p), mark, "{name}");
        world.patch_u64(p.portfolio, pfl::CAPITAL, capital);
        for at in [pfl::LOCKED, pfl::IM] { world.patch_u64(p.portfolio, at, 0); }
        if contracts > 0 {
            let l = world.position(&p, p.portfolio).expect("a position");
            let (leg, side) = (pfl::LEGS + usize::from(l.place) * pfl::LEG, 8 * usize::from(l.side - 1));
            // No minimum margin, no unpaid gain, and the position settled at the current price.
            world.patch_u64(p.market, 256, 0);
            for at in [320 + side, 336 + side] { world.patch_u64(p.market, at, contracts); }
            let k = world.u(p.market, 304 + side);
            for (at, value) in [(48, contracts), (56, k), (64, 0), (72, 0), (80, 0), (88, 0)] { world.patch_u64(p.portfolio, leg + at, value); }
        }
        world.looks_at(&p, word("look"));
        // The open sides: the pool's position is on one, and `side` is the larger of the two.
        let pools = if contracts > 0 { world.position(&p, p.portfolio).map_or(0, |l| usize::from(l.side - 1)) } else { 1 };
        for at in [320, 336] {
            world.patch_u64(p.market, at + 8 * pools, contracts);
            world.patch_u64(p.market, at + 8 * (1 - pools), open);
        }
        world.patch_u64(p.market, 248, ceiling);
        world.patch_u64(p.market, mkt::REWARD, 0);
        world.patch_u64(p.key, pol::FEE_CARRY, 0);
        world.patch_u64(vault(), 64, 1_000_000 * USDC);
        let (cash, held, total) = (world.tokens(quote_of("carol")), world.held(&p, "carol"), world.total(&p));
        let told = &case["expected"];
        if told["waits"].as_bool().unwrap() {
            world.refused(name, world.ix_execute(&p, request), &[], "Wrapper", ERR_NOT_FREE);
            *returned.entry("waits".to_string()).or_default() += 1;
            run += 1;
            continue;
        }
        if case["byOwner"].as_bool().unwrap() {
            world.ok("ExecuteLpRequest", world.ix_execute_by(&p, "carol", request), &[&wallet("carol")]);
        } else { world.executes(&p, request); }
        let number = |field: &str| told[field].as_u64().unwrap_or_else(|| panic!("{name}: {field}"));
        let expected = match told["returned"].as_str() {
            None => (number("pay"), number("kept")),
            Some(why) => { *returned.entry(why.to_string()).or_default() += 1; (0, shares) }
        };
        assert_eq!((world.tokens(quote_of("carol")) - cash, world.held(&p, "carol") - held), expected, "{name}");
        assert_eq!(total - world.total(&p), shares - expected.1, "{name}");
        run += 1;
        paid += u64::from(expected.0 > 0);
    }
    println!("[coverage] reserve {}: {run} of {} vectors executed, {paid} with a payment, returned: {returned:?}", reserve_bps(), cases.len());
    assert_eq!(run, cases.len());
}

/// One raw unit of four with three contracts outstanding stands for one contract, not for none: the reserve is that of
/// the contract, for a pool on either side.
#[test]
fn a_scaled_position_is_reserved_for_rounded_up() {
    for pool_sells in [true, false] {
        let (mut world, p) = World::graduated();
        world.all_to_carol(&p);
        world.trader("tom", 1_000 * USDC);
        world.priced_round(&p);
        world.trade(&p, "tom", pool_sells, false, world.capacity(&p) / 4);
        world.refresh(&p, p.portfolio);
        let l = world.position(&p, p.portfolio).unwrap();
        assert_eq!(l.side, if pool_sells { 2 } else { 1 });
        let side = 8 * usize::from(l.side - 1);
        world.patch_u64(p.market, 256, 0);
        world.patch_u64(p.market, 320 + side, 3);
        world.patch_u64(p.market, 336 + side, 4);
        world.patch_u64(p.portfolio, pfl::LEGS + usize::from(l.place) * pfl::LEG + 48, 1);
        assert_eq!(world.stands_for(&p, p.portfolio), 1);
        let all = world.total(&p);
        let (paid, kept) = world.redeems_as_the_model_says(&p, all, TAKE_FREE, 1);
        assert!(paid > 0 && kept > 0, "{paid} {kept}: the one contract holds money back");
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
