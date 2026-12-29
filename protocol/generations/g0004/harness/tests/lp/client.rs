// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The client builds the depositor's instructions as this harness does, and predicts from the accounts
// what the program then does, for drawn and edge inputs.

/// A small generator with a fixed seed, so that a failure repeats.
struct Draw(u64);
impl Draw {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, bound: u64) -> u64 { if bound == 0 { 0 } else { self.next() % bound } }
}

fn built(value: &serde_json::Value) -> Instruction {
    let text = value["data"].as_str().unwrap();
    let data = (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect();
    let accounts = value["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
        pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
    }).collect();
    Instruction { program_id: value["program"].as_str().unwrap().parse().unwrap(), accounts, data }
}

impl World {
    fn context(&self, p: &Pool) -> serde_json::Value {
        let text = |k: Address| k.to_string();
        serde_json::json!({
            "wrapper": text(wrapper()), "pool": text(p.key), "shareMint": text(self.share_mint(p)), "market": text(p.market), "portfolio": text(p.portfolio),
            "price": text(p.price()), "mintRef": text(p.reference()), "rewardRecipient": text(p.reward), "feeEscrow": text(p.fee_escrow),
            "releaseEscrow": text(p.release_escrow), "depositEscrow": text(p.deposit_escrow), "shareEscrow": text(p.share_escrow), "dex": text(dex()),
            "vault": text(vault()), "quoteMint": text(quote()), "tokenProgram": text(TOKEN), "core": text(core()),
        })
    }
    fn dumped(&self, k: Address) -> serde_json::Value {
        let account = self.sim.get_account(&k).unwrap();
        let data: String = account.data.iter().map(|b| format!("{b:02x}")).collect();
        serde_json::json!({ "owner": account.owner.to_string(), "data": data })
    }
    /// What `client/lp-vectors.mjs` reads out of this world.
    fn asked(&self, p: &Pool, request: Option<Address>, build: serde_json::Value) -> serde_json::Value {
        self.answer(p, request, build, serde_json::json!({}))
    }
    /// The cluster's clock, as the client takes it.
    fn clock_asked(&self) -> serde_json::Value {
        let (slot, now) = self.now();
        serde_json::json!({ "slot": slot.to_string(), "now": now.to_string() })
    }
    /// The same with further questions: `clock` for the state of a market, `redeem` of a resolved market, `last`
    /// for the warning about the last shares.
    fn answer(&self, p: &Pool, request: Option<Address>, build: serde_json::Value, ask: serde_json::Value) -> serde_json::Value {
        let mut input = serde_json::json!({
            "context": self.context(p),
            "accounts": {
                "pool": self.dumped(p.key), "market": self.dumped(p.market), "portfolio": self.dumped(p.portfolio),
                "shareMint": self.dumped(self.share_mint(p)), "request": request.map(|k| self.dumped(k)),
                "price": self.dumped(p.price()), "mintRef": self.dumped(p.reference()),
            },
            "build": build,
        });
        input.as_object_mut().unwrap().extend(ask.as_object().unwrap().clone());
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/../client/lp-vectors.mjs");
        let out = std::process::Command::new("node").arg(script).arg(input.to_string()).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice(&out.stdout).unwrap()
    }
}
fn number(v: &serde_json::Value) -> u64 { v.as_str().unwrap().parse().unwrap() }

#[test]
fn the_client_builds_the_depositor_instructions() {
    let (mut world, p) = World::positioned(50_000_000);
    let user = at("carol").to_string();
    let own = |world: &World| (quote_of("carol").to_string(), world.shares(&p, "carol").to_string());
    let (quote_account, share_account) = own(&world);
    let join = Deposit { min_out: 3, nonce: 7, max_loss: 11, ..deposit("carol", 5 * USDC) };
    let leave = Redemption { min_out: 2, nonce: 8, max_forfeit: 9, flags: ACCEPT_ZERO, ..redemption("carol", world.held(&p, "carol")) };
    let built_ones = world.asked(&p, None, serde_json::json!({
        "deposit": ["requestDeposit", { "user": user, "userQuote": quote_account, "userShares": share_account, "amount": join.amount.to_string(), "minOut": "3",
            "nonce": 7, "fund": world.rent(208).to_string(), "maxLoss": "11" }],
        "redeem": ["requestRedeem", { "user": user, "userQuote": quote_account, "userShares": share_account, "shares": leave.shares.to_string(), "minOut": "2",
            "flags": leave.flags, "nonce": 8, "maxForfeit": "9", "fund": world.rent(208).to_string() }],
        "fees": ["settleFees", {}],
        "claim": ["claimFees", { "treasury": treasury().to_string() }],
        "resolved": ["redeemResolved", { "holder": user, "holderShares": share_account, "holderQuote": quote_account, "shares": "11", "minOut": "0", "flags": 1 }],
        "orphan": ["recoverOrphan", {}],
    }))["built"].clone();
    for (name, own) in [("deposit", world.ix_request_deposit(&p, &join)), ("redeem", world.ix_request_redeem(&p, &leave)), ("fees", world.ix_settle_fees(&p)),
                        ("claim", world.ix_claim_fees(&p)),
                        ("resolved", world.ix_redeem_resolved(&p, "carol", 11)), ("orphan", world.ix_recover_orphan(&p))] {
        assert_eq!(built(&built_ones[name]), own, "{name}");
    }

    let request = world.requests_redemption(&p, &leave);
    let ask = |world: &World, name: &str, args: serde_json::Value| {
        built(&world.asked(&p, Some(request), serde_json::json!({ name: [name, args] }))["built"][name])
    };
    let address = request.to_string();
    assert_eq!(ask(&world, "executeRequest", serde_json::json!({ "payer": keeper().pubkey().to_string(), "request": address, "record": true })),
        world.ix_execute(&p, request));
    assert_eq!(ask(&world, "cancelRequest", serde_json::json!({ "caller": user, "request": address, "record": true })), world.ix_cancel(&p, at("carol"), request));
    let collect = ask(&world, "collectRequest", serde_json::json!({ "owner": user, "request": address, "quoteAccount": quote_account, "shareAccount": share_account }));
    assert_eq!(collect, world.ix_collect_request(&p, "carol", request));
}

/// Deposits and redemptions of drawn and edge sizes, in a flat pool, in one with an unpaid gain and in
/// one whose free money is less than what a holder has: the program moves exactly what the client said.
#[test]
fn the_client_predicts_what_the_program_does() {
    let flat = World::graduated();
    let gaining = World::positioned(DOWN);
    let mut held_back = World::positioned(50_000_000);
    for user in ["bob", "carol"] {
        let (world, p) = &mut held_back;
        let ix = ix_token_transfer(user, world.shares(p, user), world.shares(p, "alice"), world.held(p, user));
        world.must(&[ix], &[&wallet(user)]);
    }
    let mut draw = Draw(0x9e37_79b9_7f4a_7c15);
    let (mut deposits, mut redemptions, mut waits) = (0, 0, 0);
    for (state, (world, p)) in [flat, gaining, held_back].iter().enumerate() {
        let held = world.held(p, "alice");
        let worth = world.money(p).equity();
        for case in 0..16u32 {
            let mut world = world.clone();
            let kind = case % 2;
            let request = if kind == 0 {
                let amount = match case { 0 => 1, 2 => 9_999 * USDC, _ => 1 + draw.below(worth) };
                let min_out = if case == 4 { u64::MAX } else { 0 };
                world.requests_deposit(p, &Deposit { min_out, nonce: 200 + case, ..deposit("alice", amount) })
            } else {
                let shares = match case { 1 => 1, 3 => held, _ => 1 + draw.below(held) };
                let flags = [ACCEPT_ZERO | TAKE_FREE, 0, TAKE_FREE, ACCEPT_ZERO][(case / 2 % 4) as usize];
                let max_forfeit = if case % 5 == 0 { draw.below(1_000) } else { MAX };
                let min_out = if case == 7 { u64::MAX } else { 0 };
                world.requests_redemption(p, &Redemption { min_out, flags, max_forfeit, nonce: 200 + case, ..redemption("alice", shares) })
            };
            world.priced_round(p);
            world.refresh(p, p.portfolio);
            let told = world.asked(p, Some(request), serde_json::json!({}))["outcome"].clone();
            let (cash, mine, total) = (world.tokens(quote_of("alice")), world.held(p, "alice"), world.total(p));
            if told["waits"].as_bool() == Some(true) {
                // It cannot be filled as signed: nobody but the holder ends it, and everything comes back.
                let asked = u64_at(&world.data(request), 144);
                world.refused("cannot be filled", world.ix_execute(p, request), &[], "Wrapper", ERR_NOT_FREE);
                assert!(world.exists(request), "{told}");
                world.ok("ExecuteLpRequest", world.ix_execute_by(p, "alice", request), &[&wallet("alice")]);
                let back = (world.tokens(quote_of("alice")) - cash, world.held(p, "alice") - mine);
                assert_eq!(back, if kind == 0 { (asked, 0) } else { (0, asked) }, "{told}");
                waits += 1;
                continue;
            }
            world.executes(p, request);
            let (cash, mine) = (world.tokens(quote_of("alice")) - cash, world.held(p, "alice") - mine);
            let what = format!("state {state}, case {case}: {told}");
            if kind == 0 {
                assert_eq!((mine, cash), (number(&told["minted"]), number(&told["returned"])), "{what}");
                deposits += 1;
            } else {
                assert_eq!((cash, mine), (number(&told["pay"]), number(&told["kept"])), "{what}");
                assert_eq!(total - world.total(p), number(&told["burned"]), "{what}");
                redemptions += 1;
            }
        }
    }
    assert!(deposits >= 12 && redemptions >= 8 && waits >= 4, "{deposits} {redemptions} {waits}");
}

/// One redemption of alice: the slippage that the client signs with, the shares and the flags.
#[derive(Clone, Copy)]
struct Asked { slippage: u64, shares: u64, flags: u8 }
/// What the client signs for it from the state of `world`.
fn signed(world: &World, p: &Pool, a: Asked) -> (u64, u64) {
    let told = world.answer(p, None, serde_json::json!({}), serde_json::json!({ "limits": { "shares": a.shares.to_string(), "slippage": a.slippage } }));
    (number(&told["limits"]["minOut"]), number(&told["limits"]["maxForfeit"]))
}
/// The keeper's execution in `world` of a request with these limits: filled or not, and the client's figures of
/// that state for the part that is free: its payment, the unpaid gain it gives up and its shares.
struct Ran { filled: bool, pay: u64, forfeit: u64, burned: u64 }
fn ran(world: &World, p: &Pool, a: Asked, (min_out, max_forfeit): (u64, u64)) -> Ran {
    let priced = |min_out, max_forfeit| {
        let mut world = world.clone();
        let request = world.requests_redemption(p, &Redemption { min_out, max_forfeit, flags: a.flags, ..redemption("alice", a.shares) });
        world.priced_round(p);
        world.refresh(p, p.portfolio);
        (world, request)
    };
    // The figures without limits, from a request that differs in nothing else.
    let (open, free) = priced(0, MAX);
    let told = open.asked(p, Some(free), serde_json::json!({}))["outcome"].clone();
    let (mut world, request) = priced(min_out, max_forfeit);
    let figures = (number(&told["pay"]), number(&told["givenUp"]["unpaidProfit"]), number(&told["burned"]));
    let (cash, mine, total) = (world.tokens(quote_of("alice")), world.held(p, "alice"), world.total(p));
    let ix = world.ix_execute(p, request);
    let out = send(&mut world, &[], &[compute_limit(1_400_000), ix]);
    if out.accepted {
        assert_eq!((world.tokens(quote_of("alice")) - cash, total - world.total(p), world.held(p, "alice") - mine),
            (figures.0, figures.2, a.shares - figures.2), "{told}");
    } else {
        assert!(out.matches(&Expect::Code("Wrapper", ERR_NOT_FREE)), "{} {}", out.error, out.program);
        assert!(world.exists(request));
        assert_eq!((world.tokens(quote_of("alice")), world.total(p)), (cash, total));
    }
    Ran { filled: out.accepted, pay: figures.0, forfeit: figures.1, burned: figures.2 }
}
/// The first of `low + 1 ..= high` at which `turned` holds; it does not at `low` and does at `high`.
fn first(mut low: u64, mut high: u64, turned: impl Fn(u64) -> bool) -> u64 {
    assert!(!turned(low) && turned(high), "{low} {high}");
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if turned(middle) { high = middle; } else { low = middle; }
    }
    high
}
/// The pool after alice gave it `amount` of collateral.
fn given(world: &World, p: &Pool, amount: u64) -> World {
    let mut world = world.clone();
    if amount > 0 { world.donate(p, "alice", false, amount); }
    world
}

/// The limits that the client signs are the ones that the program holds a redemption to, to the atom: all free,
/// and partly free, where the part is held to the limits scaled to it.
#[test]
fn the_program_holds_a_redemption_to_the_limits_of_the_client() {
    let (mut flat, p) = World::positioned(50_000_000);
    let ix = ix_token_transfer("carol", flat.shares(&p, "carol"), flat.shares(&p, "alice"), flat.held(&p, "carol"));
    flat.must(&[ix], &[&wallet("carol")]);
    let held = flat.held(&p, "alice");
    let all_free = Asked { slippage: 300, shares: held / 100, flags: 0 };
    let in_part = Asked { slippage: 300, shares: held, flags: TAKE_FREE };
    // A move of the mark with which the pool's unpaid gain is about `bps` of its money.
    let gaining = |bps: u64| {
        let gain = |price: u64| {
            let mut world = flat.clone();
            world.mark_to(&p, price);
            world.must(&[world.ix_settle_fees(&p)], &[]);
            world.priced_round(&p);
            world.refresh(&p, p.portfolio);
            (world.money(&p).profit, world.money(&p).equity(), world)
        };
        let (profit, equity, _) = gain(DOWN);
        let price = 50_000_000 - part(50_000_000 - DOWN, part(equity, bps, 10_000), profit);
        gain(price)
    };

    for a in [all_free, in_part] {
        // The payment: signed from a pool with more money, it asks more than this one pays.
        for slippage in if a.flags == 0 { vec![0, 300] } else { vec![300] } {
            let a = Asked { slippage, ..a };
            let from = |more: u64| signed(&given(&flat, &p, more), &p, a);
            let equity = flat.money(&p).equity();
            let most = equity / 10;
            let missed = first(0, most, |more| !ran(&flat, &p, a, from(more)).filled);
            let (met, over) = (ran(&flat, &p, a, from(missed - 1)), from(missed).0);
            assert!(met.filled && met.forfeit == 0, "{slippage}");
            assert_eq!(met.burned < a.shares, a.flags == TAKE_FREE);
            let asks = |least: u64| (u128::from(least) * u128::from(met.burned)).div_ceil(u128::from(a.shares));
            assert_eq!((asks(from(missed - 1).0), asks(over)), (u128::from(met.pay), u128::from(met.pay) + 1), "{slippage}");
        }
        // The unpaid gain: the pool gains, to just the part of the slippage.
        let (profit, equity, world) = gaining(310);
        let more = part(profit, 10_000, a.slippage) - equity;
        let executed = given(&world, &p, more);
        let from = |extra: u64| signed(&given(&flat, &p, more + extra), &p, a);
        let filled = first(0, equity / 50, |extra| ran(&executed, &p, a, from(extra)).filled);
        let (met, missed) = (ran(&executed, &p, a, from(filled)), ran(&executed, &p, a, from(filled - 1)));
        assert!(met.filled && !missed.filled && met.forfeit > 0, "{}", a.flags);
        assert_eq!(met.burned < a.shares, a.flags == TAKE_FREE);
        let allows = |most: u64| (u128::from(most) * u128::from(met.burned) / u128::from(a.shares)) as u64;
        assert_eq!((allows(from(filled).1), allows(from(filled - 1).1)), (met.forfeit, met.forfeit - 1), "{}", a.flags);
    }

    // No slippage: nothing of a gain is given up. The first size that would give up an atom waits.
    let (_, _, tiny) = gaining(1);
    let sized = |shares: u64| Asked { slippage: 0, shares, flags: 0 };
    let over = first(100_000, held / 100, |shares| !ran(&tiny, &p, sized(shares), signed(&flat, &p, sized(shares))).filled);
    for (shares, forfeit) in [(over - 1, 0), (over, 1)] {
        let got = ran(&tiny, &p, sized(shares), signed(&flat, &p, sized(shares)));
        assert_eq!((got.filled, got.forfeit), (forfeit == 0, forfeit));
    }

    // All of it: signed and executed with a gain, the request is filled, with no least payment.
    let (_, _, world) = gaining(600);
    for a in [all_free, in_part] {
        let a = Asked { slippage: 10_000, ..a };
        let limits = signed(&world, &p, a);
        assert_eq!(limits.0, 0);
        let got = ran(&world, &p, a, limits);
        assert!(got.filled && got.forfeit > 0, "{}", a.flags);
    }
}

/// The two numbers of `markSteps`, counted against the programs from a mark that moved in the slot before.
#[test]
fn the_mark_takes_as_many_cranks_as_the_client_says() {
    let (mut world, p) = World::positioned(50_000_000);
    world.priced_round(&p);
    world.next_round(&p, 51_000_000);
    world.crank(&p);
    assert!(world.mark(&p) > 50_000_000 && world.mark(&p) < 51_000_000, "a position holds the mark back");
    let steps = world.answer(&p, None, serde_json::json!({}), serde_json::json!({}))["steps"].clone();
    let counted = |between: u64| {
        let mut world = world.clone();
        (1..=20u64).find(|_| {
            let (slot, now) = world.now();
            world.clock(slot + between, now + 1);
            world.crank(&p);
            world.mark(&p) == 51_000_000
        }).expect("the mark reaches the price")
    };
    let (every_slot, a_slot_between) = (counted(1), counted(2));
    assert_eq!(steps["most"], every_slot, "{steps}");
    assert_eq!(steps["least"], a_slot_between, "{steps}");
    assert!(every_slot > a_slot_between);
}
