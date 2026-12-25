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
    /// The same with further questions: `clock` for a settlement, `redeem` of a resolved market, `last`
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
    let (base, per_byte) = world.rent_terms();
    let join = Deposit { min_out: 3, nonce: 7, ..deposit("carol", 5 * USDC) };
    let leave = Redemption { min_out: 2, lot: 4, nonce: 8, max_forfeit: 9, flags: ACCEPT_ZERO, ..redemption("carol", world.held(&p, "carol")) };
    let built_ones = world.asked(&p, None, serde_json::json!({
        "deposit": ["requestDeposit", { "user": user, "userQuote": quote_account, "userShares": share_account, "amount": join.amount.to_string(), "minOut": "3",
            "nonce": 7, "fund": world.rent(208).to_string() }],
        "redeem": ["requestRedeem", { "user": user, "userQuote": quote_account, "userShares": share_account, "shares": leave.shares.to_string(), "minOut": "2",
            "flags": leave.flags, "lot": 4, "nonce": 8, "maxForfeit": "9", "rentBase": base.to_string(), "rentPerByte": per_byte.to_string() }],
        "fees": ["settleFees", {}],
        "claim": ["claimFees", { "treasury": treasury().to_string() }],
        "settle": ["settleLocked", { "payer": opener().pubkey().to_string(), "lockEpoch": "0", "fund": world.rent(32).to_string() }],
        "collect": ["collectLocked", { "holder": user, "holderQuote": quote_account, "epoch": "0", "lot": 4 }],
        "resolved": ["redeemResolved", { "holder": user, "holderShares": share_account, "holderQuote": quote_account, "shares": "11", "minOut": "0", "flags": 1 }],
        "orphan": ["recoverOrphan", {}],
    }))["built"].clone();
    for (name, own) in [("deposit", world.ix_request_deposit(&p, &join)), ("redeem", world.ix_request_redeem(&p, &leave)), ("fees", world.ix_settle_fees(&p)),
                        ("claim", world.ix_claim_fees(&p)), ("settle", world.ix_settle_locked(&p)), ("collect", world.ix_collect_locked(&p, "carol", 0, 4)),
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
/// one with locked shares: the program moves exactly what the client said.
#[test]
fn the_client_predicts_what_the_program_does() {
    let flat = World::graduated();
    let gaining = World::positioned(DOWN);
    let mut locked = World::positioned(50_000_000);
    let request = locked.0.requests_redemption(&locked.1, &redemption("carol", locked.0.held(&locked.1, "carol")));
    locked.0.priced_round(&locked.1);
    locked.0.executes(&locked.1, request);
    let mut draw = Draw(0x9e37_79b9_7f4a_7c15);
    let (mut deposits, mut redemptions, mut returned) = (0, 0, 0);
    for (state, (world, p)) in [flat, gaining, locked].iter().enumerate() {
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
                let flags = [ACCEPT_ZERO, 0, ACCEPT_ZERO | NO_LOCK, ACCEPT_ZERO][(case / 2 % 4) as usize];
                let max_forfeit = if case % 5 == 0 { draw.below(1_000) } else { MAX };
                let min_out = if case == 7 { u64::MAX } else { 0 };
                world.requests_redemption(p, &Redemption { min_out, flags, max_forfeit, lot: 100 + case, nonce: 200 + case, ..redemption("alice", shares) })
            };
            world.priced_round(p);
            world.refresh(p, p.portfolio);
            let told = world.asked(p, Some(request), serde_json::json!({}))["outcome"].clone();
            let (cash, mine, total) = (world.tokens(quote_of("alice")), world.held(p, "alice"), world.total(p));
            world.executes(p, request);
            let (cash, mine) = (world.tokens(quote_of("alice")) - cash, world.held(p, "alice") - mine);
            let what = format!("state {state}, case {case}: {told}");
            if kind == 0 {
                assert_eq!((mine, cash), (number(&told["minted"]), number(&told["returned"])), "{what}");
                deposits += 1;
            } else if told["returned"].as_bool().unwrap() {
                assert_eq!((cash, world.total(p)), (0, total), "{what}");
                assert!(mine > 0, "{what}");
                returned += 1;
            } else {
                assert_eq!((cash, mine), (number(&told["pay"]), 0), "{what}");
                assert_eq!(total - world.total(p), number(&told["paid"]), "{what}");
                redemptions += 1;
            }
        }
    }
    assert!(deposits == 24 && redemptions >= 8 && returned >= 4, "{deposits} {redemptions} {returned}");
}

/// The payment of a locked cohort, told while the pool's position is closed and fees wait to be settled.
#[test]
fn the_client_predicts_the_cohort_and_a_resolved_redemption() {
    let (mut world, p) = World::positioned(50_000_000);
    let request = world.requests_redemption(&p, &redemption("carol", world.held(&p, "carol")));
    world.priced_round(&p);
    world.executes(&p, request);
    assert!(world.u(p.key, pol::LOCKED) > 0);
    world.closes(&p);
    world.priced_round(&p);
    world.refresh(&p, p.portfolio);
    let told = world.answer(&p, None, serde_json::json!({}), serde_json::json!({ "clock": world.clock_asked() }));
    assert!(told["settlement"]["waits"].is_null(), "{told}");
    let release = world.tokens(p.release_escrow);
    let ix = world.ix_settle_locked(&p);
    world.ok("SettleLocked", ix, &[&opener()]);
    assert_eq!(world.tokens(p.release_escrow) - release, number(&told["settlement"]["payment"]));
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
