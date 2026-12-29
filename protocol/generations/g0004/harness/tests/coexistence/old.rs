// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the released line's side of the test does.

const ROLES: &[(&str, &str)] = &[("WRAPPER", "G3_WRAPPER"), ("VERIFIER", "G3_VERIFIER"), ("CORE", "G3_CORE"), ("ADAPTER", "G3_ADAPTER"), ("MATCHER", "G3_MATCHER")];

/// Release 1 is the released line's, and mint A's market has graduated into it.
pub fn graduated() -> (Sim, Address) {
    let recorded: serde_json::Value = serde_json::from_str(include_str!("../../../../g0003/harness/candidates/graduation.sha256.json")).unwrap();
    for (name, role) in ROLES {
        let digest: String = Sha256::digest(elf(role)).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(recorded["sha256"][name.to_lowercase()].as_str(), Some(digest.as_str()), "{role} is not the released program");
    }
    let mut world = World::programs(ROLES).started(TARGET).full_at(&site_a());
    let g = world.graduation();
    world.must(&g.ixs(), &[]);
    (world.sim, g.pool.key)
}

/// A deposit is requested and executed, so shares are minted by the released Wrapper against its Core.
pub fn deposit_works(sim: Sim) -> Sim {
    let mut world = World { sim };
    let p = Pool::new(site_a(), 1);
    let d = deposit("alice", 25 * USDC);
    world.share_account(d.user, world.share_mint(&p));
    world.pass(1);
    world.next_round(&p, world.shown(&p));
    world.crank(&p);
    let request = world.deposits(&p, &d);
    world.pass(1);
    world.next_round(&p, world.shown(&p));
    world.crank(&p);
    let before = world.tokens(world.shares(&p, d.user));
    let execute = world.ix_execute(&p, keeper().pubkey(), request);
    world.must(&[compute_limit(1_400_000), execute], &[]);
    assert!(world.tokens(world.shares(&p, d.user)) > before, "shares were minted");
    world.sim
}

/// The released Wrapper is handed another record in the place of its pool; returns what refused it.
pub fn takes(sim: &Sim, record: Address) -> (bool, String, String) {
    let world = World { sim: sim.clone() };
    let mut ix = world.ix_request_deposit(&Pool::new(site_a(), 1), &deposit("alice", 25 * USDC));
    let own = send(&mut world.clone(), &[&wallet("alice")], &[ix.clone()]);
    assert!(own.accepted, "the released line's own pool: {} from {}", own.error, own.program);
    ix.accounts[1].pubkey = record;
    let out = send(&mut world.clone(), &[&wallet("alice")], &[ix]);
    (out.accepted, out.program, out.error)
}

/// AssertGraduationV1 of the released Verifier with another record in the place of its pool.
pub fn asserts(sim: &Sim, record: Address) -> (bool, String, String) {
    let world = World { sim: sim.clone() };
    let p = Pool::new(site_a(), 1);
    let accounts = [world.head_of(&p), p.price(), record, dex(), vault(), p.market, p.portfolio, p.matcher, p.adapter, p.reference(), p.deposit_escrow, p.share_escrow,
        p.release_escrow, p.fee_escrow];
    // The Curve's mint and epoch, from which the pool's address follows, and the length of the bumps.
    let mut data = vec![0u8; 240];
    put(&mut data, 25, site_a().mint.as_ref());
    put(&mut data, 121, &site_a().epoch.to_le_bytes());
    data[229] = 10;
    let out = send(&mut world.clone(), &[], &[Instruction { program_id: verifier(), accounts: accounts.map(r).to_vec(), data }]);
    (out.accepted, out.program, out.error)
}

/// The mint slot and the curve of mint A in this line's Register and Curve.
pub fn records() -> (Address, Address) { (slot_key(site_a().mint), site_a().key) }

/// ClearRecommendation of `own_site`'s slot and a purchase on its funding curve are taken; the same two with `slot`
/// and `curve` in their places are returned.
fn refusals(world: &World, own_site: &Site, slot: Address, curve: Address) -> [(bool, String, String); 2] {
    let clear = Instruction { program_id: register(), accounts: vec![rs(operator().pubkey()), r(config_key()), w(slot_key(own_site.mint))], data: vec![12] };
    let mut funded = world.clone();
    funded.share_account("alice", world.curve(own_site).key(crv::SHARES));
    let world = &funded;
    let buy = ix_buy(world, own_site, "alice", 1_000_000);
    let at_curve = buy.accounts.iter().position(|a| a.pubkey == own_site.key).unwrap();
    [(clear, 2, slot, operator()), (buy, at_curve, curve, wallet("alice"))].map(|(mut ix, at, other, signer)| {
        let own = send(&mut world.clone(), &[&signer], &[ix.clone()]);
        assert!(own.accepted, "its own record: {} from {}", own.error, own.program);
        ix.accounts[at].pubkey = other;
        let out = send(&mut world.clone(), &[&signer], &[ix]);
        (out.accepted, out.program, out.error)
    })
}

/// Mint A has graduated on the released line, so mint B's curve is opened for the control.
pub fn refuses(sim: &Sim, slot: Address, curve: Address) -> [(bool, String, String); 2] {
    let mut world = World { sim: sim.clone() };
    world.run(|w| step_open_at(w, &site_b()));
    refusals(&world, &site_b(), slot, curve)
}

impl World {
    /// The release the pool graduated into, as its record names it.
    fn head_of(&self, p: &Pool) -> Address { key_at(&self.data(p.key), 432) }
}

/// The released pool of mint A as the move finds it: Alice has locked shares and a receipt beside her unlocked
/// shares, and the market is flat again.
pub struct Released { world: World, pool: Pool }

/// Nonce of the receipt: a deposit that was returned and not collected.
const RECEIPT: u32 = 101;
const LOCK_LOT: u32 = 7;

pub fn locks_and_returns(sim: Sim) -> Released { locks(sim, true) }

/// The same, with Tom's position left open where `flat` is false: the locked shares cannot be paid yet.
fn locks(sim: Sim, flat: bool) -> Released {
    let mut world = World { sim };
    let p = Pool::new(site_a(), 1);
    world.trader("tom", 1_000 * USDC);
    world.pass(1);
    world.next_round(&p, world.shown(&p));
    world.crank(&p);
    let quantity = world.largest(&p);
    world.trade(&p, "tom", true, quantity);
    // Most of Alice's shares: more than the free money pays, so the rest is locked.
    let q = redemption("alice", world.tokens(world.shares(&p, "alice")) * 3 / 4);
    let request = world.redeems(&p, &q);
    world.priced(&p);
    world.executes(&p, request);
    assert!(world.u(p.lot(at("alice"), LOCK_LOT).0, 96) > 0, "nothing was locked");
    // Alice asks for more shares than a deposit can give, into an account that is closed by then: a receipt.
    let d = Deposit { min_out: MAX, ..deposit("alice", 10 * USDC) };
    world.share_account(d.user, world.share_mint(&p));
    let request = world.deposits(&p, &d);
    let token = quote_of("alice");
    let kept = world.sim.get_account(&token).unwrap();
    world.sim.set_account(token, Account { lamports: kept.lamports, data: vec![], owner: kept.owner, executable: false, rent_epoch: kept.rent_epoch });
    world.priced(&p);
    world.executes(&p, request);
    world.sim.set_account(token, kept);
    assert!(world.u(p.request(at("alice"), RECEIPT).0, 184) > 0, "no receipt");
    if flat { world.trade(&p, "tom", false, quantity); }
    Released { world, pool: p }
}

/// `shares` of `total` out of `money`, rounded down.
fn part(shares: u64, money: u64, total: u64) -> u64 { (u128::from(shares) * u128::from(money) / u128::from(total)) as u64 }

impl World {
    /// A price published now and taken by the market, so that a request made before it can be executed.
    fn priced(&mut self, p: &Pool) {
        self.pass(1);
        self.market_at(p, self.shown(p));
    }
    fn largest(&self, p: &Pool) -> u64 { self.u(key_at(&self.data(p.portfolio), 112), 400) / 2 }
}

impl Released {
    fn site(&self) -> serde_json::Value {
        serde_json::json!({ "register": register().to_string(), "curve": curve_program().to_string(), "wrapper": wrapper().to_string(), "core": core().to_string(),
            "adapterProgram": adapter_program().to_string(), "matcherProgram": matcher_program().to_string(), "dex": dex().to_string(),
            "vault": vault().to_string(), "quoteMint": quote().to_string(), "tokenProgram": TOKEN.to_string(), "mint": site_a().mint.to_string(),
            "epoch": site_a().epoch })
    }
    fn command(&self, user: &str, command: &str, mut args: serde_json::Value) -> Vec<Instruction> {
        let (slot, now) = self.world.now();
        let (rent_base, rent_per_byte) = self.world.rent_terms();
        args["userQuote"] = quote_of(user).to_string().into();
        args["userShares"] = self.world.shares(&self.pool, user).to_string().into();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        client::command(&self.world.sim, node, &self.site(), &wallet(user), command, &args)
    }
    #[track_caller]
    fn sends(&mut self, user: &str, command: &str, args: serde_json::Value) {
        let ixs = [vec![compute_limit(1_400_000)], self.command(user, command, args)].concat();
        let out = send_by(&mut self.world, &wallet(user), &[], &ixs);
        assert!(out.accepted, "released {user} {command}: {} from {}", out.error, out.program);
    }
    /// The next step and number that the client's status tells of the user's pending redemption.
    fn request_told(&self, user: &str) -> String {
        let (slot, now) = self.world.now();
        let (rent_base, rent_per_byte) = self.world.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        let told = client::ask(&self.world.sim, node, &self.site(), &wallet(user), None, &serde_json::json!({}));
        let row = told["holdings"].as_array().and_then(|rows| rows.iter().find(|h| h["holding"] == "redemption request" && h["state"] == "pending request"));
        let row = row.unwrap_or_else(|| panic!("{told}"));
        format!("{} {}", row["send"].as_str().unwrap_or("-"), row["nonce"])
    }
    pub fn cash(&self, user: &str) -> u64 { self.world.tokens(quote_of(user)) }
    /// The user's locked shares and the receipt, byte for byte.
    pub fn kept(&self, user: &str) -> (u64, Vec<u8>, Vec<u8>) {
        let p = &self.pool;
        (self.world.u(p.key, pol::LOCKED), self.world.data(p.lot(at(user), LOCK_LOT).0), self.world.data(p.request(at(user), RECEIPT).0))
    }
    /// Every unlocked share for at least the holder's part of the pool's money. Returns what was paid.
    pub fn redeems(&mut self, user: &str) -> u64 {
        let p = self.pool;
        let shares = self.world.tokens(self.world.shares(&p, user));
        let total = u64_at(&self.world.data(self.world.share_mint(&p)), 36) + self.world.u(p.key, pol::LOCKED);
        let least = part(shares, self.world.u(p.portfolio, pfl::CAPITAL), total);
        assert!(least > 0);
        let cash = self.cash(user);
        // The released line's figures are told to a holder who names no bound.
        let args = serde_json::json!({ "userQuote": quote_of(user).to_string(), "userShares": self.world.shares(&p, user).to_string() });
        let (slot, now) = self.world.now();
        let (rent_base, rent_per_byte) = self.world.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        let told = client::ask(&self.world.sim, node, &self.site(), &wallet(user), Some("request-redeem"), &args);
        assert!(told["error"].as_str().is_some_and(|e| e.contains("would pay")), "{told}");
        // No lock: what the pool cannot pay in full comes back whole.
        self.sends(user, "request-redeem", serde_json::json!({ "minOut": least.to_string(), "maxForfeit": u64::MAX.to_string(), "nonce": 1 }));
        // Status of the released line names the request, and recommends executing it only once it can happen.
        assert_eq!(self.request_told(user), "- 1");
        self.world.priced(&p);
        assert_eq!(self.request_told(user), "execute 1");
        // The one request that is pending needs no number.
        self.sends(user, "execute", serde_json::json!({}));
        let paid = self.cash(user) - cash;
        assert!(paid >= least && self.world.tokens(self.world.shares(&p, user)) == 0, "{paid} {least}");
        paid
    }
    fn told(&self, user: &str) -> Vec<serde_json::Value> {
        let (slot, now) = self.world.now();
        let (rent_base, rent_per_byte) = self.world.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        let told = client::ask(&self.world.sim, node, &self.site(), &wallet(user), None, &serde_json::json!({}));
        told["holdings"].as_array().unwrap_or_else(|| panic!("{told}")).clone()
    }
    /// The released market is left without a price; the user does what status says of the pool shares until none are left.
    pub fn ends(&mut self, user: &str) {
        let (slot, now) = self.world.now();
        self.world.clock(slot + 9_001, now + generation_4_harness::seconds_of(9_001));
        let cash = self.cash(user);
        let mut done = vec![];
        let mut closed = false;
        for _ in 0..12 {
            let rows = self.told(user);
            let Some(row) = rows.iter().find(|h| h["holding"] == "pool shares") else { break };
            let command = row["send"].as_str().unwrap_or_else(|| panic!("stuck after {done:?}: {row}")).to_string();
            // Core closes the market before the holder redeems: the next status has to lead on all the same.
            if command == "redeem" && !closed {
                self.closes_market(user);
                closed = true;
                continue;
            }
            if command == "redeem" {
                assert!(row["state"].as_str().is_some_and(|state| state.ends_with("gone")), "{row}");
                let pays = self.preview(user);
                let before = self.cash(user);
                self.sends(user, &command, serde_json::json!({ "minOut": pays.to_string() }));
                assert_eq!(self.cash(user) - before, pays, "the figure told and the money paid");
            } else {
                let portfolio = if matches!(command.as_str(), "clear" | "claim") { row["portfolio"].clone() } else { serde_json::Value::Null };
                self.sends(user, &command, if portfolio.is_null() { serde_json::json!({}) } else { serde_json::json!({ "portfolio": portfolio }) });
            }
            done.push(command);
        }
        assert_eq!(done.first().map(String::as_str), Some("wind-down"), "{done:?}");
        assert_eq!(done.last().map(String::as_str), Some("redeem"), "{done:?}");
        assert!(done.contains(&"settle-locked".to_string()), "{done:?}");
        assert!(self.cash(user) > cash);
    }
    fn closes_market(&mut self, by: &str) {
        let mut ix = self.world.ix_close_market(&self.pool, wallet(by).pubkey());
        ix.accounts[1].pubkey = wallet(by).pubkey();
        let out = send_by(&mut self.world, &wallet(by), &[], &[ix]);
        assert!(out.accepted, "Core does not close the released market: {} from {}", out.error, out.program);
    }
    /// What the client says a redemption pays, asked without a least payment.
    fn preview(&self, user: &str) -> u64 {
        let (slot, now) = self.world.now();
        let (rent_base, rent_per_byte) = self.world.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        let told = client::ask(&self.world.sim, node, &self.site(), &wallet(user), Some("redeem"), &serde_json::json!({}));
        let figure = told["error"].as_str().and_then(|error| error.split(" pay ").nth(1)).unwrap_or_else(|| panic!("{told}"));
        figure.parse().unwrap_or_else(|_| panic!("{told}"))
    }
    pub fn sim(&self) -> Sim { self.world.sim.clone() }
    pub fn takes_over(&mut self, sim: Sim) { self.world.sim = sim; }
}
