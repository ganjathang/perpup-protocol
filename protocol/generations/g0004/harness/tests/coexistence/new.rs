// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What this line's side of the test does.

/// This line's Register, Curve, programs and DEX join the platform, and its release is its Register's head.
/// The platform with this line's release on it.
pub struct Platform(World, Option<World>);

pub fn joined(sim: Sim) -> Platform {
    let mut world = World { sim };
    for (id, role) in [(register(), "REGISTER"), (curve_program(), "CURVE"), (feed(), "PRICE")] {
        world.sim.add_program(id, &program_bytes(role));
    }
    let initialize = ix_initialize(&world);
    world.must(&[initialize], &[&bootstrap()]);
    world.deploy(&[]);
    world.open_dex();
    world.release(wrapper());
    world.lookup_table_by(&operator());
    Platform(world, None)
}

/// Mint B's curve opens under this release, fills, reserves and graduates, and a taker trades against the pool.
pub fn starts_a_market(platform: &mut Platform) -> Address {
    let world = &mut platform.0;
    let site = site_b();
    world.bound(&site);
    world.complete(&site);
    let reserve = world.ix_reserve(&site, 0);
    accepted(world, &[reserve], &[]);
    world.pass(1);
    platform.1 = Some(world.clone());
    let g = world.graduation_of(site, 0);
    accepted(world, &g.ixs(), &[]);
    let bob = world.trader("bob", g.pool, 100_000_000);
    bob.trades(world, true, false, 1_000);
    g.pool.key
}

/// This Wrapper graduating mint B, from the state before it did, with another record in the place of its pool.
pub fn takes(platform: &Platform, record: Address) -> (bool, String, String) {
    let world = platform.1.as_ref().unwrap();
    let mut g = world.graduation_of(site_b(), 0);
    let own = send(&mut world.clone(), &[], &g.ixs());
    assert!(own.accepted, "this line's own pool: {} from {}", own.error, own.program);
    g.graduate.accounts[1].pubkey = record;
    let out = send(&mut world.clone(), &[], &g.ixs());
    (out.accepted, out.program, out.error)
}

/// AssertGraduationV1 of this Verifier with another record in the place of its pool.
pub fn asserts(platform: &Platform, record: Address) -> (bool, String, String) {
    let world = &platform.0;
    let p = Pool::new(site_b(), 0);
    let release = key_at(&world.data(p.key), 432);
    let accounts = [release, price_key(p.site.mint, p.unit), record, dex(), vault(), p.market, p.portfolio, p.matcher, p.adapter,
        p.deposit_escrow, p.share_escrow, p.release_escrow, p.fee_escrow];
    // The curve's address and epoch, from which the pool's address follows, and the length of the bumps.
    let mut data = vec![0u8; 281];
    put(&mut data, 57, site_b().key.as_ref());
    put(&mut data, 121, &site_b().epoch.to_le_bytes());
    // the length of the bumps
    data[229] = 10;
    let out = send(&mut world.clone(), &[], &[Instruction { program_id: verifier(), accounts: accounts.map(r).to_vec(), data }]);
    (out.accepted, out.program, out.error)
}

pub fn sim(platform: &Platform) -> Sim { platform.0.sim.clone() }

pub fn opens_mint_a(platform: &mut Platform) { platform.0.run(|w| step_open_at(w, &site_a())); }

pub fn refuses(platform: &Platform, slot: Address, curve: Address) -> [(bool, String, String); 2] {
    refusals(&platform.0, &site_a(), slot, curve)
}

/// The mint slot and the curve of mint A in this line's Register and Curve.
pub fn records() -> (Address, Address) { (slot_key(site_a().offer), site_a().key) }

/// The first opening of another coin, which creates its slot, and a purchase on the funding curve of `own_site` are taken;
/// the same two with `slot` and `curve` in the places of the slot and the curve are returned.
fn refusals(world: &World, own_site: &Site, slot: Address, curve: Address) -> [(bool, String, String); 2] {
    let mut funded = world.clone();
    let open = ix_open(&mut funded, &Site::new("mint C", 0));
    let at_slot = open.accounts.iter().position(|a| a.pubkey == slot_key(Site::new("mint C", 0).offer)).unwrap();
    funded.share_account("alice", world.curve(own_site).key(crv::SHARES));
    let world = &funded;
    let buy = ix_buy(world, own_site, "alice", 1_000_000);
    let at_curve = buy.accounts.iter().position(|a| a.pubkey == own_site.key).unwrap();
    [(open, at_slot, slot, opener()), (buy, at_curve, curve, wallet("alice"))].map(|(mut ix, at, other, signer)| {
        let own = send(&mut world.clone(), &[&signer], &[ix.clone()]);
        assert!(own.accepted, "its own record: {} from {}", own.error, own.program);
        ix.accounts[at].pubkey = other;
        let out = send(&mut world.clone(), &[&signer], &[ix]);
        (out.accepted, out.program, out.error)
    })
}

/// Mint A graduates on this line as well.
pub fn graduates_mint_a(platform: &mut Platform) {
    let world = &mut platform.0;
    let site = site_a();
    // The released line has opened the FEED's accounts of the mint; this line's curve needs a price of now.
    world.run(|w| step_open_at(w, &site));
    world.run(|w| step_buy(w, &site, "alice", 10_000_000));
    world.pass(61);
    world.round_at(&site, 5_000_000);
    world.publish(&site);
    world.complete(&site);
    let reserve = world.ix_reserve(&site, 0);
    accepted(world, &[reserve], &[]);
    world.pass(1);
    let g = world.graduation_of(site, 0);
    accepted(world, &g.ixs(), &[]);
}

impl Platform {
    pub fn adopt(&mut self, sim: Sim) { self.0.sim = sim; }
    pub fn sim_of(&self) -> Sim { self.0.sim.clone() }
    /// The shares that `paid` gets in a pool without a position: the least to accept, and what the pool will mint.
    pub fn quote_shares(&self, paid: u64) -> (u64, u64) {
        let (world, p) = (&self.0, Pool::new(site_a(), 0));
        let supply = u64_at(&world.data(key_at(&world.data(p.key), 80)), 36);
        let base = world.word(p.portfolio, 104) + world.word(p.market, 392);
        let shares = (u128::from(paid) * u128::from(supply) / u128::from(base)) as u64;
        (shares, shares)
    }
    /// The deposit the client builds, and its execution at a later price. Returns the shares minted and the USDC gone.
    pub fn deposits(&mut self, user: &str, amount: u64, min_out: u64) -> (u64, u64) {
        let p = Pool::new(site_a(), 0);
        let share_mint = key_at(&self.0.data(p.key), 80);
        let shares = shares_of(user, share_mint);
        self.0.share_account(user, share_mint);
        let (held, cash) = (self.0.tokens(shares), self.0.tokens(quote_of(user)));
        self.sends(user, "request-deposit", serde_json::json!({ "amount": amount.to_string(), "minOut": min_out.to_string(), "maxLoss": u64::MAX.to_string(), "nonce": 1 }));
        self.priced_again(&p);
        self.sends(user, "execute", serde_json::json!({ "nonce": 1 }));
        (self.0.tokens(shares) - held, cash - self.0.tokens(quote_of(user)))
    }
}

impl Platform {
    /// The same price once more, taken by the market: a request made before it can be executed.
    fn priced_again(&mut self, p: &Pool) {
        let world = &mut self.0;
        let key = price_key(p.site.mint, p.unit);
        let price = world.word(key, 73);
        world.pass(4);
        let round = Round { unit: p.unit, ..world.round(p.site.mint, p.unit, price) };
        world.deliver(&round);
        let record = Instruction { program_id: adapter_program(), data: vec![2, 1], accounts: vec![w(p.adapter), r(key)] };
        let crank = Instruction { program_id: adapter_program(), data: vec![1], accounts: vec![r(p.adapter), w(p.market), r(p.oracle), r(core())] };
        world.publish_round(p.site.mint, p.unit);
        accepted(world, &[record, crank], &[]);
    }
    #[track_caller]
    fn sends(&mut self, user: &str, command: &str, mut args: serde_json::Value) {
        let world = &self.0;
        let site = serde_json::json!({ "register": register().to_string(), "curve": curve_program().to_string(), "wrapper": wrapper().to_string(), "core": core().to_string(),
            "adapterProgram": adapter_program().to_string(), "matcherProgram": matcher_program().to_string(), "dex": dex().to_string(),
            "vault": vault().to_string(), "quoteMint": quote().to_string(), "tokenProgram": TOKEN.to_string(), "mint": site_a().mint.to_string(),
            "epoch": site_a().epoch, "terms": OFFER.named(site_a().mint) });
        let p = Pool::new(site_a(), 0);
        args["userQuote"] = quote_of(user).to_string().into();
        args["userShares"] = shares_of(user, key_at(&world.data(p.key), 80)).to_string().into();
        let (slot, now) = world.now();
        let (rent_base, rent_per_byte) = world.rent_terms();
        let node = client::Node { slot, now, rent_base, rent_per_byte };
        let built = client::command(&world.sim, node, &site, &wallet(user), command, &args);
        let out = send_by(&mut self.0, &wallet(user), &[], &[vec![compute_limit(1_400_000)], built].concat());
        assert!(out.accepted, "newer {user} {command}: {} from {}", out.error, out.program);
    }
}
