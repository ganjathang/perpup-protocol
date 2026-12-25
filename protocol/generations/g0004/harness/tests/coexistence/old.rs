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
pub fn takes(sim: &Sim, record: Address) -> (bool, String) {
    let world = World { sim: sim.clone() };
    let mut ix = world.ix_request_deposit(&Pool::new(site_a(), 1), &deposit("alice", 25 * USDC));
    ix.accounts[1].pubkey = record;
    let out = send(&mut world.clone(), &[&wallet("alice")], &[ix]);
    (out.accepted, out.program)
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

fn refusals(world: &World, slot: Address, curve: Address) -> [(bool, String, String); 2] {
    // ClearRecommendation with another slot, and a purchase on another curve.
    let clear = Instruction { program_id: register(), accounts: vec![rs(operator().pubkey()), r(config_key()), w(slot)], data: vec![12] };
    let mut buy = ix_buy(world, &site_a(), "alice", 1_000_000);
    let at_curve = buy.accounts.iter().position(|a| a.pubkey == site_a().key).unwrap();
    buy.accounts[at_curve].pubkey = curve;
    [(clear, operator()), (buy, wallet("alice"))].map(|(ix, signer)| {
        let out = send(&mut world.clone(), &[&signer], &[ix]);
        (out.accepted, out.program, out.error)
    })
}

pub fn refuses(sim: &Sim, slot: Address, curve: Address) -> [(bool, String, String); 2] {
    refusals(&World { sim: sim.clone() }, slot, curve)
}

impl World {
    /// The release the pool graduated into, as its record names it.
    fn head_of(&self, p: &Pool) -> Address { key_at(&self.data(p.key), 432) }
}
