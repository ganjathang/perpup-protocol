// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What this line's side of the test does.

/// This line's Register, Curve, programs and DEX join the platform, and its release is its Register's head.
/// The platform with this line's release on it.
pub struct Platform(World, Option<World>);

pub fn joined(sim: Sim) -> Platform {
    let mut world = World { sim };
    for (id, role) in [(register(), "REGISTER"), (curve_program(), "CURVE")] {
        world.sim.add_program(id, &program_bytes(role));
    }
    let initialize = ix_initialize(&world, TARGET, FEE_BPS);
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
    let accounts = [release, price_key(p.site.mint, p.unit), record, dex(), vault(), p.market, p.portfolio, p.matcher, p.adapter, ref_key(p.site.mint),
        p.deposit_escrow, p.share_escrow, p.release_escrow, p.fee_escrow];
    // The Curve's mint and epoch, from which the pool's address follows, and the length of the bumps.
    let mut data = vec![0u8; 240];
    put(&mut data, 25, site_b().mint.as_ref());
    put(&mut data, 121, &site_b().epoch.to_le_bytes());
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
