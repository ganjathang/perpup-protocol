// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What this line's side of the test does.

/// This line's programs and DEX join the platform, and its release becomes the Register's head.
/// The platform with this line's release on it.
pub struct Platform(World);

pub fn joined(sim: Sim) -> Platform {
    let mut world = World { sim };
    world.deploy(&[]);
    world.open_dex();
    world.release(wrapper());
    world.lookup_table_by(&operator());
    Platform(world)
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
    let g = world.graduation_of(site, 0);
    accepted(world, &g.ixs(), &[]);
    let bob = world.trader("bob", g.pool, 100_000_000);
    bob.trades(world, true, false, 1_000);
    g.pool.key
}

/// This Wrapper graduating mint B with another record in the place of its pool.
pub fn takes(platform: &Platform, record: Address) -> (bool, String) {
    let world = &platform.0;
    let mut g = world.graduation_of(site_b(), 0);
    g.graduate.accounts[1].pubkey = record;
    let out = send(&mut world.clone(), &[], &g.ixs());
    (out.accepted, out.program)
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
