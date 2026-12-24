// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Packet sizes and compute of the publisher's transactions, and the sizes and rent of the accounts.

const PACKET: usize = 1_232;
/// Default compute limit of one instruction.
const DEFAULT_COMPUTE: u64 = 200_000;

fn measurement_cases(s: &mut Suite) {
    s.group = "FEED-COMPUTE";
    fn measure(s: &mut Suite, world: &mut World, name: &str, proves: &str, ixs: &[Instruction]) {
        let row = s.case(world, name, proves, ixs, &[], Expect::Ok, "");
        row.measured = true;
        let (cu, bytes) = (row.out.own_cu, row.out.bytes);
        row.check(bytes <= PACKET, &format!("the transaction fits one packet ({bytes} of {PACKET} bytes)"))
            .check(cu <= DEFAULT_COMPUTE, "the instruction needs no raised compute limit");
    }
    fn measure_publisher(s: &mut Suite, world: &mut World, name: &str, proves: &str, ixs: &[Instruction]) {
        let price = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[3][..], &1_000u64.to_le_bytes()].concat() };
        let mut priced = ixs.to_vec();
        priced.insert(1, price);
        measure(s, &mut world.clone(), &format!("{name} with a compute price"), "Packet size with both compute budget instructions", &priced);
        measure(s, world, name, proves, ixs);
    }
    let r = vector_round();
    let base = vector_world();
    let mut world = base.clone();
    let mut first = vec![compute_limit(200_000)];
    let ixs = world.observation(feed(), &r, 0);
    first.extend([ixs[0].clone(), ixs[1].clone()]);
    // The verification has to stand directly before Observe.
    measure_publisher(s, &mut world, "transaction of one observation that creates its record", "One observation with its signature fits one packet", &first);
    let newer = vector_round().with(|r| r.obs_time += 1);
    let ixs = world.observation(feed(), &newer, 0);
    measure_publisher(s, &mut world, "transaction of one observation into an existing record", "The steady state of the publisher", &[compute_limit(200_000), ixs[0].clone(), ixs[1].clone()]);
    let mut world = base.clone();
    world.observe(feed(), &r);
    for unit in [-4, -3, -2, 0] { world.init_price(feed(), token(), unit); }
    let publish = |units: &[i8]| -> Vec<Instruction> {
        [compute_limit(400_000), ix_aggregate(feed(), &r, None)].into_iter().chain(units.iter().map(|u| ix_publish(feed(), token(), *u))).collect()
    };
    measure_publisher(s, &mut world.clone(), "transaction of a two-hop aggregation and one price account", "The usual packet of a mint with one unit", &publish(&[-4]));
    measure_publisher(s, &mut world.clone(), "transaction of a two-hop aggregation and two price accounts", "Aggregate and Publish fit one packet", &publish(&[-4, -3]));
    measure_publisher(s, &mut world.clone(), "transaction of a two-hop aggregation and four price accounts", "Four markets of a mint are served in one packet", &publish(&[-4, -3, -2, 0]));

    let mut direct_world = World::ready();
    let d = direct();
    direct_world.observe(feed(), &d);
    measure(s, &mut direct_world.clone(), "Aggregate of a direct first round", "Compute without a WSOL conversion", &[ix_aggregate(feed(), &d, None)]);
    let mut follower = World::followed();
    let next = e4(50_000_000, 998);
    let ix = follower.hand(&next, 1_000);
    measure(s, &mut follower, "Aggregate of a successor that reads its predecessor", "Compute with the derivation of the predecessor's address", &[ix]);

    let mut sizes = World::holding(&d, NOW);
    sizes.init_price(feed(), token(), 0);
    let row = s.accepted(&mut sizes, "account sizes and rent", "Sizes and rent-exempt minimum of the three account types", ix_publish(feed(), token(), 0), &[]);
    row.measured = true;
    for (name, k, size) in [("record", record_key(feed(), token(), 1, &[1; 32]).0, 192), ("mintReference", ref_key(feed(), token()).0, 224), ("priceAccount", price_key(feed(), token(), 0).0, 304)] {
        row.check(sizes.data(k).len() == size, &format!("{name} has {size} bytes")).metric(&format!("{name}Lamports"), sizes.lamports(k));
    }
}
