// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// GRAD-COMPUTE: the units of a complete graduation. They depend on the mint only through the bumps
// the Verifier has to try, so real graduations fix the base and the price per tried bump, and the
// distribution over many mints follows from their addresses alone.

const UNITS_PER_TRY: u64 = 1_500;
const SAMPLE: u32 = 5_000;
const TARGET_UNITS: u64 = 400_000;
const TRANSACTION_LIMIT: u64 = 1_400_000;
/// What a client asks for besides the tried bumps: a base that no case of `GRAD-BASE` exceeds, and a
/// margin (sources/verifier/README.md).
const HIGHEST_BASE: u64 = 101_574;
const BASE_MARGIN: u64 = 10_000;

fn recommended(tried: u64) -> u64 { HIGHEST_BASE + BASE_MARGIN + UNITS_PER_TRY * tried }

fn compute_cases(s: &mut Suite) {
    s.group = "GRAD-COMPUTE";
    let world = World::ready();
    let g = world.graduation();
    let mut done = world.clone();
    let units = send(&mut done, &[], &g.ixs()).cu;
    for (name, limit, program) in [("one unit fewer than needed", units as u32 - 1, "Curve"), ("half the units", units as u32 / 2, "Core")] {
        let low = Graduation { limit, ..g.clone() };
        let mut world = world.clone();
        s.case(&mut world, name, "Exhaustion undoes everything", &low.ixs(), &[], Expect::Runtime(program, "ProgramFailedToComplete"), "the compute limit is reached");
        s.graduates(&mut world, &format!("retry after {name}"), "The same graduation with a higher limit succeeds afterwards", &g, 50_000_000, 2 * DEPTH);
    }
    let exact = Graduation { limit: units as u32, ..g.clone() };
    let row = s.graduates(&mut world.clone(), "a limit of exactly the units used", "The measured units are the units needed", &exact, 50_000_000, 2 * DEPTH);
    let depth = row.out.max_invoke_depth;
    row.metric("maxInvokeDepth", depth).check(depth == 3, &format!("the largest invocation depth is 3 (got {depth})"));

    distribution(s);
    base_cases(s);
    overtaken_compute_cases(s);
}

/// The units over many mints, calculated from their addresses; 12 of them graduate for real, and so
/// does the one with the most tried bumps.
fn distribution(s: &mut Suite) {
    let fund = |name: &str| {
        let mint = named(name);
        let mut world = World::with_head(&[]);
        world.seed(mint, mint_bytes(named("issuer"), 1_000_000));
        let site = Site::new(name, 0);
        let world = world.full_at(&site);
        let g = world.graduation_of(site);
        (world, g)
    };
    let bases: Vec<u64> = (0..12).map(|i| {
        let (mut world, g) = fund(&format!("compute mint {i}"));
        let out = send(&mut world, &[], &g.ixs());
        assert!(out.accepted, "{}", out.error);
        out.cu - UNITS_PER_TRY * g.pool.tried()
    }).collect();
    let (low, high) = (*bases.iter().min().unwrap(), *bases.iter().max().unwrap());
    let mut all: Vec<(u64, u32)> = (0..SAMPLE).map(|i| (Pool::new(Site::new(&format!("sample mint {i}"), 0), 1).tried(), i)).collect();
    all.sort_unstable();
    let units = |i: usize| high + UNITS_PER_TRY * all[i].0;
    let last = all.len() - 1;
    let row = s.sequence("units over 5,000 mints", "Calculated, not executed: a base measured on 12 graduations plus 1,500 units per bump tried by the Verifier", |steps| {
        steps.check(high - low < 200, &format!("the base differs by {} units between the 12 graduations", high - low));
        steps.check(units(last) < TRANSACTION_LIMIT, "no mint of the sample reaches the limit of a transaction");
    });
    row.measured = true;
    row.metric("baseUnits", high).metric("medianTries", all[all.len() / 2].0).metric("p99Tries", all[all.len() * 99 / 100].0).metric("largestTries", all[last].0);
    row.metric("medianUnits", units(all.len() / 2)).metric("p99Units", units(all.len() * 99 / 100)).metric("largestUnits", units(last));
    row.metric("mintsAbove400000", (0..all.len()).filter(|i| units(*i) > TARGET_UNITS).count() as u64);

    let (mut world, g) = fund(&format!("sample mint {}", all[last].1));
    let g = Graduation { limit: recommended(all[last].0) as u32, ..g };
    s.graduates(&mut world, "the mint with the most tried bumps", "Of 5,000 mints the one with the longest search graduates with the limit a client calculates for it", &g, 50_000_000, 2 * DEPTH);
}

/// What the ten accounts of the Wrapper and the market record hold before the graduation.
const PRESENT: [&str; 4] = ["nothing", "one lamport each", "half the rent each", "the full rent each"];

/// The world with those lamports, and its graduation.
fn funded_graduation(world: &World, site: Site, present: usize) -> (World, Graduation) {
    let (mut world, mut g) = (world.clone(), world.graduation_of(site));
    let p = &g.pool;
    let sizes = [(p.key, 640), (p.reserve_receiver, 165), (p.market, 464), (p.adapter, 312), (p.portfolio, 976), (p.matcher, 1_856), (p.deposit_escrow, 165), (p.share_escrow, 165),
                 (p.release_escrow, 165), (p.fee_escrow, 165), (p.site.record().0, 320)];
    for (k, size) in sizes {
        let lamports = match present { 0 => continue, 1 => 1, 2 => (world.rent(size) / 2).max(world.rent(0)), _ => world.rent(size) };
        prefunded(&mut world, k, lamports);
    }
    if present == 3 { put(&mut g.graduate.data, 9, &[0; 16]); }
    (world, g)
}

/// GRAD-BASE: the units without the address search over the economic and funding boundaries, and
/// over random points between them.
fn base_cases(s: &mut Suite) {
    s.group = "GRAD-BASE";
    const LARGEST_DEPTH: u64 = 100_000_000_000_000_000; // of a venue, in the FEED
    const VENUE_DEPTHS: [u64; 4] = [1_000_000, DEPTH, 100 * DEPTH, LARGEST_DEPTH];
    // In unit 0, over the FEED's reference band; the mint selects its unit from the first round.
    const PRICES: [u64; 5] = [10_000, 99_999, 5_000_000, 10_000_000, 99_999_999];
    let mut points: Vec<(u64, u64, u64, u64)> = vec![];
    for target in [1_000_000, TARGET, 2_500_000_000, 1_000_000_000_000] {
        for depth in VENUE_DEPTHS { points.extend(PRICES.map(|price| (target, FEE_BPS, depth, price))); }
    }
    for fee in [80, 110] { points.extend([1_000_000, 1_000_000_000_000].map(|target| (target, fee, DEPTH, 5_000_000))); }
    let mut seed = 0x5eed_u64;
    let mut random = |low: u64, high: u64| { // log-uniform
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        let x = (seed >> 11) as f64 / (1u64 << 53) as f64;
        ((low as f64) * (high as f64 / low as f64).powf(x)) as u64
    };
    for _ in 0..150 { points.push((random(1_000_000, 1_000_000_000_000), random(80, 110), random(1_000_000, LARGEST_DEPTH), random(10_000, 99_999_999))); }

    let (mut measured, mut wrong) = (vec![], vec![]);
    for (target, fee, depth, price) in points {
        let mut world = World::programs(&[]);
        world.must(&[ix_initialize(&world, target, fee)], &[&bootstrap()]);
        world.release(wrapper());
        world.lookup_table();
        let world = world.full_with(&site_a(), price, depth);
        for present in 0..PRESENT.len() {
            let (mut world, g) = funded_graduation(&world, site_a(), present);
            let out = send(&mut world, &[], &g.ixs());
            let point = format!("target {target}, fee {fee}, depth {depth} per venue, price {price}, {} present", PRESENT[present]);
            if !out.accepted { wrong.push(format!("{point}: {}", out.error)); continue; }
            measured.push((out.cu - UNITS_PER_TRY * g.pool.tried(), point));
        }
    }
    measured.sort_unstable();
    // The two ends of the range, with the limit a client asks for and every byte compared.
    for (name, target, fee, depth, price, shown) in [("the largest terms", 1_000_000_000_000, FEE_BPS, LARGEST_DEPTH, 99_999, 99_999_000), ("the smallest terms", 1_000_000, 80, 1_000_000, 10_000, 100_000_000)] {
        let mut world = World::programs(&[]);
        world.must(&[ix_initialize(&world, target, fee)], &[&bootstrap()]);
        world.release(wrapper());
        world.lookup_table();
        let mut world = world.full_with(&site_a(), price, depth);
        let g = world.graduation();
        let g = Graduation { limit: recommended(g.pool.tried()) as u32, ..g };
        s.graduates(&mut world, name, "The model holds at the bounds of target, depth and price, within the recommended limit", &g, shown, 2 * depth);
    }
    // States of mint and platform instead of numbers, at the default terms.
    let mut other = vec![];
    let mut run = |name: &str, world: &World, site: Site| for present in 0..PRESENT.len() {
        let (mut world, g) = funded_graduation(world, site, present);
        let out = send(&mut world, &[], &g.ixs());
        if out.accepted { other.push((out.cu - UNITS_PER_TRY * g.pool.tried(), format!("{name}, {} present", PRESENT[present]))); } else { wrong.push(format!("{name}: {}", out.error)); }
    };
    run("a second market", &World::graduated().full_at(&site_b()), site_b());
    let mut world = World::ready();
    world.pass(2);
    let jump = world.round(site_a().mint, 0, 9_000_000);
    world.deliver(&jump);
    let (slot, now) = world.now();
    world.clock(slot + 3_000, now + 1_200);
    let round = world.round(site_a().mint, 0, 5_000_000);
    world.deliver(&round);
    run("a mint whose movement limit was armed 1,200 s ago", &world, site_a());
    // A selection is kept while the price rises, up to just below 1,000 per lot.
    let mut world = World::ready();
    let mut price = 5_000_000u64;
    while price < 99_999_999 {
        price = (price * 104 / 100).min(99_999_999);
        world.pass(2);
        let round = world.round(site_a().mint, 0, price);
        world.deliver(&round);
    }
    let shown = (world.selected(site_a().mint), world.data(ref_key(site_a().mint))[13]);
    assert_eq!(shown, (1, 0), "the selection is kept and nothing is armed");
    run("a price of 999.99999 per lot", &world, site_a());
    let mut world = World::ready();
    world.must(&[ix_publish(site_a().mint, 1)], &[]);
    run("a round published before", &world, site_a());
    let mut world = World::ready();
    world.must(&[ix_token_transfer("alice", quote_of("alice"), vault(), 1)], &[&wallet("alice")]);
    run("a vault with a surplus", &world, site_a());
    other.sort_unstable();

    let (low, high) = (measured[0].clone(), measured.iter().chain(&other).max().unwrap().clone());
    let count = (measured.len() + other.len()) as u64;
    let row = s.sequence("the base over all boundaries", "Units of real graduations less 1,500 per tried bump, over target, fee, depth, price, funding and the state of mint and platform", |steps| {
        steps.transactions = count;
        steps.constructed.push("some points prefund the new accounts below rent exemption".into());
        steps.check(wrong.is_empty(), &format!("every point graduates {}", wrong.join("; ")));
        steps.check(is_highest(high.0), &format!("no base is above {HIGHEST_BASE}: highest {} at {}, lowest {} at {}", high.0, high.1, low.0, low.1));
    });
    row.measured = true;
    let tries = (TRANSACTION_LIMIT - HIGHEST_BASE - BASE_MARGIN) / UNITS_PER_TRY;
    row.metric("graduations", count).metric("lowestBase", low.0).metric("highestBase", high.0).metric("largestTriesThatFit", tries);
}

/// The mint of 400,000 (`overtaken mint {i}`) with the most tried bumps over the thirteen searches
/// of an overtaken graduation, ground outside the suite.
const GROUND: &str = "overtaken mint 199169";

/// The full curve of epoch 0 of `name`, after release 2 and the opening of epoch 1.
fn overtaken(name: &str) -> (World, Site) {
    let mint = named(name);
    let mut world = World::with_head(&[]);
    if !world.exists(mint) { world.seed(mint, mint_bytes(named("issuer"), 1_000_000)); }
    let site = Site::new(name, 0);
    let mut world = world.full_at(&site);
    world.release(wrapper());
    world.run(|w| step_open_at(w, &Site::new(name, 1)));
    (world, site)
}

/// GRAD-OVERTAKEN: the graduation of a curve whose slot a newer epoch holds.
fn overtaken_compute_cases(s: &mut Suite) {
    s.group = "GRAD-OVERTAKEN";
    let (mut bases, mut over) = (vec![], vec![]);
    let names: Vec<String> = (0..12).map(|i| format!("compute mint {i}")).collect();
    for name in &names {
        let (mut world, site) = overtaken(name);
        let g = world.graduation_of(site);
        let out = send(&mut world, &[], &g.ixs());
        assert!(out.accepted, "{}", out.error);
        let base = out.cu - UNITS_PER_TRY * overtaken_tries(&g);
        // The same mint without a newer epoch: what the path itself costs.
        let mut world = World::with_head(&[]);
        world.seed(named(name), mint_bytes(named("issuer"), 1_000_000));
        let mut world = world.full_at(&site);
        let g = world.graduation_of(site);
        let holder = send(&mut world, &[], &g.ixs());
        assert!(holder.accepted, "{}", holder.error);
        over.push(base as i64 - (holder.cu - UNITS_PER_TRY * g.pool.tried()) as i64);
        bases.push(base);
    }
    let (world, site) = overtaken("mint A");
    for present in 0..PRESENT.len() {
        let (mut world, g) = funded_graduation(&world, site, present);
        let out = send(&mut world, &[], &g.ixs());
        assert!(out.accepted, "{}", out.error);
        bases.push(out.cu - UNITS_PER_TRY * overtaken_tries(&g));
    }
    let (low, high) = (*bases.iter().min().unwrap(), *bases.iter().max().unwrap());

    let mut all: Vec<u64> = (0..SAMPLE).map(|i| {
        let site = Site::new(&format!("sample mint {i}"), 0);
        Pool::new(site, 1).tried() + record_tries(&site)
    }).collect();
    all.sort_unstable();
    let units = |tried: u64| high + UNITS_PER_TRY * tried;
    let row = s.sequence("units of an overtaken graduation", "Calculated over 5,000 mints from a base measured on 16 graduations; thirteen searches, the market record included", |steps| {
        steps.check(high <= HIGHEST_BASE, &format!("the highest base {high} is within the base of the sender's limit"));
        steps.check(over.iter().all(|d| d.unsigned_abs() < 200), &format!("without the thirteenth search the path costs about as much as the holder's: {over:?}"));
        steps.check(units(all[all.len() - 1]) < TRANSACTION_LIMIT, "no mint of the sample reaches the limit of a transaction");
    });
    row.measured = true;
    row.metric("lowestBase", low).metric("highestBase", high).metric("largestDifferenceToHolder", over.iter().map(|d| d.unsigned_abs()).max().unwrap());
    row.metric("medianTries", all[all.len() / 2]).metric("p99Tries", all[all.len() * 99 / 100]).metric("largestTries", all[all.len() - 1]);
    row.metric("medianUnits", units(all[all.len() / 2])).metric("p99Units", units(all[all.len() * 99 / 100])).metric("largestUnits", units(all[all.len() - 1]));

    let (mut world, site) = overtaken(GROUND);
    let g = world.graduation_of(site);
    let tried = overtaken_tries(&g);
    let g = Graduation { limit: recommended(tried) as u32, ..g };
    s.graduates(&mut world, "the ground mint", "The longest search found over 400,000 mints graduates with the limit for thirteen searches", &g, 50_000_000, 2 * DEPTH)
        .metric("recordTries", record_tries(&site));

    // The record search alone can use up the margin, so the sender has to count it.
    let deepest = (0..2_000).map(|i| format!("record mint {i}")).max_by_key(|n| record_tries(&Site::new(n, 0))).unwrap();
    let (mut world, site) = overtaken(&deepest);
    let g = world.graduation_of(site);
    let short = Graduation { limit: recommended(g.pool.tried()) as u32, ..g.clone() };
    s.case(&mut world, "a limit for twelve searches", "The limit with its margin is not enough once the record search is long", &short.ixs(), &[], Expect::Runtime("Register", "ComputationalBudgetExceeded"), "the compute limit is reached")
        .metric("recordTries", record_tries(&site));
    let full = Graduation { limit: recommended(overtaken_tries(&g)) as u32, ..g };
    s.graduates(&mut world, "retry with thirteen searches", "The same graduation with the record counted succeeds", &full, 50_000_000, 2 * DEPTH);
}

/// The constant is the highest measured base, not merely above it.
fn is_highest(measured: u64) -> bool { measured <= HIGHEST_BASE && HIGHEST_BASE - measured < 1_000 }
