// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The second release and how a case speaks for one of the two: every address helper of the shared files
// answers for the release whose turn it is, and messages use the lookup table of that release.

/// What the second release has in the place of an identity of the first one. Everything else is shared.
const SECOND: [([u8; 32], [u8; 32]); 9] = [
    (ids::WRAPPER, ids::other::WRAPPER), (ids::VERIFIER, ids::other::VERIFIER), (ids::FEED, ids::other::FEED), (ids::VAULT, ids::other::VAULT), (ids::PRE_STATE, ids::other::PRE_STATE), (ids::POLICY, ids::other::POLICY),
    (ids::COMPONENTS[0], ids::other::CORE), (ids::COMPONENTS[1], ids::other::ADAPTER), (ids::COMPONENTS[2], ids::other::MATCHER),
];
/// Base spread of the second policy in basis points (second-release.json); the first one has 15.
const OTHER_SPREAD: u64 = 20;
/// Buyers of the curve that graduates into the second release, after its activation.
const LATER: [&str; 2] = ["fay", "gus"];

/// The graduation as release `sequence` would take it: its own record and version beside its Wrapper,
/// so that only the curve's binding can refuse.
fn under_release(mut g: Graduation, sequence: u64) -> Graduation {
    g.graduate.accounts[27] = r(release_key(sequence));
    g.graduate.data[1..9].copy_from_slice(&sequence.to_le_bytes());
    g.finalize.accounts[2] = r(release_key(sequence));
    g
}

/// The price account of the FEED of release 0 or 1, whatever release has its turn. `Pool::price` names that of
/// the release whose turn it is.
fn price_of(release: usize, mint: Address, unit: i8) -> Address { pda(key([ids::FEED, ids::other::FEED][release]), &[b"mfed", mint.as_ref(), &[unit as u8]]).0 }

/// The loader keeps 45 bytes of its own before the ELF in a program data account.
const LOADER_HEADER: usize = 45;

fn speak_for(release: usize) { INSTEAD.with_borrow_mut(|known| *known = if release == 1 { SECOND.to_vec() } else { vec![] }); }

/// One world and the books of a market in each release.
#[derive(Clone)]
struct Releases { lives: Vec<Life>, tables: Vec<AddressLookupTableAccount>, turn: usize }

impl World {
    /// The programs of the second release beside the first one, with an initialised DEX.
    fn deploy_second(&mut self) {
        speak_for(1);
        for (id, role) in [(wrapper(), "OTHER_WRAPPER"), (verifier(), "OTHER_VERIFIER"), (feed(), "SUCCESSOR_FEED"), (core(), "CORE"), (adapter_program(), "ADAPTER"), (matcher_program(), "MATCHER")] {
            assert!(!self.exists(id));
            self.sim.add_program(id, &elf(role));
        }
        let lamports = self.rent(136);
        self.sim.set_account(dex(), Account { lamports, data: vec![0; 136], owner: core(), executable: false, rent_epoch: 0 });
        self.must(&[self.ix_init_dex(1)], &[]);
        speak_for(0);
    }
    /// The curve of `site` is open and `fay` has paid a part of the target.
    fn half_open(&mut self, site: &Site) {
        self.run(|w| step_open_at(w, site));
        self.run(|w| step_buy(w, site, "fay", 200 * USDC));
    }
    /// `gus` pays the rest.
    fn completes(&mut self, site: &Site) { self.run(|w| step_buy(w, site, "gus", 2 * w.curve(site).u(crv::TARGET))); }
    fn use_table(&mut self, table: &AddressLookupTableAccount) {
        self.sim.forget_lookup_tables();
        self.sim.use_lookup_table(table.clone());
    }
}

impl Releases {
    /// The first release with the market of mint A, a trader with a position, and an open curve of mint B.
    fn first() -> Self {
        let mut both = Self::alone();
        both.lives[0].world.half_open(&site_b());
        both.lives[0].trade(0, TESS, true, 300_000);
        both
    }
    /// As `first`, but nobody has bought from the curve of mint B yet: it is bound to no release.
    fn open_only() -> Self {
        let mut both = Self::alone();
        both.lives[0].world.run(|w| step_open_at(w, &site_b()));
        both.lives[0].trade(0, TESS, true, 300_000);
        both
    }
    /// The first release with the market of mint A; the programs of the second one are deployed only.
    fn alone() -> Self {
        speak_for(0);
        let mut life = Life::new();
        life.world.deploy_second();
        for user in LATER { life.world.newcomer(user, SOL); }
        life.trader(TESS, 60 * USDC);
        let tables = life.world.sim.lookup_tables().to_vec();
        Self { lives: vec![life], tables, turn: 0 }
    }
    fn world(&mut self) -> &mut World { &mut self.lives[self.turn].world }
    /// Release `next` has its turn; the world moves to its books.
    fn turn(&mut self, next: usize) -> &mut Life {
        let world = self.world().clone();
        self.turn = next;
        speak_for(next);
        let life = &mut self.lives[next];
        life.world = world;
        life.world.use_table(&self.tables[next]);
        life
    }
    /// The table of the second release, created after its activation.
    fn second_table(&mut self) {
        speak_for(1);
        let world = self.world();
        world.sim.forget_lookup_tables();
        world.lookup_table_by(&operator());
        let table = world.sim.lookup_tables()[0].clone();
        let first = self.tables[0].clone();
        self.world().use_table(&first);
        self.tables.push(table);
        speak_for(0);
    }
    fn activate(&mut self) {
        speak_for(1);
        let world = self.world();
        world.release(wrapper());
        speak_for(0);
        self.second_table();
    }
    /// The books of the market that `g` opened in the second release at `price`. Its first holders are
    /// `LATER`; the first ones and the treasury stay in the books of the first release.
    fn opened(&mut self, g: &Graduation, price: u64) {
        let world = self.world().clone();
        speak_for(1);
        let opening = Opening { spends: vec![("fay", 200 * USDC), ("gus", 2 * TARGET)], price, spread: OTHER_SPREAD, ..Opening::usual(g.pool, &world) };
        let mut life = Life::over(world, vec![opening]);
        life.books.tokens.remove(&treasury());
        life.audit("the start of the second market");
        self.lives.push(life);
        speak_for(self.turn);
    }
}

impl Suite {
    /// One course through both releases, each followed by its own books.
    fn releases(&mut self, name: &str, proves: &str, start: &Releases, run: impl Fn(&mut Releases)) -> &mut Row {
        let mut both = start.clone();
        speak_for(both.turn);
        run(&mut both);
        // Each release's books need the world of now and the addresses of that release.
        let blind: Vec<(usize, Vec<String>)> = (0..both.lives.len()).map(|n| { let life = both.turn(n); life.audit("the end of both"); life.books.blind(&life.world, None) }).collect();
        speak_for(0);
        let constructed = both.lives[both.turn].world.sim.constructed();
        let metrics: Vec<(String, u64)> = both.lives.iter().zip(["first", "second"]).flat_map(|(life, release)| life.values.iter().map(move |(name, v)| (format!("{release} release: {name}"), *v))).collect();
        let row = self.sequence(name, proves, |steps| {
            steps.constructed = constructed;
            for ((life, (numbers, silent)), release) in both.lives.iter().zip(&blind).zip(["first", "second"]) {
                steps.transactions += life.transactions;
                for (ok, what) in &life.notes { steps.check(*ok, &format!("{release} release: {what}")); }
                steps.check(life.audits > 3 && life.wrong.is_empty(), format!("{release} release: every number of the programs is the one of the books after each of {} steps {}", life.audits, life.wrong.join(" | ")).trim_end());
                steps.check(silent.is_empty(), format!("{release} release: one atom more in any of the {numbers} numbers of the books is reported by its name {}", silent.join(", ")).trim_end());
            }
        });
        for (name, value) in metrics { row.metric(&name, value); }
        row
    }
}

fn release_change_cases(s: &mut Suite) {
    s.group = "X1-RELEASE";
    let site = site_b();
    let mut both = Releases::first();
    let first = both.lives[0].m[0];
    let platform = |world: &World| [register(), curve_program(), feed()].map(|k| world.data(programdata(k)));
    let (deployed, curve, record) = (platform(both.world()), both.world().data(site.key), both.world().data(first.site.record().0));
    let elves = |world: &World| [wrapper(), verifier(), feed()].map(|k| world.data(programdata(k))[LOADER_HEADER..].to_vec());
    let ours = elves(both.world());
    speak_for(1);
    let others = elves(both.world());
    assert!(ours[0] == elf("WRAPPER") && others[0] == elf("OTHER_WRAPPER"), "the ELF follows the loader header");

    // The proposal: Register, second Wrapper and second Verifier agree.
    let release = release_key(2);
    let ix = ix_propose(both.world(), wrapper(), release);
    let limit = compute_limit(1_400_000);
    let mixed = |at: usize, k: Address| edited(&ix, |_, a| { a[at] = r(k); a[at + 1] = r(programdata(k)); });
    let signers = [&operator(), &opener()];
    let known = both.world().clone();
    for (name, at, k, expect, condition) in [
        ("the second bundle with the first Wrapper", 5, key(ids::WRAPPER), Expect::Code("Wrapper", 1402), "the Wrapper was compiled for another bundle"),
        ("the second bundle with the first Verifier", 7, key(ids::VERIFIER), Expect::Code("Wrapper", 1402), "the Verifier is part of the Wrapper's commitment"),
        ("the second bundle with the first Core", 15, key(ids::COMPONENTS[0]), Expect::Code("Verifier", 1339), "the DEX belongs to the second Core"),
        ("the second bundle with the first FEED", 9, key(ids::FEED), Expect::Code("Wrapper", 1402), "the Wrapper was compiled for the successor FEED"),
    ] {
        // The refusing Wrapper is named after the release it belongs to.
        speak_for(usize::from(at != 5));
        s.case(&mut known.clone(), name, "A bundle is accepted as a whole or not at all", &[limit.clone(), mixed(at, k)], &signers, expect, condition);
    }
    speak_for(1);
    let row = s.case(both.world(), "a release with its own Wrapper, Verifier and successor FEED is proposed", "The Register accepts a second bundle under other program addresses without a change of its own", &[limit, ix], &signers, Expect::Ok, "");
    let differs: Vec<bool> = ours.iter().zip(&others).map(|(a, b)| a != b).collect();
    row.check(differs == [true, true, true], &format!("Wrapper, Verifier and FEED of the second release are other builds (differ: {differs:?})"));

    // Between proposal and activation the first release is still the destination.
    speak_for(0);
    let mut pending = both.world().clone();
    pending.completes(&site);
    pending.priced_at(&site, 5_000_000);
    let mut switch = pending.clone();
    let g = pending.graduation_of(site);
    s.graduates(&mut pending, "a graduation while the second release is proposed", "The destination does not change before the activation", &g, 50_000_000, 2 * DEPTH);

    speak_for(1);
    s.case(both.world(), "the second release becomes the head", "The operator activates it; no curve and no market is touched", &[ix_activate(release)], &[&operator()], Expect::Ok, "");
    speak_for(0);
    both.second_table();
    let world = both.world();
    let (head, version) = (world.head(), world.head_version());
    let same = world.data(site.key) == curve && world.data(first.site.record().0) == record;
    let row = s.rows.last_mut().unwrap();
    row.metric("headVersion", version);
    row.check(head == release && version == 2, "the head is release 2");
    row.check(same, "the open curve and the record of the first market are byte for byte as before");

    // The open curve goes on: a purchase, a sale, the last purchase.
    for (name, step) in [
        ("a purchase on the open curve after the change", step_buy(world, &site, "gus", 50 * USDC)),
        ("a sale on the open curve after the change", step_sell(world, &site, "fay", 1_000 * USDC, false)),
    ] {
        s.step(&mut world.clone(), name, "The curve keeps its own terms", &step);
    }
    world.run(|w| step_buy(w, &site, "gus", 50 * USDC));
    world.run(|w| step_sell(w, &site, "fay", 1_000 * USDC, false));
    world.completes(&site);
    world.priced_at(&site, 5_000_000);

    // A funded curve stays with the release of its first purchase (revision 26): its holders graduate
    // there although the head has moved, and nowhere else.
    s.rows.last_mut().unwrap().check(world.data(site.key)[crv::RELEASE..crv::RELEASE + 32] == release_key(1).to_bytes(), "the funded curve is still bound to the first release");
    let table = both.tables[1].clone();
    let mut wrong = both.world().clone();
    speak_for(1);
    wrong.use_table(&table);
    wrong.priced_at(&site, 5_000_000);
    let g = under_release(wrong.graduation_of(site), 2);
    s.graduation(&wrong, "the funded curve into the second release", &g, Expect::Code("Wrapper", 1409), "the curve is bound to the first release, whatever the head is");
    speak_for(0);
    // The full graduation at the switch: the activation and the graduation share one slot.
    switch.must(&[ix_activate(release)], &[&operator()]);
    let activated = u64_at(&switch.data(release), 536);
    assert!(switch.head() == release && activated == switch.now().0, "the second release became the head in this slot");
    let g = switch.graduation_of(site);
    let row = s.graduates(&mut switch, "the funded curve into its own release, which is no longer the head", "The holders of a curve keep the release they bought into", &g, 50_000_000, 2 * DEPTH);
    row.check(row.out.accepted && activated == switch.now().0, "in the activation slot itself");

    // The smallest holding there is binds a curve as a large one does.
    let mut least = Releases::open_only();
    let world = least.world();
    let curve = world.curve(&site);
    let spend = (1..).find(|spend| curve.purchase(*spend).is_ok_and(|p| p.net == 1)).unwrap();
    let step = step_buy(world, &site, "fay", spend);
    s.step(world, "a first purchase of one net quote unit before the activation", "The smallest purchase binds the curve to the head", &step)
        .check(world.curve(&site).u(crv::RESERVE) == 1, "the reserve is one unit");
    least.activate();
    let world = least.world();
    let next = Site::new("mint B", 1);
    let step = step_open_at(world, &next);
    let row = s.step(world, "the next epoch beside a curve that holds one net quote unit", "A curve bound to an older release does not hold the mint back", &step);
    let old = world.curve(&site);
    row.check(old.0[crv::RELEASE..crv::RELEASE + 32] == release_key(1).to_bytes() && old.u(crv::HEAD) == 1, "the older curve stays bound to the first release");

    // A curve nobody had bought from at the activation is bound to the head by its first purchase.
    let mut fresh = Releases::alone();
    fresh.lives[0].world.run(|w| step_open_at(w, &site));
    fresh.activate();
    let world = fresh.world();
    world.run(|w| step_buy(w, &site, "fay", 200 * USDC));
    world.completes(&site);
    world.priced_at(&site, 5_000_000);
    let table = fresh.tables[1].clone();
    speak_for(0);
    let old = under_release(fresh.world().graduation_of(site), 1);
    s.graduation(fresh.world(), "a curve bound to the second release into the first one", &old, Expect::Code("Wrapper", 1409), "the first release is not the one the curve is bound to");
    speak_for(1);
    let world = fresh.world();
    world.use_table(&table);
    world.priced_at(&site, 5_000_000);
    assert!(world.data(site.key)[crv::RELEASE..crv::RELEASE + 32] == release_key(2).to_bytes(), "the first purchase binds the head");
    let g = world.graduation_of(site);
    let with = |change: &dyn Fn(&mut Graduation)| { let mut g = g.clone(); change(&mut g); g };
    let known = world.clone();
    for (name, bad, expect, condition) in [
        ("with the first Core", with(&|g| g.graduate.accounts[4] = r(key(ids::COMPONENTS[0]))), Expect::Code("Wrapper", 1405), "the Wrapper calls its own Core only"),
        ("with the first Verifier", with(&|g| g.finalize.accounts[9] = r(key(ids::VERIFIER))), Expect::Code("Curve", 1143), "the Curve calls the Verifier of the release record only"),
        ("with the first DEX", with(&|g| g.graduate.accounts[10] = w(key(ids::PRE_STATE))), Expect::Code("Wrapper", 1405), "the Wrapper knows its own DEX only"),
        ("with the price of the first FEED", with(&|g| g.graduate.accounts[18] = r(price_of(0, site.mint, g.pool.unit))), Expect::Code("Curve", 1121), "the Curve takes the evidence of the release's FEED only"),
    ] {
        s.graduation(&known, &format!("the filled curve into the second release {name}"), &bad, expect, condition);
    }

    let mut expected = world.after_graduation(&g, 50_000_000, 2 * DEPTH);
    let context = expected.iter_mut().find(|(k, ..)| *k == g.pool.matcher).unwrap();
    words(&mut context.1, &[(144, OTHER_SPREAD)]);
    let row = s.case(world, "the filled curve graduates into the second release", "A curve opened before the activation and first bought from after it becomes a market of another Core, approved by the Verifier of that release", &g.ixs(), &[], Expect::Ok, "");
    assert!(row.out.accepted, "the graduation into the second release: {} from {}", row.out.error, row.out.program);
    row.wrote(world, &expected, &[keeper().pubkey()]);
    let bytes = row.out.bytes;
    row.check(bytes <= 1_232, "at most 1,232 bytes");
    speak_for(0);
    let after = platform(world);
    speak_for(1);
    row.check(after == deployed, "Register, Curve and FEED are byte for byte the programs of the first release");
    row.check(world.sim.get_account(&g.pool.market).unwrap().owner == key(ids::other::CORE) && world.data(first.site.record().0) == record, "the market belongs to the second Core and the first market's record is unchanged");
    row.metric("triedBumps", g.pool.tried());

    // Neither release's programs accept the other's accounts.
    let world = world.clone();
    let foreign = |ix: Instruction, program: Address| Instruction { program_id: program, ..ix };
    let refresh = world.ix_refresh(&g.pool, g.pool.portfolio);
    speak_for(0);
    s.refused(&world, "the first Core on the second market", foreign(refresh, core()), &[], Expect::Runtime("Core", "IllegalOwner"), "the accounts belong to another Core");
    let old_fees = world.ix_settle_fees(&first);
    speak_for(1);
    s.refused(&world, "the second Wrapper on the first pool", foreign(old_fees, wrapper()), &[], Expect::Code("Wrapper", 1404), "the pool belongs to another Wrapper");
    speak_for(0);
}
