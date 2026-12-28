// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The deployed programs, one DEX of the pinned Core, the Register's release of this line and a full curve.

const SLOT_HASHES: Address = Address::from_str_const("SysvarS1otHashes111111111111111111111111111");
const LOOKUP: Address = Address::from_str_const("AddressLookupTab1e1111111111111111111111111");
/// The candidate of the released line names the programs the harness takes from it.
const RELEASED: &str = include_str!("../../../../g0003/harness/candidates/graduation.sha256.json");

fn core() -> Address { key(ids::COMPONENTS[0]) }
fn adapter_program() -> Address { key(ids::COMPONENTS[1]) }
fn matcher_program() -> Address { key(ids::COMPONENTS[2]) }
fn dex() -> Address { key(ids::PRE_STATE) }
fn vault() -> Address { key(ids::VAULT) }
fn dex_keypair() -> Keypair { Keypair::new_from_array(ids::PRE_STATE_SEED) }

fn program_name(a: Address) -> String {
    let known = [(register(), "Register"), (curve_program(), "Curve"), (wrapper(), "Wrapper"), (verifier(), "Verifier"), (feed(), "Feed"), (core(), "Core"),
                 (adapter_program(), "Adapter"), (matcher_program(), "Matcher"), (TOKEN, "Token"), (SYSTEM, "System"), (COMPUTE_BUDGET, "ComputeBudget"),
                 (ED25519, "Ed25519"), (LOOKUP, "LookupTable")];
    known.iter().find(|(k, _)| *k == a).map_or_else(|| a.to_string(), |(_, n)| n.to_string())
}
fn instruction_name(ix: &Instruction) -> String { format!("{}.{}", program_name(ix.program_id), ix.data.first().copied().unwrap_or(0)) }

fn program_bytes(role: &str) -> Vec<u8> {
    match role {
        "CORE" => pinned_elf("PERPUP_CORE_ELF"),
        "ADAPTER" => pinned_elf("PERPUP_ADAPTER_ELF"),
        // This line's own; `HARNESS_{REGISTER,CURVE}_ELF` name the released ones.
        "REGISTER" => elf("G4_REGISTER"),
        "CURVE" => elf("G4_CURVE"),
        "FEED" => {
            let bytes = elf(role);
            let recorded: serde_json::Value = serde_json::from_str(RELEASED).unwrap();
            let digest: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(recorded["sha256"][role.to_lowercase()].as_str(), Some(digest.as_str()), "{role} is not the released program");
            bytes
        }
        _ => elf(role),
    }
}

fn bytes_with(replaced: &[(&str, &str)], role: &str) -> Vec<u8> {
    replaced.iter().find(|(r, _)| *r == role).map_or_else(|| program_bytes(role), |(_, path)| std::fs::read(path).unwrap())
}
/// The build `name` of `sources/testing/faults.mjs`; HARNESS_FAULTS is the directory that the build wrote.
/// `harness/faults.mjs` reads from the line printed here which faults a test loads; `caught` says which it catches.
fn changed_build(name: &str) -> String {
    println!("[changed build] {name}");
    format!("{}/fault_{name}.so", std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory"))
}
/// The fault did what it has to do and was noticed. Only the `caught_by_` functions say so, after their assertion.
fn caught(name: &str) { println!("[caught] {name}"); }
/// The faulty build is refused with this error, and changes nothing.
#[track_caller]
fn caught_by_refusal(name: &str, out: &Outcome, program: &'static str, code: u32) {
    assert!(out.matches(&Expect::Code(program, code)), "{name}: expected {program} {code}, got {} from {}", out.error, out.program);
    assert!(out.changed.is_empty(), "{name}: a refusal changes nothing");
    caught(name);
}
/// The faulty build is taken and leads to exactly the wrong amount that the fault stands for.
#[track_caller]
fn caught_by_amount(name: &str, got: u64, right: u64, wrong: u64) {
    assert_ne!(right, wrong, "{name}: the scenario does not tell the two apart");
    assert_eq!(got, wrong, "{name}: {right} is right");
    caught(name);
}

impl World {
    /// The deployed programs, a DEX of Core over the quote mint, funded wallets; no config. A program of
    /// `replaced` is loaded from a faulty build instead.
    fn programs(replaced: &[(&str, &str)]) -> Self {
        let mut sim = Sim::new(&std::env::var("HARNESS_PROFILE").unwrap_or_else(|_| "baseline".into()));
        sim.set_clock(1, 1);
        for (id, role) in [(register(), "REGISTER"), (curve_program(), "CURVE"), (feed(), "FEED")] { sim.add_program(id, &bytes_with(replaced, role)); }
        let mut world = Self { sim };
        world.deploy(replaced);
        for k in [keeper(), opener(), operator(), bootstrap(), wallet("stranger")] { world.sim.airdrop(&k.pubkey(), 100_000_000_000); }
        world.clock(BASE_SLOT, BASE_TIME);
        world.seed(quote(), quote_mint_bytes(true));
        for mint in [key(ids::SOURCE_QUOTE_MINT), named("mint A"), named("mint B")] { world.seed(mint, mint_bytes(named("issuer"), 1_000_000)); }
        world.seed(treasury(), token_bytes(quote(), key(ids::TREASURY_OWNER), 11));
        for user in ["alice", "bob", "carol"] {
            world.sim.airdrop(&wallet(user).pubkey(), 1_000_000_000);
            world.seed(quote_of(user), token_bytes(quote(), wallet(user).pubkey(), WALLET_QUOTE));
        }
        world.open_dex();
        world
    }
    /// The programs of this line's release.
    fn deploy(&mut self, replaced: &[(&str, &str)]) {
        for (id, role) in [(wrapper(), "WRAPPER"), (verifier(), "VERIFIER"), (core(), "CORE"), (adapter_program(), "ADAPTER"), (matcher_program(), "MATCHER")] {
            self.sim.add_program(id, &bytes_with(replaced, role));
        }
    }
    /// The release's DEX of Core over the quote mint.
    fn open_dex(&mut self) {
        let create = self.create_account(dex(), 80, core());
        let init = Instruction { program_id: core(), accounts: vec![ws(dex()), ws(keeper().pubkey()), r(quote()), w(vault()), r(TOKEN), r(SYSTEM)], data: vec![0, 1] };
        self.must(&[create, init], &[&dex_keypair()]);
    }
    /// System CreateAccount, paid by the keeper.
    fn create_account(&self, new: Address, size: usize, owner: Address) -> Instruction {
        let data = [&0u32.to_le_bytes()[..], &self.rent(size).to_le_bytes(), &(size as u64).to_le_bytes(), owner.as_ref()].concat();
        Instruction { program_id: SYSTEM, accounts: vec![ws(keeper().pubkey()), ws(new)], data }
    }
    fn lookup_table(&mut self) { self.lookup_table_by(&opener()); }
    /// The slot hashes stand still, so a second table needs another authority for another address.
    fn lookup_table_by(&mut self, authority: &Keypair) {
        let addresses = vec![SYSTEM, TOKEN, core(), adapter_program(), matcher_program(), quote(), dex(), vault(), config_key(), self.head(), INSTRUCTIONS, verifier(), register()];
        let slot = u64_at(&self.data(SLOT_HASHES), 8);
        let (table, bump) = pda(LOOKUP, &[authority.pubkey().as_ref(), &slot.to_le_bytes()]);
        let create = [&[0, 0, 0, 0][..], &slot.to_le_bytes(), &[bump]].concat();
        let mut extend = [&[2, 0, 0, 0][..], &(addresses.len() as u64).to_le_bytes()].concat();
        for a in &addresses { extend.extend(a.as_ref()); }
        let accounts = vec![w(table), rs(authority.pubkey()), ws(authority.pubkey()), r(SYSTEM)];
        self.must(&[create, extend].map(|data| Instruction { program_id: LOOKUP, accounts: accounts.clone(), data }), &[authority]);
        self.pass(1);
        self.sim.use_lookup_table(AddressLookupTableAccount { key: table, addresses });
    }
    /// Release 1 is the head and has its lookup table; no curve yet.
    fn with_head(replaced: &[(&str, &str)]) -> Self {
        let mut world = Self::programs(replaced);
        world.must(&[ix_initialize(&world)], &[&bootstrap()]);
        world.release(wrapper());
        world.lookup_table();
        world
    }
    fn fill(&mut self, site: &Site) {
        self.run(|w| step_buy(w, site, "alice", 10_000_000));
        self.run(|w| step_buy(w, site, "bob", 5_000_003));
        self.run(|w| step_buy(w, site, "carol", 2 * w.curve(site).u(crv::TARGET)));
    }
    /// The curve of `site` is open with its first purchase, so bound to the release, and its mint has a
    /// reference and a price account: all a reservation needs.
    fn bound(&mut self, site: &Site) {
        self.run(|w| step_open_at(w, site));
        self.run(|w| step_buy(w, site, "alice", 10_000_000));
        self.init_reference(site.mint);
        self.round_at(site, 5_000_000, DEPTH);
        self.init_price(site.mint, 1);
        self.publish(site);
    }
    /// A round accepted now.
    fn round_at(&mut self, site: &Site, price: u64, depth: u64) {
        let round = Round { depth, ..self.round(site.mint, 0, price) };
        self.deliver(&round);
    }
    fn publish(&mut self, site: &Site) { self.must(&[ix_publish(site.mint, 1)], &[]); }
    /// The curve of `site` is full.
    fn complete(&mut self, site: &Site) {
        self.run(|w| step_buy(w, site, "bob", 5_000_003));
        self.run(|w| step_buy(w, site, "carol", 2 * w.curve(site).u(crv::TARGET)));
    }
    /// Mint A's curve is full and everything a graduation needs exists; nothing is reserved.
    fn ready() -> Self { Self::ready_with(&[]) }
    fn ready_with(replaced: &[(&str, &str)]) -> Self { Self::ready_for(&site_a(), replaced) }
    fn ready_for(site: &Site, replaced: &[(&str, &str)]) -> Self {
        let mut world = Self::with_head(replaced);
        world.bound(site);
        world.complete(site);
        world
    }
    /// The same with a reservation of number 7, one slot old.
    fn reserved() -> Self { Self::reserved_with(&[]) }
    fn reserved_with(replaced: &[(&str, &str)]) -> Self { Self::reserved_for(&site_a(), replaced) }
    fn reserved_for(site: &Site, replaced: &[(&str, &str)]) -> Self {
        let mut world = Self::ready_for(site, replaced);
        let ix = world.ix_reserve(site, 7);
        world.must(&[ix], &[]);
        world.pass(1);
        world
    }
    /// A reservation of a full curve whose handover names `named` more capital than the reserve and pays `paid` more. It
    /// needs the Curve `extra_capital`, whose fee escrow pays this.
    fn reserved_with_capital(site: &Site, replaced: &[(&str, &str)], named: u64, paid: u64) -> Self {
        let curve = changed_build("extra_capital");
        let replaced: Vec<_> = replaced.iter().copied().chain([("CURVE", curve.as_str())]).collect();
        let mut world = Self::reserved_for(site, &replaced);
        world.must(&[ix_token_transfer("bob", quote_of("bob"), site.fee_escrow(), paid)], &[&wallet("bob")]);
        for (at, value) in [(crv::POT, named), (crv::POOL_PART, paid)] { world.patch_u64(site.key, at, value); }
        world
    }
    fn pass(&mut self, seconds: i64) {
        let (slot, now) = self.now();
        self.clock(slot + seconds as u64 * 1_000 / SLOT_MS, now + seconds);
    }
}
