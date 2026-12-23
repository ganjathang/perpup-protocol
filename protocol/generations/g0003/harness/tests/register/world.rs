// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

const SYSTEM: Address = ZERO;
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const LOADER_V2: Address = Address::from_str_const("BPFLoader2111111111111111111111111111111111");
const LOADER_V3: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const BASE_SLOT: u64 = 1_000;
const BASE_TIME: i64 = 1_760_000_000;
const NOTICE: u64 = 3_600;
const TARGET: u64 = 500_000_000;
const FEE_BPS: u64 = 95;
const WEEK: i64 = 604_800;

fn key(bytes: [u8; 32]) -> Address { Address::new_from_array(bytes) }
fn named(label: &str) -> Address { key(sha(&[b"perpup g0003 register case: ", label.as_bytes()])) }
fn wallet(label: &str) -> Keypair { Keypair::new_from_array(named(label).to_bytes()) }
/// Fee payer, and payer of new accounts unless a case says otherwise.
fn keeper() -> Keypair { wallet("keeper") }
fn operator() -> Keypair { wallet("operator") }
fn stranger() -> Keypair { wallet("stranger") }
fn bootstrap() -> Keypair { Keypair::new_from_array(ids::BOOTSTRAP_SEED) }

fn register() -> Address { key(ids::REGISTER) }
fn curve_program() -> Address { key(ids::CURVE) }
fn operator_proxy() -> Address { key(ids::OPERATOR_PROXY) }
fn third_party() -> Address { named("undeployed third-party program") }

fn pda(program: Address, seeds: &[&[u8]]) -> (Address, u8) { Address::find_program_address(seeds, &program) }
fn config_key() -> Address { pda(register(), &[b"rcfg"]).0 }
fn release_key(sequence: u64) -> Address { pda(register(), &[b"rels", &sequence.to_le_bytes()]).0 }
fn slot_key(mint: Address) -> Address { pda(register(), &[b"mnts", mint.as_ref()]).0 }
fn market_key(mint: Address, epoch: u16) -> (Address, u8) { pda(register(), &[b"mkti", mint.as_ref(), &epoch.to_le_bytes()]) }
fn curve_key(mint: Address, epoch: u16) -> (Address, u8) { pda(curve_program(), &[b"curv", mint.as_ref(), &epoch.to_le_bytes()]) }
fn programdata(program: Address) -> Address { pda(LOADER_V3, &[program.as_ref()]).0 }

/// The program this suite is about, as named below.
const PROGRAM: &str = "Register";
fn program_name(a: Address) -> String {
    let known = [(register(), "Register"), (curve_program(), "Curve"), (operator_proxy(), "OperatorProxy"), (key(ids::VERIFIER), "Verifier"),
                 (key(ids::WRAPPER), "Wrapper"), (SYSTEM, "System")];
    known.iter().find(|(k, _)| *k == a).map_or_else(|| a.to_string(), |(_, n)| n.to_string())
}

fn elf(role: &str) -> Vec<u8> {
    let var = format!("HARNESS_{role}_ELF");
    std::fs::read(std::env::var(&var).unwrap_or_else(|_| panic!("{var} not set"))).unwrap()
}

/// The programs and accounts a proposal names.
#[derive(Clone)]
struct Bundle {
    wrapper: Address, verifier: Address, feed: Address, components: Vec<Address>, vault: Address, pre_state: Address,
    handover: u16, verifier_iface: u16, time_offset: u16, slot_offset: u16, min_size: u32, schema: u64, policy: [u8; 32], qualification: [u8; 32],
}
impl Bundle {
    /// Release R1: three components and the evidence declaration of FEED v3 (section 7.8).
    fn r1() -> Self { Self::with_components(3) }
    /// Another evidence layout, which the Register must store and hash without interpreting it.
    fn generic_layout() -> Self { Self { time_offset: 93, slot_offset: 101, min_size: 288, ..Self::r1() } }
    /// A later release with its own Verifier.
    fn successor() -> Self { Self { verifier: key(ids::SUCCESSOR_VERIFIER), ..Self::r1() } }
    fn with_components(components: usize) -> Self {
        Self {
            wrapper: key(ids::WRAPPER), verifier: key(ids::VERIFIER), feed: key(ids::FEED),
            components: ids::COMPONENTS[..components].iter().map(|k| key(*k)).collect(), vault: key(ids::VAULT), pre_state: key(ids::PRE_STATE),
            handover: 1, verifier_iface: 1, time_offset: 93, slot_offset: 125, min_size: 304, schema: 0x1122_3344_5566_7788,
            policy: ids::POLICY, qualification: sha(&[b"qualification package"]),
        }
    }
    fn programs(&self) -> Vec<Address> {
        [self.wrapper, self.verifier, self.feed].into_iter().chain(self.components.iter().copied()).collect()
    }
}

/// One market of a mint: the accounts its graduation binds, and the release-specific rest.
#[derive(Clone)]
struct Market {
    mint: Address, epoch: u16, market: Address, aux: Address, pool: Address, share_mint: Address, evidence: Address, unit: u64,
    context: Address, adapter: Address, reference: Address,
}
impl Market {
    fn new(mint: &str, epoch: u16) -> Self {
        let n = |part: &str| named(&format!("{part} of {mint} epoch {epoch}"));
        Self {
            mint: named(mint), epoch, market: n("market"), aux: n("aux"), pool: n("pool"), share_mint: n("share mint"), evidence: n("evidence"),
            unit: 0xf7 + u64::from(epoch), context: n("matcher context"), adapter: n("adapter state"), reference: n("mint reference"),
        }
    }
    fn curve(&self) -> (Address, u8) { curve_key(self.mint, self.epoch) }
    fn record(&self) -> Address { market_key(self.mint, self.epoch).0 }
}
fn market_a(epoch: u16) -> Market { Market::new("mint A", epoch) }
fn market_b(epoch: u16) -> Market { Market::new("mint B", epoch) }

#[derive(Clone)]
struct World { sim: Sim }

impl World {
    /// Deployed programs, funded wallets and the accounts of the test bundle; no config.
    fn programs() -> Self {
        let mut sim = Sim::new(&std::env::var("HARNESS_PROFILE").expect("HARNESS_PROFILE"));
        sim.set_clock(1, 1);
        sim.add_program(register(), &elf("REGISTER"));
        for id in [curve_program(), operator_proxy()] {
            sim.add_program(id, &elf("PROXY"));
        }
        for id in [key(ids::VERIFIER), key(ids::SUCCESSOR_VERIFIER), named("second verifier")] {
            sim.add_program(id, &elf("VERIFIER"));
        }
        // Feed and components are never executed here, so any valid program stands in for them.
        for id in [key(ids::WRAPPER), key(ids::FEED), named("another program")].into_iter().chain(ids::COMPONENTS.map(key)) {
            sim.add_program(id, &elf("WRAPPER"));
        }
        sim.add_program_with_loader(named("program of loader v2"), &elf("WRAPPER"), LOADER_V2);
        let mut world = Self { sim };
        for k in [keeper(), operator(), bootstrap(), wallet("next operator"), stranger()] {
            world.sim.airdrop(&k.pubkey(), 100_000_000_000);
        }
        let least = world.rent(0);
        world.sim.airdrop(&wallet("poor payer").pubkey(), least);
        world.clock(BASE_SLOT, BASE_TIME);
        let mut mint = vec![0u8; 82];
        (mint[44], mint[45]) = (6, 1);
        // A freeze authority, as USDC has.
        mint[46] = 1;
        put(&mut mint, 50, named("issuer").as_ref());
        world.token_program_account(key(ids::QUOTE_MINT), mint);
        world.token_account(key(ids::VAULT), key(ids::QUOTE_MINT), 1);
        world.third_party(key(ids::PRE_STATE), vec![0; 104]);
        assert!(world.sim.conserves(key(ids::QUOTE_MINT)), "the supply of the quote mint is what the wallets hold");
        world
    }
    fn initialized(notice: u64) -> Self {
        let mut world = Self::programs();
        world.must(ix_initialize(operator().pubkey(), TARGET, FEE_BPS, notice, world.rent(256)), &[&bootstrap()]);
        world
    }
    /// Release 1 is the head; notice zero.
    fn with_head() -> Self {
        let mut world = Self::initialized(0);
        world.release();
        world
    }
    /// Epoch 0 of mint A is reserved.
    fn reserved() -> Self {
        let mut world = Self::with_head();
        world.reserve(&market_a(0));
        world
    }
    /// Epoch 0 of mint A has graduated.
    fn graduated() -> Self {
        let mut world = Self::reserved();
        world.commit(&market_a(0));
        world
    }

    fn rent(&self, size: usize) -> u64 { self.sim.minimum_balance_for_rent_exemption(size) }
    fn clock(&mut self, slot: u64, time: i64) { self.sim.set_clock(slot, time); }
    fn now(&self) -> (u64, i64) {
        let c = self.sim.get_sysvar::<Clock>();
        (c.slot, c.unix_timestamp)
    }
    fn data(&self, k: Address) -> Vec<u8> { self.sim.get_account(&k).map(|a| a.data).unwrap_or_default() }
    fn lamports(&self, k: Address) -> u64 { self.sim.get_account(&k).map_or(0, |a| a.lamports) }

    fn token_program_account(&mut self, k: Address, data: Vec<u8>) {
        let lamports = self.rent(data.len());
        self.sim.seed_wallet(k, Account { lamports, data, owner: TOKEN, executable: false, rent_epoch: 0 });
    }
    fn token_account(&mut self, k: Address, mint: Address, state: u8) {
        let mut d = vec![0u8; 165];
        put(&mut d, 0, mint.as_ref());
        put(&mut d, 32, named("vault owner").as_ref());
        d[108] = state;
        self.token_program_account(k, d);
    }
    /// An account of a program that is not deployed here: the Register must not trust its content.
    fn third_party(&mut self, k: Address, data: Vec<u8>) {
        let lamports = self.rent(data.len());
        self.sim.set_account(k, Account { lamports, data, owner: third_party(), executable: false, rent_epoch: 0 });
    }
    /// A third party's copy of the content of `of`, at its own address.
    fn copy_of(&mut self, of: Address) -> Address {
        let at = named(&format!("copy of {of}"));
        self.third_party(at, self.data(of));
        at
    }
    /// Direct write, which marks the state as constructed.
    fn patch(&mut self, k: Address, change: impl FnOnce(&mut Account)) {
        let mut a = self.sim.get_account(&k).unwrap_or_else(|| panic!("no account {k} to patch"));
        change(&mut a);
        self.sim.set_account(k, a);
    }
    /// A constructed account of the Register.
    fn register_account(&mut self, k: Address, data: Vec<u8>) {
        let lamports = self.rent(data.len());
        self.sim.set_account(k, Account { lamports, data, owner: register(), executable: false, rent_epoch: 0 });
    }

    /// What the test Verifier expects for one assertion: digest of data and keys in the order of
    /// sections 9.2, 9.3 and 6.2. A `code` other than zero makes it refuse.
    fn expect_assertion(&mut self, control: Address, kind: u8, data: &[u8], keys: &[Address], code: u64) {
        let mut d = self.data(control);
        d.resize(104, 0);
        let mut parts = vec![data];
        parts.extend(keys.iter().map(|k| k.as_ref()));
        put(&mut d, 0, &code.to_le_bytes());
        put(&mut d, 8 + 32 * (usize::from(kind) - 1), &sha(&parts));
        self.third_party(control, d);
    }
    fn expect_release(&mut self, b: &Bundle, code: u64) {
        let mut data = vec![1u8];
        data.extend(b.verifier_iface.to_le_bytes());
        data.extend(b.schema.to_le_bytes());
        data.push(b.components.len() as u8);
        let keys: Vec<Address> = [b.wrapper, b.feed, key(ids::QUOTE_MINT), b.vault, b.pre_state].into_iter().chain(b.components.iter().copied()).collect();
        self.expect_assertion(b.pre_state, 1, &data, &keys, code);
    }
    fn expect_resolved(&mut self, m: &Market, release: Address, code: u64) {
        self.expect_assertion(m.pool, 3, &[3], &[release, m.market, m.pool], code);
    }
    fn expect_operating(&mut self, m: &Market, release: Address, code: u64) {
        self.expect_assertion(m.pool, 2, &[2], &[release, m.market, m.aux, m.context, m.adapter, m.evidence, m.reference, m.pool], code);
    }

    // Steps that must succeed; their own cases check them one by one.
    fn must(&mut self, ix: Instruction, signers: &[&Keypair]) {
        let name = instruction_name(&ix);
        self.sim.expire_blockhash();
        let tx = transaction(&self.sim, &keeper(), signers, &[ix]);
        if let Err(e) = self.sim.send_transaction(tx) {
            panic!("setup step {name}: {:?}\n{}", e.err, e.meta.logs.join("\n"));
        }
    }
    fn propose(&mut self, b: &Bundle) -> Address {
        let release = release_key(self.config().next_sequence);
        self.expect_release(b, 0);
        self.must(ix_propose(self, b), &[&operator()]);
        release
    }
    fn activate(&mut self, release: Address) { self.must(ix_activate(operator().pubkey(), release), &[&operator()]); }
    /// The next release, proposed and activated (worlds with zero notice).
    fn release(&mut self) -> Address { self.release_of_bundle(&Bundle::r1()) }
    fn release_of_bundle(&mut self, b: &Bundle) -> Address {
        let release = self.propose(b);
        self.activate(release);
        release
    }
    fn reserve(&mut self, m: &Market) { self.must(ix_reserve(self, m), &[]); }
    fn commit(&mut self, m: &Market) { self.must(ix_commit(self, m), &[]); }
    fn release_of(&self, m: &Market) -> Address { key_at(&self.data(m.record()), 48) }
    fn resolve(&mut self, m: &Market) {
        let release = self.release_of(m);
        self.expect_resolved(m, release, 0);
        self.must(ix_mark_resolved(m, release), &[]);
    }
    fn recommend(&mut self, m: &Market) {
        let release = self.release_of(m);
        self.expect_operating(m, release, 0);
        self.must(ix_recommend(operator().pubkey(), m, release), &[&operator()]);
    }

    fn config(&self) -> ConfigV1 {
        let d = self.data(config_key());
        ConfigV1 {
            bump: d[8], operator: key_at(&d, 16), proposal: (d[9] == 1).then(|| (key_at(&d, 48), u64_at(&d, 80) as i64)), head: key_at(&d, 88),
            head_version: u64_at(&d, 120), next_sequence: u64_at(&d, 128), pending_release: key_at(&d, 136), params_version: u64_at(&d, 168),
            curve_target: u64_at(&d, 176), curve_fee_bps: u64_at(&d, 184), notice: u64_at(&d, 192),
        }
    }
    fn slot(&self, mint: Address) -> MintSlotV1 {
        let d = self.data(slot_key(mint));
        MintSlotV1 {
            bump: d[8], instance_bump: d[9], last_epoch: u16::from_le_bytes([d[10], d[11]]), committed: u32::from_le_bytes(d[12..16].try_into().unwrap()),
            mint: key_at(&d, 16), funding_curve: key_at(&d, 48), last_instance: key_at(&d, 80), recommended: key_at(&d, 112), last_release_seq: u64_at(&d, 144),
        }
    }
    fn executable_digest(&self, program: Address) -> [u8; 32] { sha(&[&self.data(programdata(program))[45..]]) }
    /// The record a proposal of `b` must write now.
    fn expected_release(&self, b: &Bundle) -> ReleaseV1 {
        let (now, config) = (self.now().1, self.config());
        ReleaseV1 {
            sequence: config.next_sequence, handover: b.handover, verifier_iface: b.verifier_iface, time_offset: b.time_offset, slot_offset: b.slot_offset,
            bump: pda(register(), &[b"rels", &config.next_sequence.to_le_bytes()]).1, status: 1, min_size: b.min_size, predecessor: config.head,
            wrapper: b.wrapper, verifier: b.verifier, feed: b.feed, quote: key(ids::QUOTE_MINT), token: TOKEN, vault: b.vault, pre_state: b.pre_state,
            components: b.components.clone(), policy: b.policy, qualification: b.qualification, schema: b.schema, proposed_at: now,
            eligible_at: now + config.notice as i64, activated_slot: 0, digests: b.programs().iter().map(|p| self.executable_digest(*p)).collect(),
        }
    }
    /// The record a graduation of `m` must write now.
    fn expected_market(&self, m: &Market) -> MarketInstanceV1 {
        let config = self.config();
        MarketInstanceV1 {
            bump: market_key(m.mint, m.epoch).1, resolved_slot: None, epoch: m.epoch, mint: m.mint, release: config.head, market: m.market, aux: m.aux,
            pool: m.pool, share_mint: m.share_mint, evidence: m.evidence, curve: m.curve().0, release_seq: config.head_version,
            committed_slot: self.now().0, unit_id: m.unit,
        }
    }
}
