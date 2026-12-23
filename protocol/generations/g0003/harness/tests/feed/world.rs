// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

const SYSTEM: Address = Address::new_from_array([0; 32]);
const INSTRUCTIONS: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
/// Local time at which most cases start, as in the examples of section 8.8.
const NOW: i64 = 1_000;

fn key(bytes: [u8; 32]) -> Address { Address::new_from_array(bytes) }
fn named(label: &str) -> Address { key(sha(&[b"perpup g0003 feed case: ", label.as_bytes()])) }
fn wallet(label: &str) -> Keypair { Keypair::new_from_array(named(label).to_bytes()) }
/// Fee payer, and payer of new accounts unless a case says otherwise.
fn keeper() -> Keypair { wallet("keeper") }
fn stranger() -> Keypair { wallet("stranger") }
fn publisher() -> Keypair { publisher_of(1) }
/// The publisher with this signer bit.
fn publisher_of(bit: u8) -> Keypair {
    Keypair::new_from_array(match bit { 1 => ids::PUBLISHER_SEED, 2 => ids::PUBLISHER_2_SEED, 4 => ids::PUBLISHER_3_SEED, _ => panic!("no publisher {bit}") })
}

fn feed() -> Address { key(ids::FEED) }
fn local_feed() -> Address { key(ids::LOCAL_FEED) }
fn successor() -> Address { key(ids::SUCCESSOR_FEED) }
fn threshold_feed() -> Address { key(ids::THRESHOLD_FEED) }
fn wsol() -> Address { key(ids::WSOL_MINT) }
fn token() -> Address { named("token X") }

fn pda(program: Address, seeds: &[&[u8]]) -> (Address, u8) { Address::find_program_address(seeds, &program) }
fn ref_key(feed: Address, mint: Address) -> (Address, u8) { pda(feed, &[b"mfix", mint.as_ref()]) }
fn price_key(feed: Address, mint: Address, unit: i8) -> (Address, u8) { pda(feed, &[b"mfed", mint.as_ref(), &[unit as u8]]) }
/// The record of the first publisher.
fn record_key(feed: Address, mint: Address, venue: u16, pool: &[u8; 32]) -> (Address, u8) { record_by(1, feed, mint, venue, pool) }
fn record_by(bit: u8, feed: Address, mint: Address, venue: u16, pool: &[u8; 32]) -> (Address, u8) {
    pda(feed, &[&(0x7665 + u32::from(venue) * 65_536).to_le_bytes(), mint.as_ref(), pool, &[bit]])
}

fn elf(role: &str) -> Vec<u8> {
    let var = format!("HARNESS_{role}_ELF");
    std::fs::read(std::env::var(&var).unwrap_or_else(|_| panic!("{var} not set"))).unwrap()
}

fn signer(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn writable(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn readonly(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn compute_limit(units: u32) -> Instruction {
    let mut data = vec![2];
    data.extend(units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

/// One signature over one message, with every part inside the instruction.
fn ix_ed25519(by: &Keypair, message: &[u8]) -> Instruction {
    let mut data = vec![1, 0];
    for v in [48u16, 0xffff, 16, 0xffff, 112, message.len() as u16, 0xffff] { data.extend(v.to_le_bytes()); }
    data.extend(by.pubkey().to_bytes());
    data.extend(by.sign_message(message).as_ref());
    data.extend(message);
    Instruction { program_id: ED25519, accounts: vec![], data }
}
fn ix_observe(feed: Address, record: Address, fund: u64) -> Instruction {
    let mut data = vec![0];
    data.extend(fund.to_le_bytes());
    Instruction { program_id: feed, accounts: vec![signer(keeper().pubkey()), writable(record), readonly(INSTRUCTIONS), readonly(SYSTEM)], data }
}
fn ix_init_ref(feed: Address, mint: Address, fund: u64) -> Instruction {
    let mut data = vec![3];
    data.extend(mint.as_ref());
    data.extend(fund.to_le_bytes());
    Instruction { program_id: feed, accounts: vec![signer(keeper().pubkey()), writable(ref_key(feed, mint).0), readonly(SYSTEM)], data }
}
fn ix_init_price(feed: Address, mint: Address, unit: i8, fund: u64) -> Instruction {
    let mut data = vec![4, unit as u8];
    data.extend(fund.to_le_bytes());
    let accounts = vec![signer(keeper().pubkey()), writable(price_key(feed, mint, unit).0), readonly(ref_key(feed, mint).0), readonly(SYSTEM)];
    Instruction { program_id: feed, accounts, data }
}
fn ix_publish(feed: Address, mint: Address, unit: i8) -> Instruction {
    Instruction { program_id: feed, accounts: vec![writable(price_key(feed, mint, unit).0), readonly(ref_key(feed, mint).0)], data: vec![5] }
}
/// Accounts 3 and 4 are the system program unless the round is two-hop or the program is a successor
/// whose mint has no history.
fn ix_aggregate(feed: Address, r: &Round, predecessor: Option<Address>) -> Instruction {
    let record = |i: usize| record_key(feed, r.mint, r.legs[i].venue, &r.legs[i].pool).0;
    let accounts = vec![
        writable(ref_key(feed, r.mint).0), readonly(record(0)), readonly(record(1)),
        readonly(if r.flags & 1 == 1 { ref_key(feed, wsol()).0 } else { SYSTEM }),
        readonly(predecessor.map_or(SYSTEM, |p| ref_key(p, r.mint).0)),
    ];
    Instruction { program_id: feed, accounts, data: vec![1] }
}

/// The FEED instruction inside a pair of verification and observation is the last one.
fn instruction_name(ix: &Instruction) -> String {
    let program = program_name(ix.program_id);
    if ![feed(), local_feed(), successor(), threshold_feed()].contains(&ix.program_id) {
        return program;
    }
    let op = match ix.data.first() { Some(0) => "Observe", Some(1) => "Aggregate", Some(3) => "InitMintRef", Some(4) => "InitPrice", Some(5) => "Publish", _ => "unknown" };
    format!("{program}.{op}")
}
fn program_name(a: Address) -> String {
    let known = [(feed(), "Feed"), (local_feed(), "LocalFeed"), (successor(), "SuccessorFeed"), (threshold_feed(), "ThresholdFeed"), (SYSTEM, "System"), (ED25519, "Ed25519"), (COMPUTE_BUDGET, "ComputeBudget")];
    known.iter().find(|(k, _)| *k == a).map_or_else(|| a.to_string(), |(_, n)| n.to_string())
}

#[derive(Clone)]
struct World { sim: Sim }

impl World {
    /// The four programs and funded wallets at local time `NOW`.
    fn new() -> Self {
        let mut sim = Sim::new(&std::env::var("HARNESS_PROFILE").expect("HARNESS_PROFILE"));
        sim.set_clock(1, 1);
        for (id, role) in [(feed(), "FEED"), (local_feed(), "LOCAL_FEED"), (successor(), "SUCCESSOR_FEED"), (threshold_feed(), "THRESHOLD_FEED")] {
            sim.add_program(id, &elf(role));
        }
        for k in [keeper(), stranger()] { sim.airdrop(&k.pubkey(), 100_000_000_000); }
        let least = sim.minimum_balance_for_rent_exemption(0);
        sim.airdrop(&wallet("poor payer").pubkey(), least);
        let mut world = Self { sim };
        world.at(NOW);
        world
    }
    /// Mint references of token X exist in the FEED and in its successor.
    fn ready() -> Self {
        let mut world = Self::new();
        for f in [feed(), successor()] { world.init(f, token()); }
        world
    }
    /// The FEED holds `r` for its mint, accepted at local time `now`.
    fn holding(r: &Round, now: i64) -> Self {
        let mut world = Self::ready();
        world.at(now);
        world.accept(feed(), r);
        world
    }

    fn at(&mut self, now: i64) -> &mut Self { self.clock(slot_at(now), now) }
    fn clock(&mut self, slot: u64, now: i64) -> &mut Self {
        self.sim.set_clock(slot, now);
        self
    }
    fn rent(&self, size: usize) -> u64 { self.sim.minimum_balance_for_rent_exemption(size) }
    fn data(&self, k: Address) -> Vec<u8> { self.sim.get_account(&k).map(|a| a.data).unwrap_or_default() }
    fn lamports(&self, k: Address) -> u64 { self.sim.get_account(&k).map_or(0, |a| a.lamports) }
    fn reference(&self, feed: Address, mint: Address) -> Vec<u8> { self.data(ref_key(feed, mint).0) }

    /// Direct write, which marks the state as constructed.
    fn patch(&mut self, k: Address, change: impl FnOnce(&mut Account)) {
        let mut a = self.sim.get_account(&k).unwrap_or_else(|| panic!("no account {k} to patch"));
        change(&mut a);
        self.sim.set_account(k, a);
    }
    /// A setup step that has to succeed.
    #[track_caller]
    fn must(&mut self, ixs: &[Instruction]) {
        let out = send(self, &[&keeper()], ixs);
        assert!(out.accepted, "setup {:?} failed: {} in {}", ixs.iter().map(instruction_name).collect::<Vec<_>>(), out.error, out.program);
    }
    fn init(&mut self, feed: Address, mint: Address) {
        let rent = self.rent(224);
        self.must(&[ix_init_ref(feed, mint, rent)]);
    }
    fn init_price(&mut self, feed: Address, mint: Address, unit: i8) {
        let rent = self.rent(304);
        self.must(&[ix_init_price(feed, mint, unit, rent)]);
    }
    /// Verification and observation of leg `i`.
    fn observation(&self, feed: Address, r: &Round, i: usize) -> [Instruction; 2] {
        let record = record_key(feed, r.mint, r.legs[i].venue, &r.legs[i].pool).0;
        [ix_ed25519(&publisher(), &r.message(feed, i)), ix_observe(feed, record, self.rent(192))]
    }
    /// Both records of the round.
    fn observe(&mut self, feed: Address, r: &Round) -> &mut Self {
        for i in 0..2 {
            let ixs = self.observation(feed, r, i);
            self.must(&ixs);
        }
        self
    }
    fn accept(&mut self, feed: Address, r: &Round) -> &mut Self {
        self.observe(feed, r);
        let none = u64_at(&[&self.reference(feed, r.mint)[9..10], &[0; 7]].concat(), 0) == 0;
        let predecessor = (feed == successor() && none).then(self::feed);
        self.must(&[ix_aggregate(feed, r, predecessor)]);
        self
    }
}
