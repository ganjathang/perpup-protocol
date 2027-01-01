// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Addresses, wallets and records of a platform with the real Register and Curve, for the suites that
// run both. The suite defines `ids`, `program_name` and `instruction_name`, and how a world starts.

const SYSTEM: Address = ZERO;
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const INCINERATOR: Address = Address::from_str_const("1nc1nerator11111111111111111111111111111111");
const INSTRUCTIONS: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const LOADER_V3: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const BASE_SLOT: u64 = 1_000;
const BASE_TIME: i64 = 1_760_000_000;
const TARGET: u64 = 500_000_000;
const FEE_BPS: u64 = 95;
/// The terms that an opener chooses. Together with the coin they are the offer.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Offer { target: u64, curve_fee: u16, trading_fee: u16, leverage: u8, kind: u8 }
const OFFER: Offer = Offer { target: TARGET, curve_fee: FEE_BPS as u16, trading_fee: generation_4_harness::TRADING_FEE_BPS as u16, leverage: 3, kind: 0 };
/// The same offer but for the trading fee.
#[allow(dead_code)]
const OTHER_FEE: Offer = Offer { trading_fee: generation_4_harness::OTHER_TRADING_FEE_BPS as u16, ..OFFER };
impl Offer {
    /// The digest that stands for the coin with these terms in every seed.
    fn id(&self, mint: Address) -> Address {
        key(sha(&[b"PUOFFER2", mint.as_ref(), &self.target.to_le_bytes(), &self.curve_fee.to_le_bytes(), &self.trading_fee.to_le_bytes(), &[self.leverage],
            price_key(mint, 1).as_ref(), &[self.kind]]))
    }
    /// The terms as the client's configuration names them.
    fn named(&self, mint: Address) -> serde_json::Value {
        serde_json::json!({ "target": self.target.to_string(), "curveFee": self.curve_fee, "tradingFee": self.trading_fee, "leverage": self.leverage, "kind": self.kind,
            "priceAccount": price_key(mint, 1).to_string() })
    }
}
const WALLET_QUOTE: u64 = 10_000_000_000_000;
/// Evidence declaration of release R1 (section 7.8).
const TIME_OFFSET: usize = 93;
const SLOT_OFFSET: usize = 125;
const EVIDENCE_SIZE: usize = 304;

fn key(bytes: [u8; 32]) -> Address { Address::new_from_array(bytes) }
fn named(label: &str) -> Address { key(sha(&[b"perpup g0003 curve case: ", label.as_bytes()])) }
fn wallet(label: &str) -> Keypair { Keypair::new_from_array(named(label).to_bytes()) }
/// Pays the transaction fees and nothing else.
fn keeper() -> Keypair { wallet("keeper") }
/// Creation payer of the curves, and of every graduation.
fn opener() -> Keypair { wallet("opener") }
fn operator() -> Keypair { wallet("operator") }
fn bootstrap() -> Keypair { Keypair::new_from_array(ids::BOOTSTRAP_SEED) }

thread_local! {
    /// Identities of a second release that stand in for those of `ids`; only the x1 suite sets any.
    static INSTEAD: std::cell::RefCell<Vec<([u8; 32], [u8; 32])>> = const { std::cell::RefCell::new(vec![]) };
}
/// What the release under test has in the place of an identity of `ids`.
fn of_release(id: [u8; 32]) -> [u8; 32] { INSTEAD.with_borrow(|known| known.iter().find(|(first, _)| *first == id).map_or(id, |(_, other)| *other)) }

fn register() -> Address { key(ids::REGISTER) }
fn curve_program() -> Address { key(ids::CURVE) }
fn wrapper() -> Address { key(of_release(ids::WRAPPER)) }
fn next_wrapper() -> Address { named("wrapper of the next release") }
fn verifier() -> Address { key(of_release(ids::VERIFIER)) }
/// The program whose records are this line's prices.
fn feed() -> Address { key(ids::PRICE) }
fn third_party() -> Address { named("undeployed third-party program") }
fn quote() -> Address { key(ids::QUOTE_MINT) }
fn treasury() -> Address { named("treasury token account") }

fn pda(program: Address, seeds: &[&[u8]]) -> (Address, u8) { Address::find_program_address(seeds, &program) }
fn config_key() -> Address { pda(register(), &[b"rcfg"]).0 }
fn release_key(sequence: u64) -> Address { pda(register(), &[b"rels", &sequence.to_le_bytes()]).0 }
fn slot_key(offer: Address) -> Address { pda(register(), &[b"mnts", offer.as_ref()]).0 }
fn programdata(program: Address) -> Address { pda(LOADER_V3, &[program.as_ref()]).0 }

fn elf(role: &str) -> Vec<u8> {
    let var = format!("HARNESS_{role}_ELF");
    std::fs::read(std::env::var(&var).unwrap_or_else(|_| panic!("{var} not set"))).unwrap()
}

/// One curve and the addresses that follow from it: its own from the offer and the epoch, the pool's from the curve.
#[derive(Clone, Copy)]
struct Site { mint: Address, terms: Offer, offer: Address, epoch: u16, key: Address, bump: u8 }
impl Site {
    fn new(mint: &str, epoch: u16) -> Self { Self::at(named(mint), epoch) }
    fn at(mint: Address, epoch: u16) -> Self { Self::with(mint, OFFER, epoch) }
    fn with(mint: Address, terms: Offer, epoch: u16) -> Self {
        let offer = terms.id(mint);
        let (key, bump) = pda(curve_program(), &[b"curv", offer.as_ref(), &epoch.to_le_bytes()]);
        Self { mint, terms, offer, epoch, key, bump }
    }
    fn own(&self, tag: &[u8; 4]) -> Address { pda(curve_program(), &[tag, self.key.as_ref()]).0 }
    fn indexed(&self, tag: &[u8; 4], nonce: u16) -> (Address, u8) { pda(curve_program(), &[tag, self.key.as_ref(), &nonce.to_le_bytes()]) }
    fn escrow(&self) -> Address { self.own(b"escr") }
    fn fee_escrow(&self) -> Address { self.own(b"fesc") }
    fn shares(&self, nonce: u16) -> Address { self.indexed(b"shar", nonce).0 }
    fn pool_under(&self, wrapper: Address) -> (Address, u8) { pda(wrapper, &[b"curv", self.key.as_ref(), &self.epoch.to_le_bytes()]) }
    fn record(&self) -> (Address, u8) { pda(register(), &[b"mkti", self.offer.as_ref(), &self.epoch.to_le_bytes()]) }
}
fn site_a() -> Site { Site::new("mint A", 0) }
fn site_b() -> Site { Site::new("mint B", 0) }

/// Issuer of the quote mint. It can freeze accounts of a mint with a freeze authority, as the issuer
/// of USDC can.
fn issuer() -> Keypair { wallet("issuer") }
/// Nothing is issued yet: the seeded wallets raise the supply.
fn quote_mint_bytes(freezable: bool) -> Vec<u8> {
    let mut d = mint_bytes(issuer().pubkey(), 0);
    if freezable {
        d[46] = 1;
        put(&mut d, 50, issuer().pubkey().as_ref());
    }
    d
}

/// Token accounts of a test user.
fn quote_of(user: &str) -> Address { named(&format!("quote account of {user}")) }
const ASSOCIATED: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
/// The address the Associated Token program gives the account of `owner` for `mint`.
fn associated(owner: Address, mint: Address) -> Address { pda(ASSOCIATED, &[owner.as_ref(), TOKEN.as_ref(), mint.as_ref()]).0 }
fn shares_of(user: &str, mint: Address) -> Address { associated(wallet(user).pubkey(), mint) }

#[derive(Clone)]
struct World { sim: Sim }

impl World {
    fn rent(&self, size: usize) -> u64 { self.sim.minimum_balance_for_rent_exemption(size) }
    /// `rentBase` and `rentPerByte` as a client derives them.
    fn rent_terms(&self) -> (u64, u64) { (self.rent(0), self.rent(1) - self.rent(0)) }
    fn clock(&mut self, slot: u64, time: i64) { self.sim.set_clock(slot, time); }
    fn now(&self) -> (u64, i64) {
        let c = self.sim.get_sysvar::<Clock>();
        (c.slot, c.unix_timestamp)
    }
    fn wait(&mut self, seconds: i64) {
        let (slot, now) = self.now();
        self.clock(slot + 1, now + seconds);
    }
    fn data(&self, k: Address) -> Vec<u8> { self.sim.get_account(&k).map(|a| a.data).unwrap_or_default() }
    fn lamports(&self, k: Address) -> u64 { self.sim.get_account(&k).map_or(0, |a| a.lamports) }
    fn exists(&self, k: Address) -> bool { self.lamports(k) > 0 }
    fn tokens(&self, k: Address) -> u64 { let d = self.data(k); if d.len() == 165 { u64_at(&d, 64) } else { 0 } }
    fn supply(&self, mint: Address) -> u64 { u64_at(&self.data(mint), 36) }
    fn curve(&self, site: &Site) -> CurveV1 { CurveV1(self.data(site.key)) }
    fn head_version(&self) -> u64 { u64_at(&self.data(config_key()), 120) }
    fn head(&self) -> Address { key_at(&self.data(config_key()), 88) }
    /// The release the money of `site` graduates into and its version: the head as long as no share
    /// exists, then the one the first purchase stored.
    fn destination(&self, site: &Site) -> (Address, u64) {
        let c = self.curve(site);
        if self.supply(c.key(crv::SHARES)) == 0 { (self.head(), self.head_version()) } else { (c.key(crv::RELEASE), c.u(crv::HEAD)) }
    }
    /// Token account `k` as it is, with another amount.
    fn with_tokens(&self, k: Address, amount: u64) -> Vec<u8> {
        let mut d = self.data(k);
        put(&mut d, 64, &amount.to_le_bytes());
        d
    }
    fn with_supply(&self, mint: Address, supply: u64) -> Vec<u8> {
        let mut d = self.data(mint);
        put(&mut d, 36, &supply.to_le_bytes());
        d
    }

    /// A mint or token account of a test user or a third party.
    fn seed(&mut self, k: Address, data: Vec<u8>) {
        let lamports = self.rent(data.len());
        self.sim.seed_wallet(k, Account { lamports, data, owner: TOKEN, executable: false, rent_epoch: 0 });
    }
    /// A coin of the source cluster for which this cluster has no account.
    fn absent_coin(&self, name: &str) -> Address {
        let k = named(name);
        assert!(self.data(k).is_empty(), "{name} has no account");
        k
    }
    /// A mint of the Token-2022 program: 82 bytes of mint, padding and the account type.
    fn token_2022_coin(&mut self, name: &str) -> Address {
        let k = named(name);
        let mut data = mint_bytes(named("issuer"), 1_000_000);
        data.resize(166, 0);
        data[165] = 1;
        let lamports = self.rent(data.len());
        let owner: Address = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb".parse().unwrap();
        self.sim.set_account(k, Account { lamports, data, owner, executable: false, rent_epoch: 0 });
        k
    }
    /// The account in which `user` keeps shares of `mint`.
    fn share_account(&mut self, user: &str, mint: Address) -> Address {
        let k = shares_of(user, mint);
        if !self.exists(k) { self.seed(k, token_bytes(mint, wallet(user).pubkey(), 0)); }
        k
    }
    /// An account of a program that is not deployed here.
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
    fn patch_u64(&mut self, k: Address, at: usize, value: u64) { self.patch(k, |a| put(&mut a.data, at, &value.to_le_bytes())); }

    // Steps that must succeed; their own cases check them one by one.
    #[track_caller]
    fn must(&mut self, ixs: &[Instruction], signers: &[&Keypair]) {
        self.sim.expire_blockhash();
        let tx = transaction(&self.sim, &keeper(), signers, ixs);
        if let Err(e) = self.sim.send_transaction(tx) {
            panic!("setup step {:?}: {:?}\n{}", ixs.iter().map(instruction_name).collect::<Vec<_>>(), e.err, e.meta.logs.join("\n"));
        }
    }
    fn run(&mut self, step: impl FnOnce(&mut World) -> Step) {
        let step = step(self);
        self.must(&step.ixs, &step.signers.iter().collect::<Vec<_>>());
    }
    /// The same, signed and paid by nobody but this user.
    fn run_by(&mut self, user: &str, step: impl FnOnce(&mut World) -> Step) {
        let step = step(self);
        let out = send_by(self, &wallet(user), &[], &step.ixs);
        assert!(out.accepted, "{} by {user}: {} from {}", step.name, out.error, out.program);
    }
    /// The next release, proposed and activated by the operator.
    fn release(&mut self, wrapper: Address) -> Address {
        let release = self.propose(wrapper);
        self.must(&[ix_activate(release)], &[&operator()]);
        release
    }
    fn propose(&mut self, wrapper: Address) -> Address {
        let release = release_key(u64_at(&self.data(config_key()), 128));
        self.must(&[compute_limit(1_400_000), ix_propose(self, wrapper, release)], &[&operator(), &opener()]);
        release
    }
}
