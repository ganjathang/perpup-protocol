// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// LiteSVM tests of the curve-first-1 FEED program (test profile: fixture publisher key) on upstream's harness,
// built with LiteSVM's `precompiles` feature so the runtime verifies the Ed25519 precompile instruction exactly as
// Agave does (sources/feed/test.sh prepares that runner; upstream's svm-runner is not modified).
// Every refusal asserts its exact error and that every writable account keeps all of its bytes, owner and
// lamports (only the fee payer pays the fee). The client helpers below are also used by the Launch tests
// (rehearsal/launch/launch_tests.rs) to write evidence through FEED instead of injecting accounts.
use super::*;
use sha2::{Digest, Sha256};
use std::sync::atomic::{AtomicU64, Ordering};

include!("perpup_feed_terms.rs");
include!("perpup_launch_elf_hashes.rs");

pub(crate) const E_FEED_BAD_ACCOUNTS: u32 = 1001;
pub(crate) const E_FEED_BAD_SYSVAR: u32 = 1002;
pub(crate) const E_FEED_NO_SIGNATURE: u32 = 1003;
pub(crate) const E_FEED_BAD_PUBLISHER: u32 = 1004;
pub(crate) const E_FEED_BAD_DOMAIN: u32 = 1005;
pub(crate) const E_FEED_BAD_PAIR: u32 = 1006;
pub(crate) const E_FEED_BAD_VENUE: u32 = 1007;
pub(crate) const E_FEED_BAD_RECORD: u32 = 1008;
pub(crate) const E_FEED_BAD_PRICE: u32 = 1009;
pub(crate) const E_FEED_STALE: u32 = 1010;
pub(crate) const E_FEED_REPLAYED: u32 = 1011;
pub(crate) const E_FEED_DISAGREE: u32 = 1013;
pub(crate) const E_FEED_SAME_POOL: u32 = 1014;
pub(crate) const E_FEED_WIDE_CONFIDENCE: u32 = 1015;
/// solana-precompile-error PrecompileError::InvalidSignature, reported for instruction 0 (the Ed25519 check).
const PRECOMPILE_BAD_SIGNATURE: &str = "InstructionError(0, Custom(2))";

pub(crate) const ED25519_PROGRAM: Address = Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
pub(crate) const INSTRUCTIONS_SYSVAR: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const RENT: Address = Address::from_str_const("SysvarRent111111111111111111111111111111111");
const DOMAIN: &[u8; 16] = b"PERPUP_FEED_OBS1";
const MSG_LEN: usize = 256;
pub(crate) const RECORD_SIZE: usize = 224;
pub(crate) const FEED_SIZE: usize = 216;
const PYTH_DISC: [u8; 8] = [34, 241, 35, 99, 157, 126, 244, 205];
const MAX_PRICE_E6: u64 = 1_000_000_000_000;
const FEED_TEST_PROGRAM: [u8; 32] = [0x46; 32];

/// Mainnet slots of signed observations: strictly increasing across every test in this process.
static MAINNET_SLOT: AtomicU64 = AtomicU64::new(300_000_000);
pub(crate) fn next_mainnet_slot() -> u64 { MAINNET_SLOT.fetch_add(10, Ordering::SeqCst) }

/// The FEED ELF build.sh recorded in build-receipt.json, checked byte for byte.
pub(crate) fn feed_elf(name: &str) -> Vec<u8> {
    assert_eq!(name, "perpup_feed.so");
    let bytes = std::fs::read(crate::repo_root().join("build").join(name)).unwrap_or_else(|e| panic!("build/{name} missing ({e})"));
    let actual: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(actual, RECEIPT_SHA256_FEED, "{name} is not the ELF build.sh recorded");
    bytes
}

/// The labelled fixture publisher of the test profile (sources/feed/feed-constants.mjs testPublisherSeed).
pub(crate) fn feed_publisher() -> Keypair {
    let seed: [u8; 32] = Sha256::digest(b"perpup curve-first-1 test fixture: publisher").into();
    let kp = Keypair::new_from_array(seed);
    assert_eq!(kp.pubkey().to_bytes(), FEED_PUBLISHER, "fixture publisher matches the compiled key");
    kp
}

/// One observation as the publisher signs it (the signed observation message of the FEED program).
#[derive(Clone)]
pub(crate) struct Obs {
    pub tag: [u8; 16],
    pub genesis: [u8; 32],
    pub program: Address,
    pub mint: [u8; 32],
    pub quote: [u8; 32],
    pub venue: u16,
    pub base_decimals: u8,
    pub quote_decimals: u8,
    pub reserved: u32,
    pub dex: [u8; 32],
    pub pool: [u8; 32],
    pub price: u64,
    pub conf: u64,
    pub obs_slot: u64,
    pub obs_time: i64,
    pub signed_slot: u64,
}

/// A deterministic stand-in for the Mainnet pool of `mint` on venue `venue`.
pub(crate) fn pool_of(mint: &[u8; 32], venue: u16) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"pool");
    h.update(mint);
    h.update(venue.to_le_bytes());
    h.finalize().into()
}

impl Obs {
    /// A valid observation of registry entry `index` at Devnet slot `slot` and Mainnet time `ts`.
    pub(crate) fn new(program: Address, mint: [u8; 32], index: usize, price: u64, slot: u64, ts: i64) -> Obs {
        let (venue, dex) = FEED_VENUES[index];
        Obs { tag: *DOMAIN, genesis: FEED_GENESIS, program, mint, quote: FEED_QUOTE_MINT, venue, base_decimals: 9,
            quote_decimals: FEED_QUOTE_DECIMALS, reserved: 0, dex, pool: pool_of(&mint, venue), price,
            conf: price / 1_000, obs_slot: next_mainnet_slot(), obs_time: ts, signed_slot: slot }
    }

    pub(crate) fn message(&self) -> Vec<u8> {
        let mut m = Vec::with_capacity(MSG_LEN);
        m.extend_from_slice(&self.tag);
        m.extend_from_slice(&self.genesis);
        m.extend_from_slice(self.program.as_ref());
        m.extend_from_slice(&self.mint);
        m.extend_from_slice(&self.quote);
        m.extend_from_slice(&self.venue.to_le_bytes());
        m.push(self.base_decimals);
        m.push(self.quote_decimals);
        m.extend_from_slice(&self.reserved.to_le_bytes());
        m.extend_from_slice(&self.dex);
        m.extend_from_slice(&self.pool);
        for v in [self.price, self.conf, self.obs_slot, self.obs_time as u64, self.signed_slot] {
            m.extend_from_slice(&v.to_le_bytes());
        }
        assert_eq!(m.len(), MSG_LEN);
        m
    }
}

/// The Ed25519 precompile instruction solana-ed25519-program builds for one signature (offsets in itself).
pub(crate) fn ed25519_ix(signer: &Keypair, message: &[u8]) -> Instruction {
    let signature = signer.sign_message(message);
    let mut data = vec![1u8, 0];
    for v in [48u16, u16::MAX, 16, u16::MAX, 112, message.len() as u16, u16::MAX] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data.extend_from_slice(signer.pubkey().as_ref());
    data.extend_from_slice(signature.as_ref());
    data.extend_from_slice(message);
    Instruction { program_id: ED25519_PROGRAM, accounts: vec![], data }
}

pub(crate) fn record_address(program: &Address, mint: &[u8; 32], venue: u16) -> Address {
    let v = venue.to_le_bytes();
    Address::find_program_address(&[&[b'e', b'v', v[0], v[1]], mint], program).0
}

pub(crate) fn feed_address(program: &Address, mint: &[u8; 32]) -> Address {
    Address::find_program_address(&[b"mfed", mint], program).0
}

pub(crate) fn ix_observe(program: Address, payer: Address, record: Address) -> Instruction {
    Instruction { program_id: program, data: vec![0], accounts: vec![
        AccountMeta::new(payer, true), AccountMeta::new(record, false), AccountMeta::new_readonly(INSTRUCTIONS_SYSVAR, false),
        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false), AccountMeta::new_readonly(RENT, false)] }
}

pub(crate) fn ix_aggregate(program: Address, payer: Address, feed: Address, a: Address, b: Address) -> Instruction {
    Instruction { program_id: program, data: vec![1], accounts: vec![
        AccountMeta::new(payer, true), AccountMeta::new(feed, false), AccountMeta::new_readonly(a, false),
        AccountMeta::new_readonly(b, false), AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        AccountMeta::new_readonly(RENT, false)] }
}

/// The two instructions a relayer sends for one observation: the publisher's signature check, then Observe.
pub(crate) fn observe_ixs(o: &Obs, signer: &Keypair, payer: Address) -> Vec<Instruction> {
    vec![ed25519_ix(signer, &o.message()), ix_observe(o.program, payer, record_address(&o.program, &o.mint, o.venue))]
}

/// Records of registry entries 0 and 1 for `mint` at prices `pa`, `pb`, then the market feed from both, all in
/// one transaction relayed by `relayer`. Returns (record A, record B, market feed).
pub(crate) fn publish_two_venues(svm: &mut LiteSVM, program: Address, relayer: &Keypair, mint: [u8; 32], pa: u64, pb: u64,
    conf_a: u64, slot: u64, ts: i64) -> Result<(Address, Address, Address), String> {
    let publisher = feed_publisher();
    let mut a = Obs::new(program, mint, 0, pa, slot, ts);
    a.conf = conf_a;
    let b = Obs::new(program, mint, 1, pb, slot, ts);
    let (ra, rb, f) = (record_address(&program, &mint, a.venue), record_address(&program, &mint, b.venue), feed_address(&program, &mint));
    let mut ixs = observe_ixs(&a, &publisher, relayer.pubkey());
    ixs.extend(observe_ixs(&b, &publisher, relayer.pubkey()));
    ixs.push(ix_aggregate(program, relayer.pubkey(), f, ra, rb));
    send_ixs_try(svm, &ixs, relayer, &[relayer])?;
    Ok((ra, rb, f))
}

/// Expected record bytes for observation `o` (layout Feed.lean RecOff).
pub(crate) fn expected_record(o: &Obs, bump: u8) -> Vec<u8> {
    let mut d = vec![0u8; RECORD_SIZE];
    d[0..8].copy_from_slice(b"PUEVID02");
    d[8..40].copy_from_slice(&o.mint);
    d[40..48].copy_from_slice(&(o.venue as u64).to_le_bytes());
    d[48..80].copy_from_slice(&o.dex);
    d[80..112].copy_from_slice(&o.pool);
    for (off, v) in [(112, o.price), (120, o.conf), (128, o.obs_slot), (136, o.obs_time as u64), (144, o.signed_slot)] {
        d[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }
    d[152..184].copy_from_slice(&FEED_PUBLISHER);
    d[184..216].copy_from_slice(&o.quote);
    d[216] = o.base_decimals;
    d[217] = o.quote_decimals;
    d[218] = bump;
    d
}

struct FeedEnv { svm: LiteSVM, program: Address, relayer: Keypair, slot: u64, ts: i64 }

impl FeedEnv {
    fn new() -> FeedEnv {
        let mut svm = LiteSVM::new();
        let program = Address::from(FEED_TEST_PROGRAM);
        svm.add_program(program, &feed_elf("perpup_feed.so")).unwrap();
        // A relayer unrelated to the publisher.
        let relayer = Keypair::new();
        svm.airdrop(&relayer.pubkey(), 10_000_000_000).unwrap();
        let mut e = FeedEnv { svm, program, relayer, slot: 1_000, ts: 1_760_000_000 };
        e.set_clock();
        e
    }
    fn set_clock(&mut self) {
        let mut clock: Clock = self.svm.get_sysvar();
        clock.slot = self.slot;
        clock.unix_timestamp = self.ts;
        self.svm.set_sysvar(&clock);
        self.svm.expire_blockhash();
    }
    fn advance(&mut self, slots: u64, secs: i64) { self.slot += slots; self.ts += secs; self.set_clock(); }
    fn obs(&self, mint: [u8; 32], index: usize, price: u64) -> Obs { Obs::new(self.program, mint, index, price, self.slot, self.ts - 2) }
    fn send(&mut self, ixs: &[Instruction]) -> Result<u64, String> {
        let r = self.relayer.insecure_clone();
        send_ixs_try(&mut self.svm, ixs, &r, &[&r])
    }
    fn data(&self, a: &Address) -> Vec<u8> { self.svm.get_account(a).unwrap().data }

    /// Refusal with `needle` in the error; every writable account keeps all bytes, owner and lamports
    /// (the relayer, as fee payer, only pays the fee).
    fn refused(&mut self, ixs: &[Instruction], needle: &str, label: &str) {
        let mut keys: Vec<Address> = Vec::new();
        for ix in ixs { for m in &ix.accounts { if m.is_writable && !keys.contains(&m.pubkey) { keys.push(m.pubkey); } } }
        let before: Vec<(Address, Option<Account>)> = keys.iter().map(|k| (*k, self.svm.get_account(k))).collect();
        let err = self.send(ixs).err().unwrap_or_else(|| panic!("{label}: must be refused"));
        assert!(err.contains(needle), "{label}: expected {needle}, got {err}");
        for (k, old) in before {
            let now = self.svm.get_account(&k);
            match (&old, &now) {
                (Some(o), Some(n)) => {
                    assert_eq!(o.data, n.data, "{label}: data of {k} changed");
                    assert_eq!(o.owner, n.owner, "{label}: owner of {k} changed");
                    if k != self.relayer.pubkey() { assert_eq!(o.lamports, n.lamports, "{label}: lamports of {k} changed"); }
                }
                (None, None) => {}
                (None, Some(n)) => assert!(n.lamports == 0 && n.data.is_empty(), "{label}: {k} was created"),
                (Some(_), None) => panic!("{label}: {k} disappeared"),
            }
        }
    }
    fn refused_code(&mut self, ixs: &[Instruction], code: u32, label: &str) {
        self.refused(ixs, &format!("Custom({code})"), label);
    }
}

#[test]
fn feed_observe_from_any_relayer_writes_exactly_the_signed_fields() {
    let mut e = FeedEnv::new();
    let mint = [0x31u8; 32];
    let o = e.obs(mint, 0, 151_250_000);
    let record = record_address(&e.program, &mint, o.venue);
    let (_, bump) = { let v = o.venue.to_le_bytes(); Address::find_program_address(&[&[b'e', b'v', v[0], v[1]], &mint], &e.program) };
    let before = e.svm.get_account(&e.relayer.pubkey()).unwrap().lamports;
    let ixs = observe_ixs(&o, &feed_publisher(), e.relayer.pubkey());
    let r = e.relayer.insecure_clone();
    let (cu, wire) = send_ixs_ok_measured(&mut e.svm, &ixs, &r, &[&r]);
    println!("PERPUP_FEED {{\"instruction\":\"observeCreate\",\"cu\":{cu},\"wireBytes\":{wire}}}");
    let acc = e.svm.get_account(&record).unwrap();
    assert_eq!(acc.owner, e.program, "record owned by FEED");
    assert_eq!(acc.data, expected_record(&o, bump), "record holds exactly the signed fields");
    let rent = e.svm.minimum_balance_for_rent_exemption(RECORD_SIZE);
    assert_eq!(acc.lamports, rent, "record is rent-exempt, funded by the relayer");
    assert_eq!(before - e.svm.get_account(&e.relayer.pubkey()).unwrap().lamports, rent + 2 * 5_000, "relayer pays rent and two signatures");

    // A newer observation of the same pool overwrites only the observation fields.
    e.advance(5, 2);
    let o2 = Obs { price: 152_000_000, conf: 30_000, ..e.obs(mint, 0, 0) };
    let ixs = observe_ixs(&o2, &feed_publisher(), e.relayer.pubkey());
    let (cu, _) = send_ixs_ok_measured(&mut e.svm, &ixs, &r, &[&r]);
    println!("PERPUP_FEED {{\"instruction\":\"observeUpdate\",\"cu\":{cu}}}");
    assert_eq!(e.data(&record), expected_record(&o2, bump), "updated record");
}

#[test]
fn feed_observe_refusals_leave_every_byte_unchanged() {
    let mut e = FeedEnv::new();
    let mint = [0x32u8; 32];
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    let first = e.obs(mint, 0, 100_000_000);
    e.send(&observe_ixs(&first, &publisher, relayer)).unwrap();
    e.advance(3, 1);
    let base = e.obs(mint, 0, 101_000_000);
    let signed = |o: &Obs| observe_ixs(o, &feed_publisher(), relayer);

    // Signature and authority.
    let stranger = Keypair::new();
    e.refused_code(&observe_ixs(&base, &stranger, relayer), E_FEED_BAD_PUBLISHER, "signed by a key other than the publisher");
    for (label, tamper) in [
        ("price altered after signing", 216usize),
        ("venue altered after signing", 144),
        ("pool altered after signing", 184),
        ("program id altered after signing", 48),
        ("genesis altered after signing", 16),
    ] {
        let mut ixs = signed(&base);
        ixs[0].data[112 + tamper] ^= 1;
        e.refused(&ixs, PRECOMPILE_BAD_SIGNATURE, label);
    }
    let mut ixs = signed(&base);
    ixs.remove(0);
    e.refused_code(&ixs, E_FEED_NO_SIGNATURE, "no Ed25519 instruction");
    let mut ixs = signed(&base);
    ixs.insert(1, Instruction { program_id: Address::from_str_const("ComputeBudget111111111111111111111111111111"), accounts: vec![],
        data: { let mut d = vec![2u8]; d.extend_from_slice(&400_000u32.to_le_bytes()); d } });
    e.refused_code(&ixs, E_FEED_NO_SIGNATURE, "Ed25519 instruction not immediately before");
    let mut ixs = signed(&base);
    let fake = Keypair::new().pubkey();
    e.svm.set_account(fake, Account { lamports: 1_000_000, data: e.svm.get_account(&INSTRUCTIONS_SYSVAR).map(|a| a.data).unwrap_or_else(|| vec![0; 64]),
        owner: SYSTEM_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    ixs[1].accounts[2].pubkey = fake;
    e.refused_code(&ixs, E_FEED_BAD_SYSVAR, "substituted Instructions sysvar");

    // Signed by the publisher but not for this cluster, program or pair.
    // The Observe instruction always goes to this FEED and the record of the base observation's venue; only the
    // signed message differs (record address checks have their own cases below).
    let program = e.program;
    let base_record = record_address(&program, &mint, base.venue);
    let mut wrong = |f: &dyn Fn(&mut Obs), code: u32, label: &str| {
        let mut o = base.clone();
        o.obs_slot = next_mainnet_slot();
        f(&mut o);
        let mut ixs = signed(&o);
        ixs[1] = ix_observe(program, relayer, base_record);
        e.refused_code(&ixs, code, label);
    };
    wrong(&|o| o.tag[15] = b'2', E_FEED_BAD_DOMAIN, "other domain tag");
    wrong(&|o| o.genesis[0] ^= 1, E_FEED_BAD_DOMAIN, "other cluster genesis");
    wrong(&|o| o.program = Address::new_unique(), E_FEED_BAD_DOMAIN, "other FEED program id");
    wrong(&|o| o.quote[0] ^= 1, E_FEED_BAD_PAIR, "other quote mint");
    wrong(&|o| o.quote_decimals += 1, E_FEED_BAD_PAIR, "other quote decimals");
    wrong(&|o| o.reserved = 1, E_FEED_BAD_PAIR, "reserved bytes set");
    wrong(&|o| o.base_decimals = 6, E_FEED_BAD_PAIR, "base decimals changed for an existing record");
    wrong(&|o| { o.venue = 9; }, E_FEED_BAD_VENUE, "unregistered venue");
    wrong(&|o| { o.dex = FEED_VENUES[1].1; }, E_FEED_BAD_VENUE, "venue 1 bound to venue 2's DEX program");
    wrong(&|o| { o.pool = [0; 32]; }, E_FEED_BAD_VENUE, "zero pool");
    wrong(&|o| { o.pool[0] ^= 1; }, E_FEED_BAD_RECORD, "other pool for an existing record");
    wrong(&|o| { o.price = 0; }, E_FEED_BAD_PRICE, "zero price");
    wrong(&|o| { o.price = MAX_PRICE_E6 + 1; o.conf = 0; }, E_FEED_BAD_PRICE, "price above upstream MAX_PRICE");
    wrong(&|o| { o.conf = o.price * FEED_MAX_CONF_BPS / 10_000 + 1; }, E_FEED_WIDE_CONFIDENCE, "confidence above MAX_CONF_BPS of price");
    // Freshness of the signed Devnet slot and of the Mainnet observation itself.
    wrong(&|o| { o.signed_slot -= FEED_MAX_AGE_SLOTS + 1; }, E_FEED_STALE, "signed Devnet slot too old");
    wrong(&|o| { o.signed_slot += 1; }, E_FEED_STALE, "signed Devnet slot in the future");
    wrong(&|o| { o.obs_time -= FEED_MAX_OBSERVATION_AGE_SECONDS as i64 - 1; }, E_FEED_STALE, "Mainnet observation too old");
    wrong(&|o| { o.obs_time += FEED_MAX_CLOCK_SKEW_SECONDS as i64 + 3; }, E_FEED_STALE, "Mainnet observation too far ahead");
    // Replay and ordering.
    let replay = observe_ixs(&first, &publisher, relayer);
    e.refused_code(&replay, E_FEED_REPLAYED, "the first observation relayed again");
    let mut same_time = base.clone();
    same_time.obs_time = first.obs_time;
    e.refused_code(&signed(&same_time), E_FEED_REPLAYED, "same Mainnet time, newer Mainnet slot");
    let mut earlier = base.clone();
    earlier.obs_time = first.obs_time - 1;
    e.refused_code(&signed(&earlier), E_FEED_REPLAYED, "earlier Mainnet time");
    // Record address: another venue's PDA, and a non-canonical address.
    let mut ixs = signed(&base);
    ixs[1].accounts[1].pubkey = record_address(&e.program, &mint, FEED_VENUES[1].0);
    e.refused_code(&ixs, E_FEED_BAD_RECORD, "record of another venue");
    let mut ixs = signed(&base);
    ixs[1].accounts[1].pubkey = Keypair::new().pubkey();
    e.refused_code(&ixs, E_FEED_BAD_RECORD, "record at a look-alike address");
    // The valid observation still goes through afterwards.
    e.send(&signed(&base)).unwrap();
}

#[test]
fn feed_aggregate_writes_the_pyth_layout_from_two_fresh_venues() {
    let mut e = FeedEnv::new();
    let mint = [0x33u8; 32];
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    let mut a = e.obs(mint, 0, 200_000_000);
    a.conf = 150_000;
    let mut b = e.obs(mint, 1, 201_000_001);
    b.conf = 90_000;
    b.obs_time -= 3;
    let mut ixs = observe_ixs(&a, &publisher, relayer);
    ixs.extend(observe_ixs(&b, &publisher, relayer));
    e.send(&ixs).unwrap();
    let (ra, rb, f) = (record_address(&e.program, &mint, a.venue), record_address(&e.program, &mint, b.venue), feed_address(&e.program, &mint));
    let r = e.relayer.insecure_clone();
    let (cu, _) = send_ixs_ok_measured(&mut e.svm, &[ix_aggregate(e.program, relayer, f, ra, rb)], &r, &[&r]);
    println!("PERPUP_FEED {{\"instruction\":\"aggregateCreate\",\"cu\":{cu}}}");
    let acc = e.svm.get_account(&f).unwrap();
    assert_eq!(acc.owner, e.program);
    let mut want = vec![0u8; FEED_SIZE];
    want[0..8].copy_from_slice(&PYTH_DISC);
    want[8..40].copy_from_slice(e.program.as_ref());
    want[40] = 1;
    want[41..73].copy_from_slice(&mint);
    let price: u64 = 200_000_000 + 1_000_001 / 2;
    let conf: u64 = 150_000 + (1_000_001 - 1_000_001 / 2);
    want[73..81].copy_from_slice(&price.to_le_bytes());
    want[81..89].copy_from_slice(&conf.to_le_bytes());
    want[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    want[93..101].copy_from_slice(&b.obs_time.to_le_bytes());
    want[101..109].copy_from_slice(&0u64.to_le_bytes());
    want[109..117].copy_from_slice(&price.to_le_bytes());
    want[117..125].copy_from_slice(&conf.to_le_bytes());
    want[125..133].copy_from_slice(&e.slot.to_le_bytes());
    want[136..168].copy_from_slice(ra.as_ref());
    want[168..200].copy_from_slice(rb.as_ref());
    want[200..208].copy_from_slice(&a.obs_time.to_le_bytes());
    want[208..216].copy_from_slice(&b.obs_time.to_le_bytes());
    assert_eq!(acc.data, want, "market feed: mean, widened confidence, older observation time, posted at this slot, sources");

    // Refusals.
    // Aggregating the same two records at the same times again is a no-op (either order): success, every byte of
    // the feed unchanged, so Aggregate can always precede Graduate in one transaction.
    for (x, y) in [(ra, rb), (rb, ra)] {
        let before = e.data(&f);
        e.send(&[ix_aggregate(e.program, relayer, f, x, y)]).unwrap();
        assert_eq!(e.data(&f), before, "re-aggregation of the recorded pair is a no-op");
    }
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, ra)], E_FEED_BAD_ACCOUNTS, "one record twice");
    let other = [0x34u8; 32];
    let o = e.obs(other, 1, 200_000_000);
    e.send(&observe_ixs(&o, &publisher, relayer)).unwrap();
    let r_other = record_address(&e.program, &other, o.venue);
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, r_other)], E_FEED_BAD_RECORD, "records of two mints");
    let fake = Keypair::new().pubkey();
    let mut forged = e.svm.get_account(&rb).unwrap();
    forged.owner = Address::new_unique();
    e.svm.set_account(fake, forged).unwrap();
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, fake)], E_FEED_BAD_RECORD, "a record not owned by FEED");
    e.refused_code(&[ix_aggregate(e.program, relayer, Keypair::new().pubkey(), ra, rb)], E_FEED_BAD_RECORD, "market feed at a look-alike address");
    // Disagreement: venue B one atom beyond the agreement band.
    e.advance(2, 2);
    let a2 = e.obs(mint, 0, 200_000_000);
    let b2 = e.obs(mint, 1, 200_000_000 + 200_000_000 * FEED_PRICE_AGREEMENT_BPS / 10_000 + 1);
    let mut ixs = observe_ixs(&a2, &publisher, relayer);
    ixs.extend(observe_ixs(&b2, &publisher, relayer));
    e.send(&ixs).unwrap();
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, rb)], E_FEED_DISAGREE, "venues disagree");
    // Staleness at aggregation time: both records valid when written, too old now (by signed Devnet slot).
    e.advance(0, 1);
    let b3 = e.obs(mint, 1, 200_000_000);
    e.send(&observe_ixs(&b3, &publisher, relayer)).unwrap();
    e.advance(FEED_MAX_AGE_SLOTS + 1, 1);
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, rb)], E_FEED_STALE, "records older than the evidence age");
    // Fresh again: the feed advances and records its previous publish time.
    let prev = b.obs_time;
    let a4 = e.obs(mint, 0, 200_000_000);
    let b4 = e.obs(mint, 1, 200_100_000);
    let mut ixs = observe_ixs(&a4, &publisher, relayer);
    ixs.extend(observe_ixs(&b4, &publisher, relayer));
    ixs.push(ix_aggregate(e.program, relayer, f, ra, rb));
    e.send(&ixs).unwrap();
    let d = e.data(&f);
    assert_eq!(u64::from_le_bytes(d[73..81].try_into().unwrap()), 200_050_000);
    assert_eq!(i64::from_le_bytes(d[101..109].try_into().unwrap()), prev, "prev_publish_time");
    assert_eq!(u64::from_le_bytes(d[125..133].try_into().unwrap()), e.slot);
}

/// An Ed25519 instruction with arbitrary signature-offset entries over `payload` (placed after the header).
fn ed25519_raw(entries: &[[u16; 7]], payload: &[u8]) -> Instruction {
    let mut data = vec![entries.len() as u8, 0];
    for e in entries { for v in e { data.extend_from_slice(&v.to_le_bytes()); } }
    data.extend_from_slice(payload);
    Instruction { program_id: ED25519_PROGRAM, accounts: vec![], data }
}

/// Public key, signature and message of `signer` over `msg`, in that order.
fn signed_payload(signer: &Keypair, msg: &[u8]) -> Vec<u8> {
    let mut p = signer.pubkey().as_ref().to_vec();
    p.extend_from_slice(signer.sign_message(msg).as_ref());
    p.extend_from_slice(msg);
    p
}

#[test]
fn feed_ed25519_layout_variants_are_refused() {
    let mut e = FeedEnv::new();
    let mint = [0x35u8; 32];
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    let o = e.obs(mint, 0, 100_000_000);
    let msg = o.message();
    let observe = ix_observe(e.program, relayer, record_address(&e.program, &mint, o.venue));
    let payload = signed_payload(&publisher, &msg);
    let m = MSG_LEN as u16;
    // Valid signatures whose offsets name instruction 0 explicitly (the Ed25519 instruction itself) instead of
    // u16::MAX: the precompile accepts them; FEED requires the canonical layout.
    for (label, entry) in [
        ("signature index explicit", [48, 0, 16, u16::MAX, 112, m, u16::MAX]),
        ("public key index explicit", [48, u16::MAX, 16, 0, 112, m, u16::MAX]),
        ("message index explicit", [48, u16::MAX, 16, u16::MAX, 112, m, 0]),
    ] {
        e.refused_code(&[ed25519_raw(&[entry], &payload), observe.clone()], E_FEED_NO_SIGNATURE, label);
    }
    // The signed message taken from the Observe instruction (index 1) instead: the signature does not verify.
    e.refused(&[ed25519_raw(&[[48, u16::MAX, 16, u16::MAX, 0, 1, 1]], &payload), observe.clone()], PRECOMPILE_BAD_SIGNATURE,
        "message from another instruction");
    e.refused_code(&[ed25519_raw(&[], &[]), observe.clone()], E_FEED_NO_SIGNATURE, "zero signatures");
    // Two valid signature entries over the same bytes (header 2 + 2 * 14 = 30: key 30, signature 62, message 126).
    let two = [[62, u16::MAX, 30, u16::MAX, 126, m, u16::MAX], [62, u16::MAX, 30, u16::MAX, 126, m, u16::MAX]];
    e.refused_code(&[ed25519_raw(&two, &payload), observe.clone()], E_FEED_NO_SIGNATURE, "two signatures");
    for len in [MSG_LEN - 1, MSG_LEN + 1] {
        let mut msg2 = msg.clone();
        msg2.resize(len, 0);
        let ix = ed25519_raw(&[[48, u16::MAX, 16, u16::MAX, 112, len as u16, u16::MAX]], &signed_payload(&publisher, &msg2));
        e.refused_code(&[ix, observe.clone()], E_FEED_NO_SIGNATURE, &format!("{len}-byte message"));
    }
    // The canonical form of the same observation still goes through.
    e.send(&observe_ixs(&o, &publisher, relayer)).unwrap();
}

#[test]
fn feed_mainnet_slot_cannot_exhaust_a_record() {
    let mut e = FeedEnv::new();
    let mint = [0x36u8; 32];
    let relayer = e.relayer.pubkey();
    // A faulty or compromised publisher signs the largest Mainnet slot: accepted (the slot is stored, not ordered).
    let huge = Obs { obs_slot: u64::MAX, ..e.obs(mint, 0, 100_000_000) };
    e.send(&observe_ixs(&huge, &feed_publisher(), relayer)).unwrap();
    // A later observation with an ordinary slot and a newer Mainnet time is still accepted.
    e.advance(2, 3);
    let next = e.obs(mint, 0, 100_100_000);
    e.send(&observe_ixs(&next, &feed_publisher(), relayer)).unwrap();
    let rec = e.data(&record_address(&e.program, &mint, next.venue));
    assert_eq!(u64::from_le_bytes(rec[128..136].try_into().unwrap()), next.obs_slot);
    assert_eq!(u64::from_le_bytes(rec[112..120].try_into().unwrap()), 100_100_000);
    // The ordering key, the Mainnet time, cannot run ahead: more than the clock skew into the future is refused.
    let ahead = Obs { obs_time: e.ts + FEED_MAX_CLOCK_SKEW_SECONDS as i64 + 1, ..e.obs(mint, 0, 100_100_000) };
    e.refused_code(&observe_ixs(&ahead, &feed_publisher(), relayer), E_FEED_STALE, "Mainnet time beyond the clock skew");
}

#[test]
fn feed_prefunded_pdas_and_competing_first_writes() {
    let mut e = FeedEnv::new();
    let mint = [0x37u8; 32];
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    // Lamports sent in advance to both record PDAs and the feed PDA do not block creation; the relayer tops up.
    let (ra, rb, f) = (record_address(&e.program, &mint, FEED_VENUES[0].0), record_address(&e.program, &mint, FEED_VENUES[1].0),
        feed_address(&e.program, &mint));
    for k in [ra, rb, f] { e.svm.airdrop(&k, 1_000_000).unwrap(); }
    // Two valid, differently-pooled first observations of venue 0 compete: the first relayed wins.
    let winner = e.obs(mint, 0, 100_000_000);
    let mut loser = e.obs(mint, 0, 100_000_000);
    loser.pool = pool_of(&[0xEE; 32], winner.venue);
    let b = e.obs(mint, 1, 100_000_000);
    let mut ixs = observe_ixs(&winner, &publisher, relayer);
    ixs.extend(observe_ixs(&b, &publisher, relayer));
    ixs.push(ix_aggregate(e.program, relayer, f, ra, rb));
    e.send(&ixs).unwrap();
    for (k, size) in [(ra, RECORD_SIZE), (rb, RECORD_SIZE), (f, FEED_SIZE)] {
        assert_eq!(e.svm.get_account(&k).unwrap().lamports, e.svm.minimum_balance_for_rent_exemption(size), "{k} topped up to rent");
    }
    // The loser's signed observation is refused for good: one pool per (mint, venue), fixed by the first write.
    e.advance(1, 1);
    loser.obs_time = e.ts - 1;
    loser.signed_slot = e.slot;
    e.refused_code(&observe_ixs(&loser, &publisher, relayer), E_FEED_BAD_RECORD, "second pool for a venue already recorded");
    assert_eq!(&e.data(&ra)[80..112], &winner.pool, "the first pool stays");
}

#[test]
fn feed_aggregate_requires_two_pools_one_normalisation() {
    let mut e = FeedEnv::new();
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    // The same pool claimed under two venue ids (two DEX programs): both records are written, Aggregate refuses.
    let mint = [0x38u8; 32];
    let a = e.obs(mint, 0, 100_000_000);
    let b = Obs { pool: a.pool, ..e.obs(mint, 1, 100_000_000) };
    let mut ixs = observe_ixs(&a, &publisher, relayer);
    ixs.extend(observe_ixs(&b, &publisher, relayer));
    e.send(&ixs).unwrap();
    let (ra, rb, f) = (record_address(&e.program, &mint, a.venue), record_address(&e.program, &mint, b.venue), feed_address(&e.program, &mint));
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, rb)], E_FEED_SAME_POOL, "one pool under two venue ids");
    // Base decimals that differ between the two venues of one mint.
    let mint = [0x39u8; 32];
    let a = e.obs(mint, 0, 100_000_000);
    let b = Obs { base_decimals: 6, ..e.obs(mint, 1, 100_000_000) };
    let mut ixs = observe_ixs(&a, &publisher, relayer);
    ixs.extend(observe_ixs(&b, &publisher, relayer));
    e.send(&ixs).unwrap();
    let (ra, rb, f) = (record_address(&e.program, &mint, a.venue), record_address(&e.program, &mint, b.venue), feed_address(&e.program, &mint));
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, rb)], E_FEED_BAD_PAIR, "base decimals differ");
    e.refused_code(&[ix_aggregate(e.program, relayer, f, rb, ra)], E_FEED_BAD_PAIR, "base decimals differ, swapped");
}

#[test]
fn feed_confidence_never_degrades_a_live_feed() {
    let mut e = FeedEnv::new();
    let mint = [0x3Au8; 32];
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    let p = 100_000_000u64;
    let limit = p * FEED_MAX_CONF_BPS / 10_000;
    let (ra, rb, f) = (record_address(&e.program, &mint, FEED_VENUES[0].0), record_address(&e.program, &mint, FEED_VENUES[1].0),
        feed_address(&e.program, &mint));
    // At the limit: accepted, a usable feed with confidence exactly MAX_CONF_BPS of price.
    let a = Obs { conf: limit, ..e.obs(mint, 0, p) };
    let b = e.obs(mint, 1, p);
    let mut ixs = observe_ixs(&a, &publisher, relayer);
    ixs.extend(observe_ixs(&b, &publisher, relayer));
    ixs.push(ix_aggregate(e.program, relayer, f, ra, rb));
    e.send(&ixs).unwrap();
    assert_eq!(u64::from_le_bytes(e.data(&f)[81..89].try_into().unwrap()), limit);
    // Replacement attempt: each record within its own bound, but the spread widens the aggregate past the limit
    // (5,000,000 + 250,000 > 5 % of 100,250,000). Aggregate refuses; the live feed keeps every byte.
    e.advance(2, 2);
    let a2 = Obs { conf: limit, ..e.obs(mint, 0, p) };
    let b2 = e.obs(mint, 1, p + p / 200);
    let mut ixs = observe_ixs(&a2, &publisher, relayer);
    ixs.extend(observe_ixs(&b2, &publisher, relayer));
    e.send(&ixs).unwrap();
    e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, rb)], E_FEED_WIDE_CONFIDENCE, "aggregate wider than upstream accepts");
    // Recovery: narrower observations aggregate again.
    e.advance(2, 2);
    let a3 = e.obs(mint, 0, p);
    let b3 = e.obs(mint, 1, p + p / 200);
    let mut ixs = observe_ixs(&a3, &publisher, relayer);
    ixs.extend(observe_ixs(&b3, &publisher, relayer));
    ixs.push(ix_aggregate(e.program, relayer, f, ra, rb));
    e.send(&ixs).unwrap();
    let d = e.data(&f);
    assert_eq!(u64::from_le_bytes(d[73..81].try_into().unwrap()), p + p / 400, "recovered price");
    assert_eq!(u64::from_le_bytes(d[81..89].try_into().unwrap()), a3.conf.max(b3.conf) + (p / 200 - p / 400), "recovered confidence");
}

#[test]
fn feed_aggregate_inputs_expire_independently() {
    let mut e = FeedEnv::new();
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    for (mint, old_index) in [([0x3Bu8; 32], 0usize), ([0x3Cu8; 32], 1usize)] {
        // One record observed 40 s earlier on Mainnet than the other; both fresh when written.
        let mut obs = [e.obs(mint, 0, 100_000_000), e.obs(mint, 1, 100_000_000)];
        obs[old_index].obs_time -= 40;
        let mut ixs = observe_ixs(&obs[0], &publisher, relayer);
        ixs.extend(observe_ixs(&obs[1], &publisher, relayer));
        e.send(&ixs).unwrap();
        let (ra, rb, f) = (record_address(&e.program, &mint, obs[0].venue), record_address(&e.program, &mint, obs[1].venue),
            feed_address(&e.program, &mint));
        // 19 s and one slot later the older observation is 61 s old: Aggregate refuses on that record alone.
        e.advance(1, 19);
        e.refused_code(&[ix_aggregate(e.program, relayer, f, ra, rb)], E_FEED_STALE, &format!("record {old_index} past the observation age"));
        e.advance(1, 1);
    }
}

#[test]
fn feed_cross_instruction_signature_and_key_indexes_are_refused() {
    let mut e = FeedEnv::new();
    let mint = [0x3Du8; 32];
    let publisher = feed_publisher();
    let relayer = e.relayer.pubkey();
    let o = e.obs(mint, 0, 100_000_000);
    let msg = o.message();
    let observe = ix_observe(e.program, relayer, record_address(&e.program, &mint, o.venue));
    let payload = signed_payload(&publisher, &msg);
    let canonical = ed25519_ix(&publisher, &msg);
    let m = MSG_LEN as u16;
    // Instruction 1 takes its signature (or its public key) from instruction 0, a canonical valid Ed25519
    // instruction over the same message: the precompile verifies both, FEED sees a non-canonical header in the
    // instruction before Observe and refuses (1003, reported for instruction 2).
    for (label, entry) in [
        ("signature taken from another instruction", [48, 0, 16, u16::MAX, 112, m, u16::MAX]),
        ("public key taken from another instruction", [48, u16::MAX, 16, 0, 112, m, u16::MAX]),
    ] {
        let ixs = [canonical.clone(), ed25519_raw(&[entry], &payload), observe.clone()];
        e.refused(&ixs, &format!("InstructionError(2, Custom({E_FEED_NO_SIGNATURE}))"), label);
    }
    e.send(&observe_ixs(&o, &publisher, relayer)).unwrap();
}

#[test]
fn feed_future_cap_observation_then_normal_observations_resume() {
    let mut e = FeedEnv::new();
    let mint = [0x3Eu8; 32];
    let relayer = e.relayer.pubkey();
    let publisher = feed_publisher();
    // A publisher-signed observation at the cap: Mainnet time exactly MAX_CLOCK_SKEW_SECONDS ahead. Accepted.
    let capped = Obs { obs_time: e.ts + FEED_MAX_CLOCK_SKEW_SECONDS as i64, ..e.obs(mint, 0, 100_000_000) };
    e.send(&observe_ixs(&capped, &publisher, relayer)).unwrap();
    // Normal observations (2 s old) are ordered behind it until real time passes the capped time.
    e.advance(10, 20);
    let early = e.obs(mint, 0, 100_000_000);
    e.refused_code(&observe_ixs(&early, &publisher, relayer), E_FEED_REPLAYED, "normal observation before the capped time passes");
    e.advance(10, 13);
    let resumed = e.obs(mint, 0, 100_050_000);
    assert!(resumed.obs_time > capped.obs_time);
    e.send(&observe_ixs(&resumed, &publisher, relayer)).unwrap();
    let rec = e.data(&record_address(&e.program, &mint, resumed.venue));
    assert_eq!(u64::from_le_bytes(rec[136..144].try_into().unwrap()), resumed.obs_time as u64, "normal observations resume");
}
