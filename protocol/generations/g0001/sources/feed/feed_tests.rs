// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Generation 1 FEED tests using the pinned upstream LiteSVM runner with precompiles.
use super::*;
use sha2::{Digest, Sha256};

include!("perpup_feed_terms.rs");
include!("perpup_feed_elf_hash.rs");

const ED25519_PROGRAM: Address =
    Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
const INSTRUCTIONS_SYSVAR: Address =
    Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const DOMAIN: &[u8; 16] = b"PERPUP_FEED_OBS2";
const RECORD_SIZE: usize = 192;
const FEED_SIZE: usize = 240;
const FEED_TEST_PROGRAM: [u8; 32] = [0x46; 32];

fn feed_elf() -> Vec<u8> {
    let path =
        std::env::var("PERPUP_G1_FEED_ELF").expect("test.sh sets the checked draft ELF path");
    let bytes = std::fs::read(path).unwrap();
    let actual = format!("{:x}", Sha256::digest(&bytes));
    assert_eq!(actual, FEED_ELF_SHA256);
    bytes
}

fn publisher() -> Keypair {
    let seed: [u8; 32] = Sha256::digest(b"perpup g0001 test fixture: publisher").into();
    let key = Keypair::new_from_array(seed);
    assert_eq!(key.pubkey().to_bytes(), FEED_PUBLISHER);
    key
}

#[derive(Clone)]
struct Obs {
    domain: [u8; 16],
    genesis: [u8; 32],
    program: Address,
    mint: [u8; 32],
    pool: [u8; 32],
    peer_pool: [u8; 32],
    venue: u16,
    peer_venue: u16,
    decimals: u8,
    quote_decimals: u8,
    lot_exp: i8,
    signer: u8,
    price: u64,
    conf: u64,
    depth: u64,
    obs_slot: u64,
    obs_time: i64,
    signed_slot: u64,
    reserved: [u8; 24],
}

impl Obs {
    fn message(&self) -> Vec<u8> {
        let mut m = Vec::new();
        m.extend_from_slice(&self.domain);
        m.extend_from_slice(&self.genesis);
        m.extend_from_slice(self.program.as_ref());
        m.extend_from_slice(&self.mint);
        m.extend_from_slice(&self.pool);
        m.extend_from_slice(&self.peer_pool);
        m.extend_from_slice(&self.venue.to_le_bytes());
        m.extend_from_slice(&self.peer_venue.to_le_bytes());
        m.extend_from_slice(&[
            self.decimals,
            self.quote_decimals,
            self.lot_exp as u8,
            self.signer,
        ]);
        for v in [
            self.price,
            self.conf,
            self.depth,
            self.obs_slot,
            self.obs_time as u64,
            self.signed_slot,
        ] {
            m.extend_from_slice(&v.to_le_bytes());
        }
        m.extend_from_slice(&self.reserved);
        assert_eq!(m.len(), 256);
        m
    }

    fn record(&self) -> (Address, u8) {
        let venue = self.venue.to_le_bytes();
        Address::find_program_address(
            &[&[b'e', b'v', venue[0], venue[1]], &self.mint, &self.pool],
            &self.program,
        )
    }

    fn feed(&self) -> (Address, u8) {
        Address::find_program_address(&[b"mfed", &self.mint, &[self.lot_exp as u8]], &self.program)
    }

    fn expected_record(&self) -> Vec<u8> {
        let mut d = vec![0; RECORD_SIZE];
        d[0..8].copy_from_slice(b"PUEVID03");
        d[8..40].copy_from_slice(&self.mint);
        d[40..72].copy_from_slice(&self.pool);
        d[72..104].copy_from_slice(&self.peer_pool);
        d[104..106].copy_from_slice(&self.venue.to_le_bytes());
        d[106..108].copy_from_slice(&self.peer_venue.to_le_bytes());
        d[108..112].copy_from_slice(&[
            self.decimals,
            self.quote_decimals,
            self.lot_exp as u8,
            self.record().1,
        ]);
        for (off, value) in [
            (112, self.price),
            (120, self.conf),
            (128, self.depth),
            (136, self.obs_slot),
            (144, self.obs_time as u64),
            (152, self.signed_slot),
        ] {
            d[off..off + 8].copy_from_slice(&value.to_le_bytes());
        }
        d[160] = 1;
        d
    }
}

fn expected_feed(a: &Obs, b: &Obs, slot: u64, prev: i64) -> Vec<u8> {
    let mut d = vec![0; FEED_SIZE];
    let price = (a.price + b.price) / 2;
    let conf = a.conf.max(b.conf) + a.price.abs_diff(b.price).div_ceil(2);
    d[..8].copy_from_slice(&0xCDF47E9D6323F122u64.to_le_bytes());
    d[8..40].copy_from_slice(a.program.as_ref());
    d[40] = 1;
    d[41..73].copy_from_slice(&a.mint);
    d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    d[136..168].copy_from_slice(a.record().0.as_ref());
    d[168..200].copy_from_slice(b.record().0.as_ref());
    d[232] = a.lot_exp as u8;
    d[233] = a.feed().1;
    d[234..236].copy_from_slice(&a.venue.to_le_bytes());
    d[236..238].copy_from_slice(&b.venue.to_le_bytes());
    for (off, value) in [
        (73, price),
        (81, conf),
        (93, a.obs_time as u64),
        (101, prev as u64),
        (109, price),
        (117, conf),
        (125, slot),
        (200, a.obs_slot),
        (208, a.signed_slot.min(b.signed_slot)),
        (216, a.depth),
        (224, b.depth),
    ] {
        d[off..off + 8].copy_from_slice(&value.to_le_bytes());
    }
    d
}
/// The Ed25519 precompile instruction solana-ed25519-program builds for one signature (offsets in itself).
fn ed25519_ix(signer: &Keypair, message: &[u8]) -> Instruction {
    let signature = signer.sign_message(message);
    let mut data = vec![1u8, 0];
    for v in [
        48u16,
        u16::MAX,
        16,
        u16::MAX,
        112,
        message.len() as u16,
        u16::MAX,
    ] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data.extend_from_slice(signer.pubkey().as_ref());
    data.extend_from_slice(signature.as_ref());
    data.extend_from_slice(message);
    Instruction {
        program_id: ED25519_PROGRAM,
        accounts: vec![],
        data,
    }
}

fn ix_observe(program: Address, payer: Address, record: Address) -> Instruction {
    Instruction {
        program_id: program,
        data: vec![0],
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(record, false),
            AccountMeta::new_readonly(INSTRUCTIONS_SYSVAR, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    }
}

fn ix_aggregate(
    program: Address,
    payer: Address,
    feed: Address,
    a: Address,
    b: Address,
) -> Instruction {
    Instruction {
        program_id: program,
        data: vec![1],
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(feed, false),
            AccountMeta::new_readonly(a, false),
            AccountMeta::new_readonly(b, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    }
}
struct FeedEnv {
    svm: LiteSVM,
    program: Address,
    relayer: Keypair,
    slot: u64,
    ts: i64,
}

impl FeedEnv {
    fn new() -> FeedEnv {
        let mut svm = LiteSVM::new();
        let program = Address::from(FEED_TEST_PROGRAM);
        svm.add_program(program, &feed_elf()).unwrap();
        // A relayer unrelated to the publisher.
        let relayer = Keypair::new();
        svm.airdrop(&relayer.pubkey(), 10_000_000_000).unwrap();
        let mut e = FeedEnv {
            svm,
            program,
            relayer,
            slot: 1_000,
            ts: 1_760_000_000,
        };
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
    fn advance(&mut self, slots: u64, secs: i64) {
        self.slot += slots;
        self.ts += secs;
        self.set_clock();
    }
    fn pair(&self) -> (Obs, Obs) {
        let a = Obs {
            domain: *DOMAIN,
            genesis: FEED_GENESIS,
            program: self.program,
            mint: [41; 32],
            pool: [42; 32],
            peer_pool: [43; 32],
            venue: FEED_VENUES[0],
            peer_venue: FEED_VENUES[1],
            decimals: 9,
            quote_decimals: 6,
            lot_exp: -9,
            signer: 0,
            price: 10_000_000,
            conf: 10_000,
            depth: 100_000_000_000_000_000,
            obs_slot: 300_000_000 + self.slot,
            obs_time: self.ts - 2,
            signed_slot: self.slot,
            reserved: [0; 24],
        };
        let b = Obs {
            pool: a.peer_pool,
            peer_pool: a.pool,
            venue: a.peer_venue,
            peer_venue: a.venue,
            price: a.price + 101,
            conf: a.conf + 1,
            depth: 72_000,
            signed_slot: self.slot - 1,
            ..a.clone()
        };
        (a, b)
    }
    fn observe(&self, obs: &Obs) -> Vec<Instruction> {
        vec![
            ed25519_ix(&publisher(), &obs.message()),
            ix_observe(self.program, self.relayer.pubkey(), obs.record().0),
        ]
    }
    fn aggregate(&self, a: &Obs, b: &Obs) -> Instruction {
        ix_aggregate(
            self.program,
            self.relayer.pubkey(),
            a.feed().0,
            a.record().0,
            b.record().0,
        )
    }
    fn round(&self, a: &Obs, b: &Obs) -> Vec<Instruction> {
        let mut ixs = self.observe(a);
        ixs.extend(self.observe(b));
        ixs.push(self.aggregate(a, b));
        ixs
    }
    fn send(&mut self, ixs: &[Instruction]) -> Result<u64, String> {
        let r = self.relayer.insecure_clone();
        send_ixs_try(&mut self.svm, ixs, &r, &[&r])
    }
    fn data(&self, a: &Address) -> Vec<u8> {
        self.svm.get_account(a).unwrap().data
    }

    /// Refusal with `needle` in the error; every writable account keeps all bytes, owner and lamports
    /// (the relayer, as fee payer, only pays the fee).
    fn refused(&mut self, ixs: &[Instruction], needle: &str, label: &str) {
        let mut keys: Vec<Address> = Vec::new();
        for ix in ixs {
            for m in &ix.accounts {
                if m.is_writable && !keys.contains(&m.pubkey) {
                    keys.push(m.pubkey);
                }
            }
        }
        let before: Vec<(Address, Option<Account>)> =
            keys.iter().map(|k| (*k, self.svm.get_account(k))).collect();
        let err = self
            .send(ixs)
            .err()
            .unwrap_or_else(|| panic!("{label}: must be refused"));
        assert!(
            err.contains(needle),
            "{label}: expected {needle}, got {err}"
        );
        for (k, old) in before {
            let now = self.svm.get_account(&k);
            match (&old, &now) {
                (Some(o), Some(n)) => {
                    assert_eq!(o.data, n.data, "{label}: data of {k} changed");
                    assert_eq!(o.owner, n.owner, "{label}: owner of {k} changed");
                    if k != self.relayer.pubkey() {
                        assert_eq!(o.lamports, n.lamports, "{label}: lamports of {k} changed");
                    }
                }
                (None, None) => {}
                (None, Some(n)) => assert!(
                    n.lamports == 0 && n.data.is_empty(),
                    "{label}: {k} was created"
                ),
                (Some(_), None) => panic!("{label}: {k} disappeared"),
            }
        }
    }
    fn refused_code(&mut self, ixs: &[Instruction], code: u32, label: &str) {
        self.refused(ixs, &format!("Custom({code})"), label);
    }
}

#[test]
fn g0001_feed_round_creates_and_updates_exact_accounts() {
    let mut e = FeedEnv::new();
    let (a, b) = e.pair();
    // A stranger may relay the round; lamports already at the target are retained.
    let prefund = e.svm.minimum_balance_for_rent_exemption(0);
    e.svm.airdrop(&a.record().0, prefund).unwrap();
    e.svm.airdrop(&a.feed().0, prefund).unwrap();
    let ixs = e.round(&a, &b);
    let relayer = e.relayer.insecure_clone();
    let (cu, wire) = send_ixs_ok_measured(&mut e.svm, &ixs, &relayer, &[&relayer]);
    assert!(wire <= 1_232, "complete legacy round fits: {wire}");
    println!("g0001 FEED round create: {cu} CU, {wire} bytes");
    for o in [&a, &b] {
        let account = e.svm.get_account(&o.record().0).unwrap();
        assert_eq!(account.owner, e.program);
        assert_eq!(account.data, o.expected_record());
        assert_eq!(
            account.lamports,
            e.svm.minimum_balance_for_rent_exemption(RECORD_SIZE)
        );
    }
    let feed = e.svm.get_account(&a.feed().0).unwrap();
    assert_eq!(feed.owner, e.program);
    assert_eq!(
        feed.lamports,
        e.svm.minimum_balance_for_rent_exemption(FEED_SIZE)
    );
    assert_eq!(feed.data, expected_feed(&a, &b, e.slot, 0));

    e.advance(3, 1);
    let (mut aa, mut bb) = e.pair();
    aa.obs_slot = a.obs_slot;
    bb.obs_slot = b.obs_slot;
    aa.price += 23;
    let ixs = e.round(&aa, &bb);
    e.send(&ixs).unwrap();
    assert_eq!(e.data(&a.record().0), aa.expected_record());
    assert_eq!(
        e.data(&a.feed().0),
        expected_feed(&aa, &bb, e.slot, a.obs_time)
    );
}

#[test]
fn g0001_feed_exact_repeats_are_noops_but_never_refresh() {
    let mut e = FeedEnv::new();
    let (a, b) = e.pair();
    let ixs = e.round(&a, &b);
    e.send(&ixs).unwrap();
    let feed = e.data(&a.feed().0);
    e.advance(2, 1);
    let ixs = e.round(&b, &a);
    e.send(&ixs).unwrap();
    assert_eq!(e.data(&a.record().0), a.expected_record());
    assert_eq!(e.data(&a.feed().0), feed);
    e.advance(150, 0);
    e.refused_code(&e.observe(&a), 1010, "expired Observe repeat");
    e.refused_code(&[e.aggregate(&a, &b)], 1010, "expired Aggregate repeat");
}

#[test]
fn g0001_feed_observe_validates_signed_fields_in_order() {
    let mut e = FeedEnv::new();
    let (a, _) = e.pair();
    let cases: [(u32, fn(&mut Obs)); 14] = [
        (1005, |o| {
            o.domain[15] = b'1';
            o.signer = 1;
        }),
        (1005, |o| o.genesis[0] ^= 1),
        (1020, |o| {
            o.reserved[23] = 1;
            o.quote_decimals = 5;
        }),
        (1020, |o| o.signer = 1),
        (1006, |o| o.mint = FEED_QUOTE_MINT),
        (1007, |o| {
            o.peer_venue = o.venue;
            o.lot_exp = -10;
        }),
        (1007, |o| o.peer_pool = o.pool),
        (1019, |o| o.lot_exp = -10),
        (1019, |o| o.lot_exp = 19),
        (1009, |o| o.price = 9_999),
        (1009, |o| o.price = 1_000_000_000_001),
        (1015, |o| {
            o.conf = o.price / 20 + 1;
            o.depth += 1;
        }),
        (1018, |o| o.depth += 1),
        (1010, |o| o.obs_time = -1),
    ];
    for (code, change) in cases {
        let mut bad = a.clone();
        change(&mut bad);
        e.refused_code(&e.observe(&bad), code, "signed field check");
    }

    let mut wrong_program = a.clone();
    wrong_program.program = Address::from([0x99; 32]);
    let ix = ix_observe(e.program, e.relayer.pubkey(), a.record().0);
    e.refused_code(
        &[
            ed25519_ix(&publisher(), &wrong_program.message()),
            ix.clone(),
        ],
        1005,
        "signed program",
    );
    e.refused_code(&[ix.clone()], 1003, "missing precompile");
    e.refused_code(
        &[ed25519_ix(&Keypair::new(), &a.message()), ix],
        1004,
        "wrong publisher",
    );
}

#[test]
fn g0001_feed_observe_order_and_freshness_boundaries() {
    let mut e = FeedEnv::new();
    let (mut a, _) = e.pair();
    a.price = 10_000;
    a.conf = 500;
    a.signed_slot = e.slot - 150;
    a.obs_time = e.ts - 60;
    e.send(&e.observe(&a)).unwrap();
    let mut later = a.clone();
    later.obs_time = e.ts + 30;
    later.signed_slot = e.slot;
    e.send(&e.observe(&later)).unwrap();
    let mut same_time = later.clone();
    same_time.obs_slot += 1;
    e.refused_code(
        &e.observe(&same_time),
        1011,
        "same time with larger source slot",
    );
    e.advance(1, 1);
    let mut bad = later.clone();
    bad.obs_time += 1;
    bad.obs_slot -= 1;
    e.refused_code(&e.observe(&bad), 1011, "source slot rollback");
    bad.obs_slot += 1;
    bad.signed_slot -= 1;
    e.refused_code(&e.observe(&bad), 1011, "cluster signing slot rollback");
    bad.signed_slot = e.slot + 1;
    e.refused_code(&e.observe(&bad), 1010, "future signing slot");
    bad.signed_slot = e.slot;
    bad.obs_time += 1;
    e.refused_code(&e.observe(&bad), 1010, "future observation");
    bad.obs_time -= 1;
    bad.decimals += 1;
    e.refused_code(&e.observe(&bad), 1006, "fixed base decimals");
}

#[test]
fn g0001_feed_pdas_bind_pool_and_signed_lot() {
    let mut e = FeedEnv::new();
    let (a, b) = e.pair();
    e.send(&e.round(&a, &b)).unwrap();
    let original = e.data(&a.feed().0);
    e.advance(1, 1);
    let (mut aa, mut bb) = e.pair();
    aa.lot_exp = 18;
    bb.lot_exp = 18;
    aa.pool = [51; 32];
    bb.peer_pool = aa.pool;
    assert_ne!(aa.record().0, a.record().0);
    assert_ne!(aa.feed().0, a.feed().0);
    let mut wrong_target = e.observe(&aa);
    wrong_target[1].accounts[1].pubkey = a.record().0;
    e.refused_code(&wrong_target, 1008, "wrong pool seed");
    e.send(&e.round(&aa, &bb)).unwrap();
    assert_eq!(e.data(&a.record().0), a.expected_record());
    assert_eq!(e.data(&a.feed().0), original);
    assert_eq!(e.data(&aa.feed().0), expected_feed(&aa, &bb, e.slot, 0));
}

#[test]
fn g0001_feed_aggregate_requires_exact_mutual_round_and_rolls_back() {
    let mut e = FeedEnv::new();
    let (a, b) = e.pair();
    let cases: [(u32, fn(&mut Obs)); 9] = [
        (1008, |o| o.mint[0] ^= 1),
        (1012, |o| {
            std::mem::swap(&mut o.venue, &mut o.peer_venue);
        }),
        (1014, |o| {
            o.pool = o.peer_pool;
            o.peer_pool[0] ^= 1;
        }),
        (1006, |o| o.decimals += 1),
        (1017, |o| o.obs_slot += 1),
        (1017, |o| o.obs_time -= 1),
        (1017, |o| o.lot_exp += 1),
        (1017, |o| o.peer_pool[0] ^= 1),
        (1017, |o| o.peer_venue = FEED_VENUES[2]),
    ];
    for (code, change) in cases {
        let mut bb = b.clone();
        change(&mut bb);
        e.refused_code(&e.round(&a, &bb), code, "nonmatching round");
    }
    let mut bb = b.clone();
    bb.price = a.price + a.price / 100 + 1;
    e.refused_code(&e.round(&a, &bb), 1013, "agreement boundary");
    bb.price -= 1;
    bb.conf = bb.price / 20;
    e.refused_code(&e.round(&a, &bb), 1015, "aggregate confidence");
    let mut wrong_feed = e.round(&a, &bb);
    wrong_feed[4].accounts[1].pubkey = Address::from([9; 32]);
    e.refused_code(&wrong_feed, 1008, "PDA check precedes aggregate confidence");

    e.send(&e.round(&a, &b)).unwrap();
    e.refused_code(&[e.aggregate(&a, &a)], 1001, "duplicate accounts");
    e.advance(1, 1);
    let (mut aa, mut bb) = e.pair();
    // New pool records may start below a previous feed's source slot. The feed must still refuse it.
    aa.obs_slot = a.obs_slot - 1;
    bb.obs_slot = a.obs_slot - 1;
    aa.pool = [51; 32];
    bb.pool = [52; 32];
    aa.peer_pool = bb.pool;
    bb.peer_pool = aa.pool;
    e.refused_code(&e.round(&aa, &bb), 1011, "market feed source slot rollback");
}
