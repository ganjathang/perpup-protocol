// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Generation 2 FEED tests using the pinned upstream LiteSVM runner with precompiles.
use super::*;
use sha2::{Digest, Sha256};

include!("perpup_feed_terms.rs");
include!("perpup_feed_elf_hash.rs");

const ED25519_PROGRAM: Address =
    Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
const INSTRUCTIONS_SYSVAR: Address =
    Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const DOMAIN: &[u8; 16] = b"PERPUP_FEED_OBS3";
const RECORD_MAGIC: &[u8; 8] = b"PUEVID04";
const MINT_STATE_MAGIC: u64 = 0x3130_544E_494D_5550; // "PUMINT01"
const RECORD_SIZE: usize = 192;
const FEED_SIZE: usize = 288;
const MINT_STATE_SIZE: usize = 72;
const SCALE_E6: u128 = 1_000_000;
const FEED_TEST_PROGRAM: [u8; 32] = [0x47; 32];

fn feed_elf() -> Vec<u8> {
    let path =
        std::env::var("PERPUP_G2_FEED_ELF").expect("test.sh sets the checked draft ELF path");
    let bytes = std::fs::read(path).unwrap();
    let actual = format!("{:x}", Sha256::digest(&bytes));
    assert_eq!(actual, FEED_ELF_SHA256);
    bytes
}

fn publisher() -> Keypair {
    let seed: [u8; 32] = Sha256::digest(b"perpup g0002 test fixture: publisher").into();
    let key = Keypair::new_from_array(seed);
    assert_eq!(key.pubkey().to_bytes(), FEED_PUBLISHER);
    key
}

fn launch_program() -> Address {
    Address::new_from_array(FEED_LAUNCH_PROGRAM)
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
    flags: u8,
    price: u64,
    conf: u64,
    depth: u64,
    obs_slot: u64,
    obs_time: i64,
    signed_slot: u64,
    pair_digest: [u8; 24],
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
            self.flags,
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
        m.extend_from_slice(&self.pair_digest);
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
        Address::find_program_address(&[b"mfed", &self.mint], &self.program)
    }

    fn mint_state(&self) -> (Address, u8) {
        Address::find_program_address(&[b"mnts", &self.mint], &launch_program())
    }
}

fn digest_of(tag: u8) -> [u8; 24] {
    let h = Sha256::digest([tag]);
    let mut out = [0u8; 24];
    out.copy_from_slice(&h[..24]);
    out
}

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

fn ix_eval_agg(
    op: u8,
    program: Address,
    payer: Address,
    feed: Address,
    rec_a: Address,
    rec_b: Address,
    extras: &[Address],
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(payer, true),
        AccountMeta::new(feed, false),
        AccountMeta::new_readonly(rec_a, false),
        AccountMeta::new_readonly(rec_b, false),
        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
    ];
    for e in extras {
        accounts.push(AccountMeta::new_readonly(*e, false));
    }
    Instruction {
        program_id: program,
        data: vec![op],
        accounts,
    }
}

fn pair_obs(
    program: Address,
    mint: [u8; 32],
    venue_a: u16,
    venue_b: u16,
    pool_a: [u8; 32],
    pool_b: [u8; 32],
    price_a: u64,
    price_b: u64,
    conf_a: u64,
    conf_b: u64,
    depth_a: u64,
    depth_b: u64,
    lot_exp: i8,
    flags: u8,
    obs_slot: u64,
    obs_time: i64,
    signed_slot: u64,
    pair_digest: [u8; 24],
) -> (Obs, Obs) {
    let a = Obs {
        domain: *DOMAIN,
        genesis: FEED_GENESIS,
        program,
        mint,
        pool: pool_a,
        peer_pool: pool_b,
        venue: venue_a,
        peer_venue: venue_b,
        decimals: 6,
        quote_decimals: 6,
        lot_exp,
        flags,
        price: price_a,
        conf: conf_a,
        depth: depth_a,
        obs_slot,
        obs_time,
        signed_slot,
        pair_digest,
    };
    let b = Obs {
        pool: pool_b,
        peer_pool: pool_a,
        venue: venue_b,
        peer_venue: venue_a,
        price: price_b,
        conf: conf_b,
        depth: depth_b,
        ..a.clone()
    };
    (a, b)
}

fn setup() -> (LiteSVM, Keypair, Address) {
    let mut svm = LiteSVM::new().with_precompiles();
    let program = Address::new_from_array(FEED_TEST_PROGRAM);
    svm.add_program(program, &feed_elf()).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let mut clock = Clock::default();
    clock.slot = 1000;
    clock.unix_timestamp = 1_700_000_000;
    svm.set_sysvar(&clock);
    (svm, payer, program)
}

fn set_clock(svm: &mut LiteSVM, slot: u64, ts: i64) {
    let mut clock = Clock::default();
    clock.slot = slot;
    clock.unix_timestamp = ts;
    svm.set_sysvar(&clock);
}

fn send_ixs(
    svm: &mut LiteSVM,
    payer: &Keypair,
    ixs: Vec<Instruction>,
) -> Result<(), litesvm::types::FailedTransactionMetadata> {
    svm.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(
        &ixs,
        Some(&payer.pubkey()),
        &[payer],
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx).map(|_| ())
}

fn assert_custom_err(
    res: Result<(), litesvm::types::FailedTransactionMetadata>,
    expected: u32,
) {
    let err = res.expect_err("expected transaction failure").err;
    let needle = format!("Custom({expected})");
    assert!(
        format!("{err:?}").contains(&needle),
        "expected {needle}, got {err:?}"
    );
}

fn u64_at(data: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(data[off..off + 8].try_into().unwrap())
}

fn observe_pair(svm: &mut LiteSVM, payer: &Keypair, pub_key: &Keypair, a: &Obs, b: &Obs) {
    let ixs = vec![
        ed25519_ix(pub_key, &a.message()),
        ix_observe(a.program, payer.pubkey(), a.record().0),
        ed25519_ix(pub_key, &b.message()),
        ix_observe(b.program, payer.pubkey(), b.record().0),
    ];
    send_ixs(svm, payer, ixs).expect("observe pair should succeed");
}

fn write_mint_state(svm: &mut LiteSVM, mint: &[u8; 32], active: u8) -> Address {
    let (pda, bump) = Address::find_program_address(&[b"mnts", mint], &launch_program());
    let mut data = vec![0u8; MINT_STATE_SIZE];
    data[0..8].copy_from_slice(&MINT_STATE_MAGIC.to_le_bytes());
    data[8] = bump;
    data[16..48].copy_from_slice(mint);
    data[48] = active;
    let account = Account {
        lamports: 10_000_000,
        data,
        owner: launch_program(),
        executable: false,
        rent_epoch: 0,
    };
    svm.set_account(pda, account).unwrap();
    pda
}

fn seed_sol_usdc_feed(
    svm: &mut LiteSVM,
    payer: &Keypair,
    pub_key: &Keypair,
    program: Address,
    price: u64,
    conf: u64,
    obs_slot: u64,
    obs_time: i64,
    signed_slot: u64,
) -> Address {
    let (a, b) = pair_obs(
        program,
        FEED_WSOL_MINT,
        1,
        2,
        [0x11; 32],
        [0x12; 32],
        price,
        price,
        conf,
        conf,
        1_000_000_000_000,
        1_000_000_000_000,
        0,
        0,
        obs_slot,
        obs_time,
        signed_slot,
        digest_of(0xA1),
    );
    observe_pair(svm, payer, pub_key, &a, &b);
    send_ixs(
        svm,
        payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a.feed().0,
            a.record().0,
            b.record().0,
            &[],
        )],
    )
    .expect("SOL/USDC feed aggregate should succeed");
    a.feed().0
}

#[test]
fn g0002_feed_direct_usdc_dlmm_and_replay() {
    let (mut svm, payer, program) = setup();
    let pub_key = publisher();
    let mint = [0x21; 32];
    let (a, b) = pair_obs(
        program,
        mint,
        1,
        3, // Meteora DLMM
        [0x31; 32],
        [0x32; 32],
        100_000_000,
        100_400_000,
        100_000,
        200_000,
        20_000_000_000,
        30_000_000_000,
        0,
        0,
        990,
        1_699_999_990,
        995,
        digest_of(1),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a, &b);
    let agg = ix_eval_agg(
        1,
        program,
        payer.pubkey(),
        a.feed().0,
        a.record().0,
        b.record().0,
        &[],
    );
    send_ixs(&mut svm, &payer, vec![agg.clone()]).expect("aggregate should succeed");
    let feed = svm.get_account(&a.feed().0).unwrap();
    assert_eq!(feed.data.len(), FEED_SIZE);
    assert_eq!(u64_at(&feed.data, 73), 100_200_000);
    assert_eq!(u64_at(&feed.data, 81), 400_000);
    assert_eq!(&feed.data[264..288], &digest_of(1));
    assert_eq!(feed.data[238], 0);
    assert_eq!(feed.data[239], 0);
    let rec = svm.get_account(&a.record().0).unwrap();
    assert_eq!(&rec.data[..8], RECORD_MAGIC);
    assert_eq!(&rec.data[168..192], &digest_of(1));
    // Exact replay is idempotent.
    send_ixs(&mut svm, &payer, vec![agg]).expect("idempotent replay should succeed");
}

#[test]
fn g0002_feed_pair_digest_enforced() {
    let (mut svm, payer, program) = setup();
    let pub_key = publisher();
    let mint = [0x22; 32];
    let (mut a, mut b) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x41; 32],
        [0x42; 32],
        50_000_000,
        50_000_000,
        50_000,
        50_000,
        10_000_000_000,
        10_000_000_000,
        0,
        0,
        990,
        1_699_999_990,
        995,
        [0u8; 24],
    );
    // All-zero pairDigest rejected in Observe (1020).
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![
            ed25519_ix(&pub_key, &a.message()),
            ix_observe(program, payer.pubkey(), a.record().0),
        ],
    );
    assert_custom_err(res, 1020);
    // Mismatched pairDigest rejected in Aggregate (1017).
    a.pair_digest = digest_of(2);
    b.pair_digest = digest_of(3);
    observe_pair(&mut svm, &payer, &pub_key, &a, &b);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a.feed().0,
            a.record().0,
            b.record().0,
            &[],
        )],
    );
    assert_custom_err(res, 1017);
}

#[test]
fn g0002_feed_two_hop_wsol_happy_and_rejections() {
    let (mut svm, payer, program) = setup();
    let pub_key = publisher();
    let r_price: u64 = 180_000_000; // 180 USDC per SOL
    let r_conf: u64 = 360_000; // 0.2%
    let sol_feed = seed_sol_usdc_feed(
        &mut svm,
        &payer,
        &pub_key,
        program,
        r_price,
        r_conf,
        990,
        1_699_999_990,
        995,
    );

    let mint = [0x23; 32];
    let p_t: u64 = 1_000_000; // 1 SOL per lot
    let c_t: u64 = 5_000; // 0.5%
    let d_wsol: u64 = 200_000_000; // 200 WSOL (E6)
    // obsSlot = 992 -> |992 - 990| = 2 (inclusive MAX_REF_SLOT_DELTA)
    let (a, b) = pair_obs(
        program,
        mint,
        1,
        3,
        [0x51; 32],
        [0x52; 32],
        p_t,
        p_t,
        c_t,
        c_t,
        d_wsol,
        d_wsol,
        0,
        1, // OBS_FLAG_TWO_HOP_WSOL
        992,
        1_699_999_992,
        995,
        digest_of(10),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a, &b);

    // Missing solUsdcFeed account -> 1023.
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a.feed().0,
            a.record().0,
            b.record().0,
            &[],
        )],
    );
    assert_custom_err(res, 1023);

    // Happy path with solUsdcFeed at delta = 2.
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a.feed().0,
            a.record().0,
            b.record().0,
            &[sol_feed],
        )],
    )
    .expect("two-hop aggregate should succeed");

    let expected_p = (p_t as u128 * r_price as u128 / SCALE_E6) as u64;
    let hi = ((p_t + c_t) as u128 * (r_price + r_conf) as u128).div_ceil(SCALE_E6) as u64;
    let lo = ((p_t - c_t) as u128 * (r_price - r_conf) as u128 / SCALE_E6) as u64;
    let expected_c = (hi - expected_p).max(expected_p - lo);
    let expected_d = (d_wsol as u128 * (r_price - r_conf) as u128 / SCALE_E6) as u64;
    let feed = svm.get_account(&a.feed().0).unwrap();
    assert_eq!(u64_at(&feed.data, 73), expected_p);
    assert_eq!(u64_at(&feed.data, 81), expected_c);
    assert_eq!(u64_at(&feed.data, 216), expected_d);
    assert_eq!(feed.data[238], 1);
    assert_eq!(u64_at(&feed.data, 240), 990);

    // Self-referential WSOL_MINT with two-hop flag rejected in Observe (1023).
    let (bad_wsol, _) = pair_obs(
        program,
        FEED_WSOL_MINT,
        1,
        2,
        [0x55; 32],
        [0x56; 32],
        p_t,
        p_t,
        c_t,
        c_t,
        d_wsol,
        d_wsol,
        0,
        1,
        992,
        1_699_999_992,
        995,
        digest_of(11),
    );
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![
            ed25519_ix(&pub_key, &bad_wsol.message()),
            ix_observe(program, payer.pubkey(), bad_wsol.record().0),
        ],
    );
    assert_custom_err(res, 1023);

    // Slot delta > 2 rejected (1023).
    let (a2, b2) = pair_obs(
        program,
        mint,
        1,
        3,
        [0x51; 32],
        [0x52; 32],
        p_t,
        p_t,
        c_t,
        c_t,
        d_wsol,
        d_wsol,
        0,
        1,
        993,
        1_699_999_995,
        996,
        digest_of(12),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a2, &b2);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a2.feed().0,
            a2.record().0,
            b2.record().0,
            &[sol_feed],
        )],
    );
    assert_custom_err(res, 1023);

    // Stale solUsdcFeed rejected (1010). Use a distinct mint so obsSlot stays within delta <= 2.
    set_clock(&mut svm, 1200, 1_700_000_000);
    let mint_stale = [0x44; 32];
    let (a3, b3) = pair_obs(
        program,
        mint_stale,
        1,
        3,
        [0x53; 32],
        [0x54; 32],
        p_t,
        p_t,
        c_t,
        c_t,
        d_wsol,
        d_wsol,
        0,
        1,
        992,
        1_700_000_000,
        1195,
        digest_of(13),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a3, &b3);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a3.feed().0,
            a3.record().0,
            b3.record().0,
            &[sol_feed],
        )],
    );
    assert_custom_err(res, 1010);

    // Non-zero lotExp on solUsdcFeed rejected (1023).
    set_clock(&mut svm, 1000, 1_700_000_000);
    let mut bad_sol = svm.get_account(&sol_feed).unwrap();
    bad_sol.data[232] = 1;
    svm.set_account(sol_feed, bad_sol).unwrap();
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a2.feed().0,
            a2.record().0,
            b2.record().0,
            &[sol_feed],
        )],
    );
    assert_custom_err(res, 1023);
}

#[test]
fn g0002_feed_single_pda_lot_exp_lock() {
    let (mut svm, payer, program) = setup();
    let pub_key = publisher();
    let mint = [0x24; 32];
    let (a1, b1) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x61; 32],
        [0x62; 32],
        100_000_000,
        100_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        990,
        1_699_999_990,
        995,
        digest_of(20),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a1, &b1);
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a1.feed().0,
            a1.record().0,
            b1.record().0,
            &[],
        )],
    )
    .expect("initial feed creation");

    // Attempt lotExp change 0 -> 1 without mintState -> fails.
    let (a2, b2) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x61; 32],
        [0x62; 32],
        100_000_000,
        100_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        1,
        0,
        991,
        1_699_999_995,
        996,
        digest_of(21),
    );
    assert_eq!(a1.feed().0, a2.feed().0, "single feed PDA per mint");
    observe_pair(&mut svm, &payer, &pub_key, &a2, &b2);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a2.feed().0,
            a2.record().0,
            b2.record().0,
            &[],
        )],
    );
    assert_custom_err(res, 1022);

    // Uncreated mintState allows lotExp change 0 -> 1.
    let mint_state = a2.mint_state().0;
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a2.feed().0,
            a2.record().0,
            b2.record().0,
            &[mint_state],
        )],
    )
    .expect("uncreated mintState allows lotExp change");
    assert_eq!(svm.get_account(&a2.feed().0).unwrap().data[232], 1);

    // Active market (activeMarket = 1) blocks lotExp change 1 -> 2 (1022).
    write_mint_state(&mut svm, &mint, 1);
    let (a3, b3) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x61; 32],
        [0x62; 32],
        100_000_000,
        100_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        2,
        0,
        992,
        1_699_999_998,
        997,
        digest_of(22),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a3, &b3);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a3.feed().0,
            a3.record().0,
            b3.record().0,
            &[mint_state],
        )],
    );
    assert_custom_err(res, 1022);

    // Cleared mintState (activeMarket = 0) allows lotExp change 1 -> 2.
    write_mint_state(&mut svm, &mint, 0);
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a3.feed().0,
            a3.record().0,
            b3.record().0,
            &[mint_state],
        )],
    )
    .expect("unlocked mintState allows lotExp change");
    assert_eq!(svm.get_account(&a3.feed().0).unwrap().data[232], 2);
}

#[test]
fn g0002_feed_circuit_breaker_arm_and_confirm() {
    let (mut svm, payer, program) = setup();
    let pub_key = publisher();
    let mint = [0x25; 32];
    let t0 = 1_700_000_000;
    let (a0, b0) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x71; 32],
        [0x72; 32],
        100_000_000,
        100_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        995,
        t0,
        998,
        digest_of(30),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a0, &b0);
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a0.feed().0,
            a0.record().0,
            b0.record().0,
            &[],
        )],
    )
    .unwrap();

    // Small 10% move after 10s (cap = min(3500, 500 + 500) = 1000 bps = 10%) succeeds.
    set_clock(&mut svm, 1025, t0 + 10);
    let (a1, b1) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x71; 32],
        [0x72; 32],
        110_000_000,
        110_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        1010,
        t0 + 10,
        1020,
        digest_of(31),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a1, &b1);
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a1.feed().0,
            a1.record().0,
            b1.record().0,
            &[],
        )],
    )
    .expect("10% move inside time-scaled cap should pass");

    // 50% jump (> 35% max cap) rejected by Aggregate (1021), leaving price untouched.
    set_clock(&mut svm, 1100, t0 + 40);
    let (a2, b2) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x71; 32],
        [0x72; 32],
        165_000_000,
        165_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        1080,
        t0 + 40,
        1095,
        digest_of(32),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a2, &b2);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a2.feed().0,
            a2.record().0,
            b2.record().0,
            &[],
        )],
    );
    assert_custom_err(res, 1021);
    assert_eq!(u64_at(&svm.get_account(&a2.feed().0).unwrap().data, 73), 110_000_000);

    // ArmCircuitBreaker (op 2) records pending breach without modifying price.
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            2,
            program,
            payer.pubkey(),
            a2.feed().0,
            a2.record().0,
            b2.record().0,
            &[],
        )],
    )
    .expect("arm circuit breaker should succeed");
    let armed = svm.get_account(&a2.feed().0).unwrap();
    assert_eq!(u64_at(&armed.data, 73), 110_000_000);
    assert_eq!(armed.data[239], 1);
    assert_eq!(u64_at(&armed.data, 248), 165_000_000);
    assert_eq!(u64_at(&armed.data, 256), (t0 + 40) as u64);

    // Early Aggregate before 300s cooldown still fails (1021).
    set_clock(&mut svm, 1200, t0 + 200);
    let (a3, b3) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x71; 32],
        [0x72; 32],
        165_000_000,
        165_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        1180,
        t0 + 200,
        1195,
        digest_of(33),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a3, &b3);
    let res = send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a3.feed().0,
            a3.record().0,
            b3.record().0,
            &[],
        )],
    );
    assert_custom_err(res, 1021);

    // Confirming Aggregate at >= 300s within agreement band succeeds and clears breakerState.
    set_clock(&mut svm, 1300, t0 + 340);
    let (a4, b4) = pair_obs(
        program,
        mint,
        1,
        2,
        [0x71; 32],
        [0x72; 32],
        166_000_000,
        166_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        1280,
        t0 + 340,
        1295,
        digest_of(34),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a4, &b4);
    send_ixs(
        &mut svm,
        &payer,
        vec![ix_eval_agg(
            1,
            program,
            payer.pubkey(),
            a4.feed().0,
            a4.record().0,
            b4.record().0,
            &[],
        )],
    )
    .expect("confirmed post-cooldown aggregate should pass");
    let cleared = svm.get_account(&a4.feed().0).unwrap();
    assert_eq!(u64_at(&cleared.data, 73), 166_000_000);
    assert_eq!(cleared.data[239], 0);
    assert_eq!(u64_at(&cleared.data, 248), 0);
    assert_eq!(u64_at(&cleared.data, 256), 0);
}

#[test]
fn g0002_feed_circuit_breaker_hardening() {
    let (mut svm, payer, program) = setup();
    let pub_key = publisher();
    let mint = [0x29; 32];
    let t0 = 1_700_000_000i64;
    set_clock(&mut svm, 1000, t0);
    let (a0, b0) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        100_000_000, 100_000_000, 100_000, 100_000,
        20_000_000_000, 20_000_000_000, 0, 0, 995, t0, 998, digest_of(50),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a0, &b0);

    // Arm on uninitialized feed fails with 1021.
    let res = send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(2, program, payer.pubkey(), a0.feed().0, a0.record().0, b0.record().0, &[])],
    );
    assert_custom_err(res, 1021);

    // Initialize feed at 100.
    send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(1, program, payer.pubkey(), a0.feed().0, a0.record().0, b0.record().0, &[])],
    ).expect("init aggregate");

    // Arm on non-breaching move (+2% inside 5% base cap) fails with 1021.
    set_clock(&mut svm, 1010, t0 + 1);
    let (a_small, b_small) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        102_000_000, 102_000_000, 100_000, 100_000,
        20_000_000_000, 20_000_000_000, 0, 0, 1005, t0 + 1, 1008, digest_of(51),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_small, &b_small);
    let res = send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(2, program, payer.pubkey(), a_small.feed().0, a_small.record().0, b_small.record().0, &[])],
    );
    assert_custom_err(res, 1021);

    // Arm with lotChanged fails with 1021 even when mintState is unlocked.
    let mint_state = write_mint_state(&mut svm, &mint, 0);
    set_clock(&mut svm, 1020, t0 + 10);
    let (a_lot, b_lot) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        160_000_000, 160_000_000, 100_000, 100_000,
        20_000_000_000, 20_000_000_000, 1, 0, 1015, t0 + 10, 1018, digest_of(52),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_lot, &b_lot);
    let res = send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(2, program, payer.pubkey(), a_lot.feed().0, a_lot.record().0, b_lot.record().0, &[mint_state])],
    );
    assert_custom_err(res, 1021);

    // Valid downward crash arm (-50% -> 50) succeeds and exact repeat is idempotent.
    set_clock(&mut svm, 1030, t0 + 20);
    let (a_arm, b_arm) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        50_000_000, 50_000_000, 50_000, 50_000,
        20_000_000_000, 20_000_000_000, 0, 0, 1025, t0 + 20, 1028, digest_of(53),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_arm, &b_arm);
    let arm_ix = ix_eval_agg(2, program, payer.pubkey(), a_arm.feed().0, a_arm.record().0, b_arm.record().0, &[]);
    send_ixs(&mut svm, &payer, vec![arm_ix.clone()]).expect("downward arm");
    send_ixs(&mut svm, &payer, vec![arm_ix]).expect("idempotent re-arm");

    // Griefing overwrite / cooldown reset during active window fails with 1021.
    set_clock(&mut svm, 1100, t0 + 200);
    let (a_grief, b_grief) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        40_000_000, 40_000_000, 50_000, 50_000,
        20_000_000_000, 20_000_000_000, 0, 0, 1095, t0 + 200, 1098, digest_of(54),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_grief, &b_grief);
    let res = send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(2, program, payer.pubkey(), a_grief.feed().0, a_grief.record().0, b_grief.record().0, &[])],
    );
    assert_custom_err(res, 1021);
    let armed = svm.get_account(&a_arm.feed().0).unwrap();
    assert_eq!(u64_at(&armed.data, 248), 50_000_000);
    assert_eq!(u64_at(&armed.data, 256), (t0 + 20) as u64);

    // Post-cooldown confirm outside 1% band (52 vs 50) fails with 1021.
    set_clock(&mut svm, 1200, t0 + 400);
    let (a_band, b_band) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        52_000_000, 52_000_000, 50_000, 50_000,
        20_000_000_000, 20_000_000_000, 0, 0, 1195, t0 + 400, 1198, digest_of(55),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_band, &b_band);
    let res = send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(1, program, payer.pubkey(), a_band.feed().0, a_band.record().0, b_band.record().0, &[])],
    );
    assert_custom_err(res, 1021);

    // Expired pending breaker (age 1201 > 300 + 900) fails confirm with 1021, then re-arm succeeds.
    set_clock(&mut svm, 1300, t0 + 1221);
    let (a_exp, b_exp) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        50_000_000, 50_000_000, 50_000, 50_000,
        20_000_000_000, 20_000_000_000, 0, 0, 1295, t0 + 1221, 1298, digest_of(56),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_exp, &b_exp);
    let res = send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(1, program, payer.pubkey(), a_exp.feed().0, a_exp.record().0, b_exp.record().0, &[])],
    );
    assert_custom_err(res, 1021);
    send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(2, program, payer.pubkey(), a_exp.feed().0, a_exp.record().0, b_exp.record().0, &[])],
    ).expect("re-arm after expiry should succeed");
    assert_eq!(u64_at(&svm.get_account(&a_exp.feed().0).unwrap().data, 256), (t0 + 1221) as u64);

    // Normal in-band update (105 vs 100) clears the armed breaker.
    set_clock(&mut svm, 1310, t0 + 1230);
    let (a_ok, b_ok) = pair_obs(
        program, mint, 1, 2, [0x91; 32], [0x92; 32],
        105_000_000, 105_000_000, 50_000, 50_000,
        20_000_000_000, 20_000_000_000, 0, 0, 1305, t0 + 1230, 1308, digest_of(57),
    );
    observe_pair(&mut svm, &payer, &pub_key, &a_ok, &b_ok);
    send_ixs(
        &mut svm, &payer,
        vec![ix_eval_agg(1, program, payer.pubkey(), a_ok.feed().0, a_ok.record().0, b_ok.record().0, &[])],
    ).expect("in-band update should succeed and clear breaker");
    let cleared = svm.get_account(&a_ok.feed().0).unwrap();
    assert_eq!(cleared.data[239], 0);
    assert_eq!(u64_at(&cleared.data, 248), 0);
    assert_eq!(u64_at(&cleared.data, 256), 0);
}

#[test]
fn g0002_feed_fractional_rent_threshold_ceil() {
    let (mut svm, payer, program) = setup();
    let rent_sysvar = Address::from_str_const("SysvarRent111111111111111111111111111111111");
    let mut rent_data = vec![0u8; 17];
    let rate: u64 = 3480;
    let threshold: f64 = 1.5;
    rent_data[0..8].copy_from_slice(&rate.to_le_bytes());
    rent_data[8..16].copy_from_slice(&threshold.to_bits().to_le_bytes());
    rent_data[16] = 50;
    svm.set_account(
        rent_sysvar,
        Account {
            lamports: 1_000_000,
            data: rent_data,
            owner: Address::from_str_const("Sysvar1111111111111111111111111111111111111"),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    let pub_key = publisher();
    let (a, _) = pair_obs(
        program,
        [0x26; 32],
        1,
        2,
        [0x81; 32],
        [0x82; 32],
        100_000_000,
        100_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        995,
        1_699_999_995,
        998,
        digest_of(40),
    );
    send_ixs(
        &mut svm,
        &payer,
        vec![
            ed25519_ix(&pub_key, &a.message()),
            ix_observe(program, payer.pubkey(), a.record().0),
        ],
    )
    .expect("fractional 1.5 rent threshold should succeed");
    let rec = svm.get_account(&a.record().0).unwrap();
    let expected = (rate * (RECORD_SIZE as u64 + 128) * 3).div_ceil(2);
    assert_eq!(rec.lamports, expected);

    // Non-dyadic fractional threshold (1.1f64): must ceil strictly above floor.
    let threshold_11: f64 = 1.1;
    let bits = threshold_11.to_bits();
    let mant = (1u128 << 52) | ((bits & 0x000f_ffff_ffff_ffff) as u128);
    let rshift = 1075u32 - (((bits >> 52) & 0x7ff) as u32);
    let expected_11 = ((rate as u128 * (RECORD_SIZE as u128 + 128) * mant)
        .div_ceil(1u128 << rshift)) as u64;
    let mut rent_data_11 = vec![0u8; 17];
    rent_data_11[0..8].copy_from_slice(&rate.to_le_bytes());
    rent_data_11[8..16].copy_from_slice(&bits.to_le_bytes());
    rent_data_11[16] = 50;
    svm.set_account(
        rent_sysvar,
        Account {
            lamports: 1_000_000,
            data: rent_data_11,
            owner: Address::from_str_const("Sysvar1111111111111111111111111111111111111"),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    let (b, _) = pair_obs(
        program,
        [0x27; 32],
        1,
        2,
        [0x83; 32],
        [0x84; 32],
        100_000_000,
        100_000_000,
        100_000,
        100_000,
        20_000_000_000,
        20_000_000_000,
        0,
        0,
        995,
        1_699_999_995,
        998,
        digest_of(41),
    );
    send_ixs(
        &mut svm,
        &payer,
        vec![
            ed25519_ix(&pub_key, &b.message()),
            ix_observe(program, payer.pubkey(), b.record().0),
        ],
    )
    .expect("fractional 1.1 rent threshold should succeed");
    let rec_b = svm.get_account(&b.record().0).unwrap();
    assert_eq!(rec_b.lamports, expected_11);
}
