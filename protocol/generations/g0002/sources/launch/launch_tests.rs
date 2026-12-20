// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Full-stack Generation 2 LiteSVM E2E tests loading all 5 certified ELFs natively:
// Launch v2, FEED v2, Core, OracleAdapter, and OracleAmmMatcher.
use super::*;
use sha2::{Digest, Sha256};

include!("perpup_launch_terms.rs");
include!("perpup_feed_terms.rs");

const ED25519_PROGRAM: Address =
    Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
const INSTRUCTIONS_SYSVAR: Address =
    Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const FEED_DOMAIN: &[u8; 16] = b"PERPUP_FEED_OBS3";
const TARGET_TEST: u64 = 500_000_000;
const BUFFER_SEED_TEST: u64 = 4_000_000;
const INITIAL_PRICE: u64 = 10_000_000; // $10 per lot
const DEPTH_FULL: u64 = 15_000_000_000; // $15,000 half each venue -> $30,000 total
const DEPTH_HALF: u64 = 15_000_000_000;
const BASE_SLOT: u64 = 1_000;
const BASE_TIME: i64 = 1_760_000_000;
const LAUNCH_TREASURY_ATA: [u8; 32] = [0x7a; 32];

fn launch_id() -> Address {
    Address::new_from_array(FEED_LAUNCH_PROGRAM)
}
fn feed_id() -> Address {
    Address::new_from_array(LAUNCH_FEED_PROGRAM)
}
fn core_id() -> Address {
    Address::new_from_array(LAUNCH_CORE_PROGRAM)
}
fn adapter_id() -> Address {
    Address::new_from_array(LAUNCH_ADAPTER_PROGRAM)
}
fn matcher_id() -> Address {
    Address::new_from_array(LAUNCH_MATCHER_PROGRAM)
}
fn dex_id() -> Address {
    Address::new_from_array(LAUNCH_DEX)
}
fn quote_mint_id() -> Address {
    Address::new_from_array(LAUNCH_QUOTE_MINT)
}
fn treasury_owner_id() -> Address {
    Address::new_from_array(LAUNCH_TREASURY_OWNER)
}

fn publisher_kp() -> Keypair {
    let seed: [u8; 32] = Sha256::digest(b"perpup g0002 test fixture: publisher").into();
    let kp = Keypair::new_from_array(seed);
    assert_eq!(kp.pubkey().to_bytes(), FEED_PUBLISHER);
    kp
}

fn u64_at(data: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(data[off..off + 8].try_into().unwrap())
}

fn u32_at(data: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(data[off..off + 4].try_into().unwrap())
}

fn u16_at(data: &[u8], off: usize) -> u16 {
    u16::from_le_bytes(data[off..off + 2].try_into().unwrap())
}

fn put_u64(data: &mut [u8], off: usize, v: u64) {
    data[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn put_key(data: &mut [u8], off: usize, key: Address) {
    data[off..off + 32].copy_from_slice(key.as_ref());
}

fn token_balance(svm: &LiteSVM, acc: Address) -> u64 {
    let data = svm.get_account(&acc).expect("token account exists").data;
    u64_at(&data, 64)
}

fn mint_supply(svm: &LiteSVM, mint: Address) -> u64 {
    let data = svm.get_account(&mint).expect("mint exists").data;
    u64_at(&data, 36)
}

fn set_clock(svm: &mut LiteSVM, slot: u64, ts: i64) {
    let mut clock = Clock::default();
    clock.slot = slot;
    clock.unix_timestamp = ts;
    svm.set_sysvar(&clock);
}

fn send_signed(
    svm: &mut LiteSVM,
    payer: &Keypair,
    signers: &[&Keypair],
    ixs: Vec<Instruction>,
) -> Result<u64, String> {
    svm.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(
        &ixs,
        Some(&payer.pubkey()),
        signers,
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx)
        .map(|m| m.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn assert_custom(res: Result<u64, String>, code: u32) {
    let err = res.expect_err("expected transaction failure");
    let needle = format!("Custom({code})");
    assert!(err.contains(&needle), "expected {needle}, got {err}");
}

fn put_account(svm: &mut LiteSVM, key: Address, owner: Address, data: Vec<u8>) {
    let lamports = svm.minimum_balance_for_rent_exemption(data.len());
    svm.set_account(
        key,
        Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn seed_mint(svm: &mut LiteSVM, mint: Address, authority: Address, supply: u64) {
    let mut data = vec![0u8; 82];
    data[0] = 1;
    put_key(&mut data, 4, authority);
    put_u64(&mut data, 36, supply);
    data[44] = 6;
    data[45] = 1;
    put_account(svm, mint, TOKEN_PROGRAM_ID, data);
}

fn seed_token(svm: &mut LiteSVM, acc: Address, mint: Address, owner: Address, amount: u64) {
    let mut data = vec![0u8; 165];
    put_key(&mut data, 0, mint);
    put_key(&mut data, 32, owner);
    put_u64(&mut data, 64, amount);
    data[108] = 1;
    put_account(svm, acc, TOKEN_PROGRAM_ID, data);
}

fn create_quote_ata(svm: &mut LiteSVM, owner: Address, amount: u64) -> Address {
    let acc = Keypair::new().pubkey();
    seed_token(svm, acc, quote_mint_id(), owner, amount);
    acc
}

fn create_share_ata(svm: &mut LiteSVM, share_mint: Address, owner: Address) -> Address {
    let acc = Keypair::new().pubkey();
    seed_token(svm, acc, share_mint, owner, 0);
    acc
}

// ============================================================================
// FEED v2 observation & aggregation helpers (real Ed25519 signature checks)
// ============================================================================

#[derive(Clone)]
struct Obs {
    mint: [u8; 32],
    pool: [u8; 32],
    peer_pool: [u8; 32],
    venue: u16,
    peer_venue: u16,
    lot_exp: i8,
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
        let mut m = Vec::with_capacity(256);
        m.extend_from_slice(FEED_DOMAIN);
        m.extend_from_slice(&FEED_GENESIS);
        m.extend_from_slice(feed_id().as_ref());
        m.extend_from_slice(&self.mint);
        m.extend_from_slice(&self.pool);
        m.extend_from_slice(&self.peer_pool);
        m.extend_from_slice(&self.venue.to_le_bytes());
        m.extend_from_slice(&self.peer_venue.to_le_bytes());
        m.extend_from_slice(&[6u8, 6u8, self.lot_exp as u8, 0u8]);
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

    fn record(&self) -> Address {
        let v = self.venue.to_le_bytes();
        Address::find_program_address(
            &[&[b'e', b'v', v[0], v[1]], &self.mint, &self.pool],
            &feed_id(),
        )
        .0
    }
}

fn digest_of(tag: u8) -> [u8; 24] {
    let h = Sha256::digest([tag]);
    let mut out = [0u8; 24];
    out.copy_from_slice(&h[..24]);
    out
}

fn ed25519_ix(signer: &Keypair, msg: &[u8]) -> Instruction {
    let sig = signer.sign_message(msg);
    let mut data = vec![1u8, 0];
    for v in [48u16, u16::MAX, 16, u16::MAX, 112, msg.len() as u16, u16::MAX] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data.extend_from_slice(signer.pubkey().as_ref());
    data.extend_from_slice(sig.as_ref());
    data.extend_from_slice(msg);
    Instruction {
        program_id: ED25519_PROGRAM,
        accounts: vec![],
        data,
    }
}

fn feed_pda(mint: [u8; 32]) -> Address {
    Address::find_program_address(&[b"mfed", &mint], &feed_id()).0
}

fn publish_feed_round(
    svm: &mut LiteSVM,
    payer: &Keypair,
    mint: [u8; 32],
    price: u64,
    depth_each: u64,
    lot_exp: i8,
    obs_slot: u64,
    obs_time: i64,
    signed_slot: u64,
    digest_tag: u8,
    mint_state: Option<Address>,
) -> Result<Address, String> {
    let pub_kp = publisher_kp();
    let pool_a = [0x21u8; 32];
    let pool_b = [0x22u8; 32];
    let pair_digest = digest_of(digest_tag);
    let conf = price / 100; // 1% <= 5%
    let a = Obs {
        mint,
        pool: pool_a,
        peer_pool: pool_b,
        venue: 1,
        peer_venue: 3, // Meteora DLMM
        lot_exp,
        price,
        conf,
        depth: depth_each,
        obs_slot,
        obs_time,
        signed_slot,
        pair_digest,
    };
    let b = Obs {
        pool: pool_b,
        peer_pool: pool_a,
        venue: 3,
        peer_venue: 1,
        ..a.clone()
    };
    let obs_ix = |o: &Obs| Instruction {
        program_id: feed_id(),
        data: vec![0],
        accounts: vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(o.record(), false),
            AccountMeta::new_readonly(INSTRUCTIONS_SYSVAR, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };
    send_signed(
        svm,
        payer,
        &[payer],
        vec![
            ed25519_ix(&pub_kp, &a.message()),
            obs_ix(&a),
            ed25519_ix(&pub_kp, &b.message()),
            obs_ix(&b),
        ],
    )?;
    let feed = feed_pda(mint);
    let mut agg_accs = vec![
        AccountMeta::new(payer.pubkey(), true),
        AccountMeta::new(feed, false),
        AccountMeta::new_readonly(a.record(), false),
        AccountMeta::new_readonly(b.record(), false),
        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
    ];
    if let Some(ms) = mint_state {
        agg_accs.push(AccountMeta::new_readonly(ms, false));
    }
    send_signed(
        svm,
        payer,
        &[payer],
        vec![Instruction {
            program_id: feed_id(),
            data: vec![1],
            accounts: agg_accs,
        }],
    )?;
    Ok(feed)
}

// ============================================================================
// PDA & instruction builders for Launch v2
// ============================================================================

struct CurveAddrs {
    mint: [u8; 32],
    mint_state: Address,
    curve: Address,
    shares_v0: Address,
    escrow: Address,
    fee_escrow: Address,
    market: Address,
    adapter: Address,
    oracle: Address,
    portfolio: Address,
    matcher_v0: Address,
    release: Address,
    reward: Address,
    dep_escrow: Address,
    share_escrow: Address,
    feed: Address,
}

impl CurveAddrs {
    fn new(mint: [u8; 32], epoch: u16) -> Self {
        let lp = launch_id();
        let mint_state = Address::find_program_address(&[b"mnts", &mint], &lp).0;
        let curve = Address::find_program_address(&[b"curv", &mint, &epoch.to_le_bytes()], &lp).0;
        let shares_v0 =
            Address::find_program_address(&[b"shar", curve.as_ref(), &0u16.to_le_bytes()], &lp).0;
        let pda = |tag: &[u8]| Address::find_program_address(&[tag, curve.as_ref()], &lp).0;
        let escrow = pda(b"escr");
        let fee_escrow = pda(b"fesc");
        let market = pda(b"mrkt");
        let adapter = pda(b"adpt");
        let oracle =
            Address::find_program_address(&[b"orac", adapter.as_ref()], &adapter_id()).0;
        let portfolio = pda(b"pfl_");
        let matcher_v0 =
            Address::find_program_address(&[b"mctx", curve.as_ref(), &0u32.to_le_bytes()], &lp).0;
        let release = pda(b"resc");
        let reward = pda(b"rwrd");
        let dep_escrow = pda(b"desc");
        let share_escrow = pda(b"sesc");
        let feed = feed_pda(mint);
        Self {
            mint,
            mint_state,
            curve,
            shares_v0,
            escrow,
            fee_escrow,
            market,
            adapter,
            oracle,
            portfolio,
            matcher_v0,
            release,
            reward,
            dep_escrow,
            share_escrow,
            feed,
        }
    }

    fn shares_reset(&self, nonce: u16) -> Address {
        Address::find_program_address(
            &[b"shar", self.curve.as_ref(), &nonce.to_le_bytes()],
            &launch_id(),
        )
        .0
    }

    fn reset_escrow(&self, nonce: u16) -> Address {
        Address::find_program_address(
            &[b"rste", self.curve.as_ref(), &nonce.to_le_bytes()],
            &launch_id(),
        )
        .0
    }

    fn reset_record(&self, nonce: u16) -> Address {
        Address::find_program_address(
            &[b"rstr", self.curve.as_ref(), &nonce.to_le_bytes()],
            &launch_id(),
        )
        .0
    }

    fn lp_request(&self, user: Address, nonce: u32) -> Address {
        Address::find_program_address(
            &[
                b"lprq",
                self.curve.as_ref(),
                user.as_ref(),
                &nonce.to_le_bytes(),
            ],
            &launch_id(),
        )
        .0
    }

    fn matcher_ver(&self, ver: u32) -> Address {
        Address::find_program_address(
            &[b"mctx", self.curve.as_ref(), &ver.to_le_bytes()],
            &launch_id(),
        )
        .0
    }

    fn lock_lot(&self, holder: Address, lock_epoch: u64, lot: u32) -> Address {
        Address::find_program_address(
            &[
                b"lot_",
                self.curve.as_ref(),
                holder.as_ref(),
                &lock_epoch.to_le_bytes(),
                &lot.to_le_bytes(),
            ],
            &launch_id(),
        )
        .0
    }

    fn epoch_end(&self, lock_epoch: u64) -> Address {
        Address::find_program_address(
            &[b"lend", self.curve.as_ref(), &lock_epoch.to_le_bytes()],
            &launch_id(),
        )
        .0
    }

    fn pool_metas(&self, vault: Address, shares: Address) -> Vec<AccountMeta> {
        vec![
            AccountMeta::new(self.curve, false),
            AccountMeta::new(shares, false),
            AccountMeta::new(self.market, false),
            AccountMeta::new(self.portfolio, false),
            AccountMeta::new_readonly(self.feed, false),
            AccountMeta::new_readonly(self.reward, false),
            AccountMeta::new(self.fee_escrow, false),
            AccountMeta::new(dex_id(), false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(quote_mint_id(), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(core_id(), false),
        ]
    }
}

struct Env {
    svm: LiteSVM,
    payer: Keypair,
    vault: Address,
    treasury_ata: Address,
}

impl Env {
    fn new() -> Self {
        let mut svm = LiteSVM::new().with_precompiles();
        for (id, var) in [
            (launch_id(), "PERPUP_G2_LAUNCH_ELF"),
            (feed_id(), "PERPUP_G2_FEED_ELF"),
            (core_id(), "PERPUP_G2_CORE_ELF"),
            (adapter_id(), "PERPUP_G2_ADAPTER_ELF"),
            (matcher_id(), "PERPUP_G2_MATCHER_ELF"),
        ] {
            let path = std::env::var(var).unwrap_or_else(|_| panic!("{var} not set"));
            let bytes = std::fs::read(path).unwrap();
            svm.add_program(id, &bytes).unwrap();
        }
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        set_clock(&mut svm, BASE_SLOT, BASE_TIME);

        // Seed quote mint (6 decimals, classic SPL Token).
        seed_mint(&mut svm, quote_mint_id(), payer.pubkey(), 1_000_000_000_000);
        // Pre-allocate DEX account (136 B, owned by Core) and call real Core InitDex.
        put_account(&mut svm, dex_id(), core_id(), vec![0u8; 136]);
        let (vault, vault_bump) =
            Address::find_program_address(&[b"dvlt", dex_id().as_ref()], &core_id());
        let rent_min = svm.minimum_balance_for_rent_exemption(165).max(2_039_280);
        send_signed(
            &mut svm,
            &payer,
            &[&payer],
            vec![ix_init_dex(
                core_id(),
                dex_id(),
                payer.pubkey(),
                quote_mint_id(),
                vault,
                TOKEN_PROGRAM_ID,
                SYSTEM_PROGRAM_ID,
                vault_bump,
                6,
                0,
                rent_min,
            )],
        )
        .expect("Core InitDex should succeed");
        let treasury_ata = Address::new_from_array(LAUNCH_TREASURY_ATA);
        seed_token(&mut svm, treasury_ata, quote_mint_id(), treasury_owner_id(), 0);
        Self {
            svm,
            payer,
            vault,
            treasury_ata,
        }
    }

    fn ix_open(&self, a: &CurveAddrs, tier: u8) -> Instruction {
        let mut data = Vec::with_capacity(34);
        data.push(0);
        data.extend_from_slice(&a.mint);
        data.push(tier);
        Instruction {
            program_id: launch_id(),
            data,
            accounts: vec![
                AccountMeta::new(self.payer.pubkey(), true),
                AccountMeta::new(a.mint_state, false),
                AccountMeta::new(a.curve, false),
                AccountMeta::new(a.shares_v0, false),
                AccountMeta::new(a.escrow, false),
                AccountMeta::new(a.fee_escrow, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(self.vault, false),
            ],
        }
    }

    fn ix_buy(
        &self,
        a: &CurveAddrs,
        shares: Address,
        buyer: Address,
        buyer_quote: Address,
        buyer_shares: Address,
        amount: u64,
        min_shares: u64,
        expected_tier: u8,
        expected_epoch: u16,
        expected_reset_nonce: u16,
    ) -> Instruction {
        let mut data = Vec::with_capacity(22);
        data.push(1);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&min_shares.to_le_bytes());
        data.push(expected_tier);
        data.extend_from_slice(&expected_epoch.to_le_bytes());
        data.extend_from_slice(&expected_reset_nonce.to_le_bytes());
        Instruction {
            program_id: launch_id(),
            data,
            accounts: vec![
                AccountMeta::new_readonly(buyer, true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new(shares, false),
                AccountMeta::new(buyer_shares, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new(a.escrow, false),
                AccountMeta::new(buyer_quote, false),
                AccountMeta::new(a.fee_escrow, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
        }
    }

    fn ix_sell(
        &self,
        a: &CurveAddrs,
        shares: Address,
        seller: Address,
        seller_shares: Address,
        seller_quote: Address,
        amount: u64,
        min_out: u64,
        flags: u8,
    ) -> Instruction {
        let mut data = Vec::with_capacity(18);
        data.push(3);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&min_out.to_le_bytes());
        data.push(flags);
        Instruction {
            program_id: launch_id(),
            data,
            accounts: vec![
                AccountMeta::new_readonly(seller, true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new(shares, false),
                AccountMeta::new(seller_shares, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new(a.escrow, false),
                AccountMeta::new(seller_quote, false),
                AccountMeta::new(a.fee_escrow, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
        }
    }

    fn ix_graduate(&self, a: &CurveAddrs) -> Instruction {
        Instruction {
            program_id: launch_id(),
            data: vec![6],
            accounts: vec![
                AccountMeta::new(self.payer.pubkey(), true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(core_id(), false),
                AccountMeta::new_readonly(adapter_id(), false),
                AccountMeta::new_readonly(matcher_id(), false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new(a.escrow, false),
                AccountMeta::new_readonly(a.shares_v0, false),
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new(a.market, false),
                AccountMeta::new_readonly(a.oracle, false),
                AccountMeta::new(a.adapter, false),
                AccountMeta::new(a.portfolio, false),
                AccountMeta::new(a.matcher_v0, false),
                AccountMeta::new(a.release, false),
                AccountMeta::new_readonly(a.feed, false),
                AccountMeta::new(a.fee_escrow, false),
                AccountMeta::new(a.mint_state, false),
                AccountMeta::new(a.dep_escrow, false),
                AccountMeta::new(a.share_escrow, false),
            ],
        }
    }

    fn ix_request_deposit(
        &self,
        a: &CurveAddrs,
        user: Address,
        user_quote: Address,
        user_shares: Address,
        amount: u64,
        min_out: u64,
        nonce: u32,
    ) -> Instruction {
        let mut data = Vec::with_capacity(21);
        data.push(12);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&min_out.to_le_bytes());
        data.extend_from_slice(&nonce.to_le_bytes());
        Instruction {
            program_id: launch_id(),
            data,
            accounts: vec![
                AccountMeta::new(user, true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new_readonly(a.market, false),
                AccountMeta::new(a.dep_escrow, false),
                AccountMeta::new(a.lp_request(user, nonce), false),
                AccountMeta::new(user_quote, false),
                AccountMeta::new_readonly(user_shares, false),
                AccountMeta::new_readonly(a.shares_v0, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
        }
    }

    fn ix_request_redeem(
        &self,
        a: &CurveAddrs,
        user: Address,
        user_shares: Address,
        user_quote: Address,
        shares: u64,
        min_out: u64,
        flags: u8,
        lock_lot: u32,
        nonce: u32,
    ) -> Instruction {
        let mut data = Vec::with_capacity(26);
        data.push(16);
        data.extend_from_slice(&shares.to_le_bytes());
        data.extend_from_slice(&min_out.to_le_bytes());
        data.push(flags);
        data.extend_from_slice(&lock_lot.to_le_bytes());
        data.extend_from_slice(&nonce.to_le_bytes());
        Instruction {
            program_id: launch_id(),
            data,
            accounts: vec![
                AccountMeta::new(user, true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new_readonly(a.market, false),
                AccountMeta::new(a.share_escrow, false),
                AccountMeta::new(a.lp_request(user, nonce), false),
                AccountMeta::new(user_shares, false),
                AccountMeta::new_readonly(user_quote, false),
                AccountMeta::new_readonly(a.shares_v0, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
        }
    }

    fn ix_execute_lp(
        &self,
        a: &CurveAddrs,
        keeper: Address,
        req_user: Address,
        req_quote: Address,
        req_shares: Address,
        escrow: Address,
        nonce: u32,
        lock_lot: Address,
    ) -> Instruction {
        let mut accounts = vec![AccountMeta::new(keeper, true)];
        accounts.extend(a.pool_metas(self.vault, a.shares_v0));
        accounts.extend([
            AccountMeta::new(a.lp_request(req_user, nonce), false),
            AccountMeta::new(req_user, false),
            AccountMeta::new(req_quote, false),
            AccountMeta::new(req_shares, false),
            AccountMeta::new(escrow, false),
            AccountMeta::new(lock_lot, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ]);
        Instruction {
            program_id: launch_id(),
            data: vec![21],
            accounts,
        }
    }

    fn ix_cancel_lp(
        &self,
        a: &CurveAddrs,
        caller: Address,
        req_user: Address,
        escrow: Address,
        dest: Address,
        mint: Address,
        nonce: u32,
    ) -> Instruction {
        Instruction {
            program_id: launch_id(),
            data: vec![22],
            accounts: vec![
                AccountMeta::new_readonly(caller, true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new_readonly(a.market, false),
                AccountMeta::new_readonly(a.feed, false),
                AccountMeta::new(a.lp_request(req_user, nonce), false),
                AccountMeta::new(req_user, false),
                AccountMeta::new(escrow, false),
                AccountMeta::new(dest, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
        }
    }

    fn ix_crank_adapter(&self, a: &CurveAddrs) -> Instruction {
        Instruction {
            program_id: adapter_id(),
            data: vec![1],
            accounts: vec![
                AccountMeta::new_readonly(a.adapter, false),
                AccountMeta::new(a.market, false),
                AccountMeta::new_readonly(a.feed, false),
                AccountMeta::new_readonly(a.oracle, false),
                AccountMeta::new_readonly(core_id(), false),
            ],
        }
    }

    fn open_fund_graduate(
        &mut self,
        mint: [u8; 32],
    ) -> (CurveAddrs, Keypair, Address, Address, u64) {
        let a = CurveAddrs::new(mint, 0);
        let ix = self.ix_open(&a, 0);
        send_signed(&mut self.svm, &self.payer, &[&self.payer], vec![ix])
            .expect("OpenCurve should succeed");
        let buyer = Keypair::new();
        self.svm.airdrop(&buyer.pubkey(), 10_000_000_000).unwrap();
        let buyer_quote = create_quote_ata(&mut self.svm, buyer.pubkey(), 2_000_000_000);
        let buyer_shares = create_share_ata(&mut self.svm, a.shares_v0, buyer.pubkey());
        // Buy enough to fill the 500 USDC target + 0.95% fee (ceil(500e6 * 95 / 10000) = 4_750_000).
        let buy_ix = self.ix_buy(
            &a,
            a.shares_v0,
            buyer.pubkey(),
            buyer_quote,
            buyer_shares,
            510_000_000,
            1,
            0,
            0,
            0,
        );
        send_signed(&mut self.svm, &buyer, &[&buyer], vec![buy_ix])
            .expect("Buy to target should succeed");
        publish_feed_round(
            &mut self.svm,
            &self.payer,
            mint,
            INITIAL_PRICE,
            DEPTH_HALF,
            -9,
            BASE_SLOT,
            BASE_TIME,
            BASE_SLOT,
            1,
            None,
        )
        .expect("FEED aggregate should succeed");
        let grad_ix = self.ix_graduate(&a);
        let cu = send_signed(&mut self.svm, &self.payer, &[&self.payer], vec![grad_ix])
            .expect("Graduate should succeed");
        (a, buyer, buyer_quote, buyer_shares, cu)
    }
}

// ============================================================================
// 1. Buy binding, Sell destination guard, Underfunded reset & 0-fee refund
// ============================================================================
#[test]
fn g0002_launch_pre_buy_binding_and_underfunded_reset() {
    let mut env = Env::new();
    let mint = [0x31u8; 32];
    let a = CurveAddrs::new(mint, 0);
    let open_ix = env.ix_open(&a, 0);
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![open_ix])
        .expect("OpenCurve tier 0 should succeed");

    let buyer = Keypair::new();
    env.svm.airdrop(&buyer.pubkey(), 10_000_000_000).unwrap();
    let buyer_quote = create_quote_ata(&mut env.svm, buyer.pubkey(), 100_000_000);
    let buyer_shares = create_share_ata(&mut env.svm, a.shares_v0, buyer.pubkey());
    let curve_owned_dest = create_quote_ata(&mut env.svm, a.curve, 0);
    let curve_owned_shares = create_share_ata(&mut env.svm, a.shares_v0, a.curve);
    let self_owned_dest = Keypair::new().pubkey();
    seed_token(&mut env.svm, self_owned_dest, quote_mint_id(), self_owned_dest, 0);

    // Wrong tier -> 931
    let bad_tier_ix = env.ix_buy(&a, a.shares_v0, buyer.pubkey(), buyer_quote, buyer_shares, 20_000_000, 1, 1, 0, 0);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![bad_tier_ix]),
        931,
    );
    // Wrong epoch -> 931
    let bad_epoch_ix = env.ix_buy(&a, a.shares_v0, buyer.pubkey(), buyer_quote, buyer_shares, 20_000_000, 1, 0, 1, 0);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![bad_epoch_ix]),
        931,
    );
    // Wrong resetNonce -> 931 (H-1)
    let bad_nonce_ix = env.ix_buy(&a, a.shares_v0, buyer.pubkey(), buyer_quote, buyer_shares, 20_000_000, 1, 0, 0, 1);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![bad_nonce_ix]),
        931,
    );
    // Buy into curve-owned share ATA -> 935 (M-2)
    let bad_share_dest_ix = env.ix_buy(&a, a.shares_v0, buyer.pubkey(), buyer_quote, curve_owned_shares, 20_000_000, 1, 0, 0, 0);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![bad_share_dest_ix]),
        935,
    );

    // Buy 30 USDC (>= 5% of 500 USDC = 25 USDC)
    let buy_ix = env.ix_buy(&a, a.shares_v0, buyer.pubkey(), buyer_quote, buyer_shares, 30_000_000, 1, 0, 0, 0);
    send_signed(&mut env.svm, &buyer, &[&buyer], vec![buy_ix])
        .expect("valid Buy should succeed");
    let sh_bal = token_balance(&env.svm, buyer_shares);
    assert!(sh_bal > 0);

    // Sell to curve-owned quote dest -> 935
    let bad_sell_ix = env.ix_sell(&a, a.shares_v0, buyer.pubkey(), buyer_shares, curve_owned_dest, sh_bal / 4, 0, 0);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![bad_sell_ix]),
        935,
    );
    // Sell to self-owned quote dest (auth == dest.key) -> 935 (L-3)
    let self_sell_ix = env.ix_sell(&a, a.shares_v0, buyer.pubkey(), buyer_shares, self_owned_dest, sh_bal / 4, 0, 0);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![self_sell_ix]),
        935,
    );

    // Reset refused before 3600s grace period -> 909 (H-1)
    let shares_v1 = a.shares_reset(1);
    let r_esc = a.reset_escrow(0);
    let r_rec = a.reset_record(0);
    let ix_reset = |payer: Address, tier: u8| {
        Instruction {
            program_id: launch_id(),
            data: vec![11, tier],
            accounts: vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(a.curve, false),
                AccountMeta::new_readonly(a.shares_v0, false),
                AccountMeta::new(shares_v1, false),
                AccountMeta::new(a.escrow, false),
                AccountMeta::new(a.fee_escrow, false),
                AccountMeta::new(r_esc, false),
                AccountMeta::new(r_rec, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
        }
    };
    let early_reset_ix = ix_reset(env.payer.pubkey(), 0);
    assert_custom(
        send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![early_reset_ix]),
        909,
    );

    // Advance past 3600s grace period; reset still refused while reserve >= 5% target -> 934
    set_clock(&mut env.svm, BASE_SLOT + 100, BASE_TIME + 3_600);
    let reset_ix = ix_reset(env.payer.pubkey(), 0);
    assert_custom(
        send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![reset_ix]),
        934,
    );

    // Sell half so reserve drops strictly below 25 USDC.
    let sell_ix = env.ix_sell(&a, a.shares_v0, buyer.pubkey(), buyer_shares, buyer_quote, sh_bal / 2, 0, 0);
    send_signed(&mut env.svm, &buyer, &[&buyer], vec![sell_ix])
        .expect("valid Sell should succeed");
    let curve_data = env.svm.get_account(&a.curve).unwrap().data;
    let reserve_before_reset = u64_at(&curve_data, 168);
    assert!(reserve_before_reset > 0 && reserve_before_reset < 25_000_000);
    let rem_shares_v0 = token_balance(&env.svm, buyer_shares);

    // Permissionless ResetUnderfundedCurve succeeds and creates resetEscrow/resetRecord/shareMint v1.
    let reset_ix2 = ix_reset(env.payer.pubkey(), 0);
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![reset_ix2])
        .expect("ResetUnderfundedCurve < 5% should succeed");
    assert_eq!(token_balance(&env.svm, a.escrow), 0);
    assert_eq!(token_balance(&env.svm, r_esc), reserve_before_reset);
    let curve_after = env.svm.get_account(&a.curve).unwrap().data;
    assert_eq!(u16_at(&curve_after, 412), 1); // resetNonce == 1
    assert_eq!(&curve_after[48..80], shares_v1.as_ref());

    // A new buyer enters v1 on resetNonce 1 (curve epoch is still 0).
    let buyer2 = Keypair::new();
    env.svm.airdrop(&buyer2.pubkey(), 10_000_000_000).unwrap();
    let b2_quote = create_quote_ata(&mut env.svm, buyer2.pubkey(), 100_000_000);
    let b2_shares = create_share_ata(&mut env.svm, shares_v1, buyer2.pubkey());
    let b2_buy_ix = env.ix_buy(&a, shares_v1, buyer2.pubkey(), b2_quote, b2_shares, 10_000_000, 1, 0, 0, 1);
    send_signed(&mut env.svm, &buyer2, &[&buyer2], vec![b2_buy_ix])
        .expect("v1 Buy should succeed");
    let v1_escrow_before = token_balance(&env.svm, a.escrow);
    assert!(v1_escrow_before > 0);

    // v0 holder receives exact 0-fee refund with zero dust; v1 escrow untouched.
    let q_before = token_balance(&env.svm, buyer_quote);
    let mut ref_data = Vec::with_capacity(9);
    ref_data.push(18);
    ref_data.extend_from_slice(&rem_shares_v0.to_le_bytes());
    let ix_refund = Instruction {
        program_id: launch_id(),
        data: ref_data,
        accounts: vec![
            AccountMeta::new_readonly(buyer.pubkey(), true),
            AccountMeta::new_readonly(a.curve, false),
            AccountMeta::new(r_rec, false),
            AccountMeta::new(a.shares_v0, false),
            AccountMeta::new(buyer_shares, false),
            AccountMeta::new(r_esc, false),
            AccountMeta::new(buyer_quote, false),
            AccountMeta::new_readonly(quote_mint_id(), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    };
    send_signed(&mut env.svm, &buyer, &[&buyer], vec![ix_refund.clone()])
        .expect("RefundResetHolder should succeed");
    assert_eq!(token_balance(&env.svm, buyer_quote) - q_before, reserve_before_reset);
    assert_eq!(token_balance(&env.svm, r_esc), 0);
    assert_eq!(token_balance(&env.svm, a.escrow), v1_escrow_before);
    // Double-claim refused (902: remSup == 0).
    assert_custom(send_signed(&mut env.svm, &buyer, &[&buyer], vec![ix_refund]), 902);

    // Also verify zero-supply reset (sup == 0) skips resetEscrow/resetRecord cleanly.
    let mint0 = [0x39u8; 32];
    let a0 = CurveAddrs::new(mint0, 0);
    let open0 = env.ix_open(&a0, 0);
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![open0]).unwrap();
    set_clock(&mut env.svm, BASE_SLOT + 200, BASE_TIME + 7_200);
    let r0_ix = Instruction {
        program_id: launch_id(),
        data: vec![11, 0],
        accounts: vec![
            AccountMeta::new(env.payer.pubkey(), true),
            AccountMeta::new(a0.curve, false),
            AccountMeta::new_readonly(a0.shares_v0, false),
            AccountMeta::new(a0.shares_reset(1), false),
            AccountMeta::new(a0.escrow, false),
            AccountMeta::new(a0.fee_escrow, false),
            AccountMeta::new(a0.reset_escrow(0), false),
            AccountMeta::new(a0.reset_record(0), false),
            AccountMeta::new_readonly(quote_mint_id(), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![r0_ix])
        .expect("sup == 0 ResetUnderfundedCurve should succeed");
    assert!(env.svm.get_account(&a0.reset_record(0)).is_none());
    println!("[PASS] g0002_launch_pre_buy_binding_and_underfunded_reset");
}

// ============================================================================
// 2. Graduate (23 accs), FEED v2 lotExp lock (1022), RedeemResolved blocked
// ============================================================================
#[test]
fn g0002_launch_graduate_and_feed_lot_lock() {
    let mut env = Env::new();
    let mint = [0x32u8; 32];
    let (a, buyer, buyer_quote, buyer_shares, cu) = env.open_fund_graduate(mint);
    assert!(cu <= 400_000, "Graduate used {cu} CU");
    println!("Graduate v2 compute units: {cu}");

    let curve = env.svm.get_account(&a.curve).unwrap().data;
    assert_eq!(curve[8], 2); // phase == 2
    assert_eq!(curve[14], (-9i8) as u8);
    assert_eq!(u32_at(&curve, 408), 0); // matcherVersion == 0
    let market = env.svm.get_account(&a.market).unwrap().data;
    assert_eq!(u64_at(&market, 168), 40_000_000); // coreMaxOi from depthRisk = 4.5B * 8/9 / $10 * E6
    assert_eq!(u64_at(&market, 112), 9_000); // MarketOff.maxStaleness = 112 (Percolator/Layout.lean)
    let ms = env.svm.get_account(&a.mint_state).unwrap().data;
    assert_eq!(ms[48], 1); // activeMarket == 1
    assert_eq!(token_balance(&env.svm, env.vault), TARGET_TEST + BUFFER_SEED_TEST);
    assert_eq!(token_balance(&env.svm, a.escrow), 0);
    assert!(env.svm.get_account(&a.dep_escrow).is_some());
    assert!(env.svm.get_account(&a.share_escrow).is_some());
    assert!(env.svm.get_account(&a.matcher_v0).is_some());

    // FEED v2 rejects lotExp change while mintState.activeMarket == 1 (Custom(1022)).
    set_clock(&mut env.svm, BASE_SLOT + 5, BASE_TIME + 5);
    let err = publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -6, // changed from -9!
        BASE_SLOT + 5,
        BASE_TIME + 5,
        BASE_SLOT + 5,
        2,
        Some(a.mint_state),
    )
    .expect_err("FEED lotExp change must be rejected while market is active");
    assert!(err.contains("Custom(1022)"), "expected Custom(1022), got {err}");

    // RedeemResolved (op 7) refused on active market -> 900.
    let mut rd = Vec::with_capacity(22);
    rd.push(7);
    rd.extend_from_slice(&1_000u64.to_le_bytes());
    rd.extend_from_slice(&0u64.to_le_bytes());
    rd.push(0);
    rd.extend_from_slice(&0u32.to_le_bytes());
    let mut accs = vec![AccountMeta::new(buyer.pubkey(), true)];
    accs.extend(a.pool_metas(env.vault, a.shares_v0));
    accs.extend([
        AccountMeta::new(buyer_shares, false),
        AccountMeta::new(a.lock_lot(buyer.pubkey(), 0, 0), false),
        AccountMeta::new(buyer_quote, false),
        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
    ]);
    assert_custom(
        send_signed(
            &mut env.svm,
            &buyer,
            &[&buyer],
            vec![Instruction {
                program_id: launch_id(),
                data: rd,
                accounts: accs,
            }],
        ),
        900,
    );
    println!("[PASS] g0002_launch_graduate_and_feed_lot_lock");
}

// ============================================================================
// 3. Forward-priced LP requests, anti-free-option cancel, slippage refund, rent
// ============================================================================
#[test]
fn g0002_launch_forward_pricing_and_cancel() {
    let mut env = Env::new();
    let mint = [0x33u8; 32];
    let (a, _buyer, _bq, _bs, _) = env.open_fund_graduate(mint);

    let lp = Keypair::new();
    env.svm.airdrop(&lp.pubkey(), 10_000_000_000).unwrap();
    let lp_quote = create_quote_ata(&mut env.svm, lp.pubkey(), 500_000_000);
    let lp_shares = create_share_ata(&mut env.svm, a.shares_v0, lp.pubkey());
    let keeper = Keypair::new();
    env.svm.airdrop(&keeper.pubkey(), 10_000_000_000).unwrap();

    // RequestDeposit with shareEscrow as userShares must fail with 935 (M-2).
    let bad_req_dep = env.ix_request_deposit(&a, lp.pubkey(), lp_quote, a.share_escrow, 10_000_000, 1, 9);
    assert_custom(
        send_signed(&mut env.svm, &lp, &[&lp], vec![bad_req_dep]),
        935,
    );

    // Nonce 0: happy path with permissionless execution & 100% rent refund to lp.
    let lp_sol_before = env.svm.get_account(&lp.pubkey()).unwrap().lamports;
    let req0 = a.lp_request(lp.pubkey(), 0);
    let req0_ix = env.ix_request_deposit(&a, lp.pubkey(), lp_quote, lp_shares, 100_000_000, 1, 0);
    send_signed(&mut env.svm, &lp, &[&lp], vec![req0_ix])
        .expect("RequestDeposit 0 should succeed");
    let req0_rent = env.svm.get_account(&req0).unwrap().lamports;
    let lp_sol_after_req = env.svm.get_account(&lp.pubkey()).unwrap().lamports;
    assert_eq!(lp_sol_before - lp_sol_after_req, req0_rent + 5_000);

    // Same-round ExecuteLpRequest -> 932.
    let dummy_lot = a.lock_lot(lp.pubkey(), 0, 99);
    let exec0_early = env.ix_execute_lp(&a, keeper.pubkey(), lp.pubkey(), lp_quote, lp_shares, a.dep_escrow, 0, dummy_lot);
    assert_custom(
        send_signed(&mut env.svm, &keeper, &[&keeper], vec![exec0_early]),
        932,
    );
    // Early cancel (< 150 slots) -> 932.
    set_clock(&mut env.svm, BASE_SLOT + 149, BASE_TIME + 60);
    let cancel0_early = env.ix_cancel_lp(&a, lp.pubkey(), lp.pubkey(), a.dep_escrow, lp_quote, quote_mint_id(), 0);
    assert_custom(
        send_signed(&mut env.svm, &lp, &[&lp], vec![cancel0_early]),
        932,
    );

    // Armed circuit breaker (feed[239] = 1) blocks cancel even >= 150 slots before expiry (M-3).
    let orig_feed = env.svm.get_account(&a.feed).unwrap();
    let mut armed_feed = orig_feed.clone();
    armed_feed.data[239] = 1;
    env.svm.set_account(a.feed, armed_feed).unwrap();
    set_clock(&mut env.svm, BASE_SLOT + 200, BASE_TIME + 80);
    let cancel0_breaker = env.ix_cancel_lp(&a, lp.pubkey(), lp.pubkey(), a.dep_escrow, lp_quote, quote_mint_id(), 0);
    assert_custom(
        send_signed(&mut env.svm, &lp, &[&lp], vec![cancel0_breaker]),
        932,
    );
    env.svm.set_account(a.feed, orig_feed).unwrap();

    // Advance slot and publish strictly newer FEED round.
    set_clock(&mut env.svm, BASE_SLOT + 200, BASE_TIME + 80);
    publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -9,
        BASE_SLOT + 200,
        BASE_TIME + 80,
        BASE_SLOT + 200,
        3,
        None,
    )
    .unwrap();
    // Cancel blocked while feedReady and < 1800 slots -> 932.
    let cancel0_ready = env.ix_cancel_lp(&a, lp.pubkey(), lp.pubkey(), a.dep_escrow, lp_quote, quote_mint_id(), 0);
    assert_custom(
        send_signed(&mut env.svm, &lp, &[&lp], vec![cancel0_ready]),
        932,
    );

    // Keeper executes permissionlessly; lp gets shares and 100% rent refund.
    let exec0_ix = env.ix_execute_lp(&a, keeper.pubkey(), lp.pubkey(), lp_quote, lp_shares, a.dep_escrow, 0, dummy_lot);
    send_signed(&mut env.svm, &keeper, &[&keeper], vec![exec0_ix])
        .expect("ExecuteLpRequest 0 should succeed");
    assert!(token_balance(&env.svm, lp_shares) > 0);
    assert!(env.svm.get_account(&req0).is_none() || env.svm.get_account(&req0).unwrap().lamports == 0);
    // 3 failed cancel txs signed by lp (cancel0_early, cancel0_breaker, cancel0_ready) = 15_000 lamports.
    assert_eq!(
        env.svm.get_account(&lp.pubkey()).unwrap().lamports,
        lp_sol_after_req + req0_rent - 15_000
    );

    // Nonce 1: impossible minOut -> non-bricking slippage refund + rent refund.
    let q_before_1 = token_balance(&env.svm, lp_quote);
    let lp_sol_1 = env.svm.get_account(&lp.pubkey()).unwrap().lamports;
    let req1 = a.lp_request(lp.pubkey(), 1);
    let req1_ix = env.ix_request_deposit(&a, lp.pubkey(), lp_quote, lp_shares, 50_000_000, u64::MAX, 1);
    send_signed(&mut env.svm, &lp, &[&lp], vec![req1_ix]).unwrap();
    let req1_rent = env.svm.get_account(&req1).unwrap().lamports;
    set_clock(&mut env.svm, BASE_SLOT + 210, BASE_TIME + 90);
    publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -9,
        BASE_SLOT + 210,
        BASE_TIME + 90,
        BASE_SLOT + 210,
        4,
        None,
    )
    .unwrap();
    // Mismatched feed.lotExp != curve.lotExp rejected on ExecuteLpRequest with 905 (M-4).
    let good_feed_1 = env.svm.get_account(&a.feed).unwrap();
    let mut bad_lot_feed = good_feed_1.clone();
    bad_lot_feed.data[232] = (-6i8) as u8;
    env.svm.set_account(a.feed, bad_lot_feed).unwrap();
    let exec1_bad_lot = env.ix_execute_lp(&a, lp.pubkey(), lp.pubkey(), lp_quote, lp_shares, a.dep_escrow, 1, dummy_lot);
    assert_custom(
        send_signed(&mut env.svm, &lp, &[&lp], vec![exec1_bad_lot]),
        905,
    );
    env.svm.set_account(a.feed, good_feed_1).unwrap();

    // Self-execute by lp (tests collectExec20 resolveDup): non-bricking slippage refund + rent refund.
    let exec1_ix = env.ix_execute_lp(&a, lp.pubkey(), lp.pubkey(), lp_quote, lp_shares, a.dep_escrow, 1, dummy_lot);
    send_signed(&mut env.svm, &lp, &[&lp], vec![exec1_ix])
        .expect("non-bricking slippage refund must succeed");
    assert_eq!(token_balance(&env.svm, lp_quote), q_before_1);
    // 3 txs signed by lp (req1, exec1_bad_lot, exec1_ix) = 15_000 lamports.
    assert_eq!(env.svm.get_account(&lp.pubkey()).unwrap().lamports, lp_sol_1 - 15_000);
    assert!(env.svm.get_account(&req1).is_none() || env.svm.get_account(&req1).unwrap().lamports == 0);
    let _ = req1_rent;

    // Nonce 2: expiry cancel (> 1800 slots) succeeds permissionlessly and refunds principal + rent.
    let q_before_2 = token_balance(&env.svm, lp_quote);
    let req2_ix = env.ix_request_deposit(&a, lp.pubkey(), lp_quote, lp_shares, 25_000_000, 1, 2);
    send_signed(&mut env.svm, &lp, &[&lp], vec![req2_ix]).unwrap();
    let lp_sol_2 = env.svm.get_account(&lp.pubkey()).unwrap().lamports;
    let req2 = a.lp_request(lp.pubkey(), 2);
    let req2_rent = env.svm.get_account(&req2).unwrap().lamports;
    set_clock(&mut env.svm, BASE_SLOT + 210 + 1800, BASE_TIME + 900);
    let cancel2_ix = env.ix_cancel_lp(&a, keeper.pubkey(), lp.pubkey(), a.dep_escrow, lp_quote, quote_mint_id(), 2);
    send_signed(&mut env.svm, &keeper, &[&keeper], vec![cancel2_ix])
        .expect("expired CancelLpRequest should succeed permissionlessly");
    assert_eq!(token_balance(&env.svm, lp_quote), q_before_2);
    assert_eq!(env.svm.get_account(&lp.pubkey()).unwrap().lamports, lp_sol_2 + req2_rent);
    println!("[PASS] g0002_launch_forward_pricing_and_cancel");
}

// ============================================================================
// 4. Dynamic LP capacity scaling via RefreshCapacity (Core op 22)
// ============================================================================
#[test]
fn g0002_launch_refresh_capacity_dynamic() {
    let mut env = Env::new();
    let mint = [0x34u8; 32];
    let (a, _buyer, _bq, _bs, _) = env.open_fund_graduate(mint);
    let matcher_v1 = a.matcher_ver(1);
    let ix_refresh = |payer: Address| Instruction {
        program_id: launch_id(),
        data: vec![19],
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(a.curve, false),
            AccountMeta::new_readonly(a.market, false),
            AccountMeta::new(a.portfolio, false),
            AccountMeta::new_readonly(a.adapter, false),
            AccountMeta::new_readonly(a.feed, false),
            AccountMeta::new(matcher_v1, false),
            AccountMeta::new_readonly(core_id(), false),
            AccountMeta::new_readonly(matcher_id(), false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };

    // Immediately after graduation (< 10% delta) -> 936.
    let r_ix = ix_refresh(env.payer.pubkey());
    assert_custom(
        send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![r_ix]),
        936,
    );

    // Deposit +200 USDC (+40% equity > 10% delta) while pool is flat.
    let lp = Keypair::new();
    env.svm.airdrop(&lp.pubkey(), 10_000_000_000).unwrap();
    let lp_quote = create_quote_ata(&mut env.svm, lp.pubkey(), 300_000_000);
    let lp_shares = create_share_ata(&mut env.svm, a.shares_v0, lp.pubkey());
    let req_ix = env.ix_request_deposit(&a, lp.pubkey(), lp_quote, lp_shares, 200_000_000, 1, 0);
    send_signed(&mut env.svm, &lp, &[&lp], vec![req_ix]).unwrap();
    set_clock(&mut env.svm, BASE_SLOT + 10, BASE_TIME + 10);
    publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -9,
        BASE_SLOT + 10,
        BASE_TIME + 10,
        BASE_SLOT + 10,
        5,
        None,
    )
    .unwrap();
    let dummy_lot = a.lock_lot(lp.pubkey(), 0, 99);
    let exec_ix = env.ix_execute_lp(&a, env.payer.pubkey(), lp.pubkey(), lp_quote, lp_shares, a.dep_escrow, 0, dummy_lot);
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![exec_ix]).unwrap();

    // Future postedSlot > slot rejected by RefreshCapacity with 906 (L-4).
    let good_feed_rc = env.svm.get_account(&a.feed).unwrap();
    let mut future_feed = good_feed_rc.clone();
    put_u64(&mut future_feed.data, 125, BASE_SLOT + 999);
    env.svm.set_account(a.feed, future_feed).unwrap();
    let r_ix_future = ix_refresh(env.payer.pubkey());
    assert_custom(
        send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![r_ix_future]),
        906,
    );
    env.svm.set_account(a.feed, good_feed_rc).unwrap();

    // RefreshCapacity creates matcherCtx v1 and rebinds portfolio via Core op 22.
    let inv_v0 = u64_at(&env.svm.get_account(&a.matcher_v0).unwrap().data, 384 + 8);
    let r_ix2 = ix_refresh(env.payer.pubkey());
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![r_ix2])
        .expect("RefreshCapacity should succeed after >10% equity growth");
    let curve = env.svm.get_account(&a.curve).unwrap().data;
    assert_eq!(u32_at(&curve, 408), 1);
    assert_eq!(&curve[256..288], matcher_v1.as_ref());
    let pfl = env.svm.get_account(&a.portfolio).unwrap().data;
    assert_eq!(&pfl[112..144], matcher_v1.as_ref());
    let inv_v1 = u64_at(&env.svm.get_account(&matcher_v1).unwrap().data, 384 + 8);
    assert!(inv_v1 > inv_v0, "expected inv_v1 ({inv_v1}) > inv_v0 ({inv_v0})");
    println!("[PASS] g0002_launch_refresh_capacity_dynamic (inv {inv_v0} -> {inv_v1})");
}

// ============================================================================
// 5. Positioned SettleLocked (8-acc withdraw) & CollectLocked rent refund
// ============================================================================
#[test]
fn g0002_launch_positioned_settle_locked_and_collect_rent() {
    let mut env = Env::new();
    let mint = [0x35u8; 32];
    let (a, buyer, buyer_quote, buyer_shares, _) = env.open_fund_graduate(mint);

    // Create taker portfolio and trade against LP matcher so LP holds an open position.
    let taker = Keypair::new();
    env.svm.airdrop(&taker.pubkey(), 10_000_000_000).unwrap();
    let taker_quote = create_quote_ata(&mut env.svm, taker.pubkey(), 200_000_000);
    let taker_pfl = Keypair::new();
    put_account(&mut env.svm, taker_pfl.pubkey(), core_id(), vec![0u8; 976]);
    // Advance 1 slot past graduation so Core adapter crank does not hit oracleSameSlot (126).
    set_clock(&mut env.svm, BASE_SLOT + 1, BASE_TIME + 1);
    let crank_ix = env.ix_crank_adapter(&a);
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer, &taker],
        vec![
            ix_init_portfolio(core_id(), dex_id(), taker_pfl.pubkey(), taker.pubkey()),
            ix_deposit_collateral(
                core_id(),
                dex_id(),
                taker_pfl.pubkey(),
                taker.pubkey(),
                taker_quote,
                quote_mint_id(),
                env.vault,
                TOKEN_PROGRAM_ID,
                100_000_000,
            ),
            crank_ix,
            ix_trade_with_matcher(
                core_id(),
                dex_id(),
                a.market,
                taker_pfl.pubkey(),
                taker.pubkey(),
                a.portfolio,
                matcher_id(),
                a.matcher_v0,
                Some(a.feed),
                0,
                true,
                555_555, // maxFillQty at 500 USDC target & $10/lot ($5.55 notional)
                11_000_000,
            ),
        ],
    )
    .expect("taker trade against Launch LP should succeed");

    // AssertPosition (op 17): LP is short (side = 2), basis = 555_555.
    let mut ap = Vec::with_capacity(10);
    ap.push(17);
    ap.push(2);
    ap.extend_from_slice(&555_555u64.to_le_bytes());
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: ap,
            accounts: vec![
                AccountMeta::new_readonly(a.portfolio, false),
                AccountMeta::new_readonly(a.market, false),
            ],
        }],
    )
    .expect("AssertPosition should match LP short 1 lot");

    // RefreshCapacity refused while positioned -> 900.
    assert_custom(
        send_signed(
            &mut env.svm,
            &env.payer,
            &[&env.payer],
            vec![Instruction {
                program_id: launch_id(),
                data: vec![19],
                accounts: vec![
                    AccountMeta::new(env.payer.pubkey(), true),
                    AccountMeta::new(a.curve, false),
                    AccountMeta::new_readonly(a.market, false),
                    AccountMeta::new(a.portfolio, false),
                    AccountMeta::new_readonly(a.adapter, false),
                    AccountMeta::new_readonly(a.feed, false),
                    AccountMeta::new(a.matcher_ver(1), false),
                    AccountMeta::new_readonly(core_id(), false),
                    AccountMeta::new_readonly(matcher_id(), false),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
            }],
        ),
        900,
    );

    // RequestRedeem of 99% of buyer's shares -> creates a lockLot because of the 5x I reserve.
    let total_shares = token_balance(&env.svm, buyer_shares);
    let redeem_amt = total_shares - total_shares / 100;
    let rr_ix = env.ix_request_redeem(&a, buyer.pubkey(), buyer_shares, buyer_quote, redeem_amt, 0, 1, 0, 0);
    send_signed(&mut env.svm, &buyer, &[&buyer], vec![rr_ix])
        .expect("RequestRedeem should succeed");

    // Advance slot and publish strictly newer FEED round + crank adapter.
    set_clock(&mut env.svm, BASE_SLOT + 10, BASE_TIME + 10);
    publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -9,
        BASE_SLOT + 10,
        BASE_TIME + 10,
        BASE_SLOT + 10,
        6,
        None,
    )
    .unwrap();
    let lot_pda = a.lock_lot(buyer.pubkey(), 0, 0);
    // Refresh LP leg and crank adapter in same slot as ExecuteLpRequest.
    // M-1: verify permissionless keeper loses ONLY the 5,000-lamport tx fee (0 lockLot rent drain!).
    let keeper_sol_before = env.svm.get_account(&env.payer.pubkey()).unwrap().lamports;
    let buyer_sol_pre_exec = env.svm.get_account(&buyer.pubkey()).unwrap().lamports;
    let req_rr = a.lp_request(buyer.pubkey(), 0);
    let req_rr_rent = env.svm.get_account(&req_rr).unwrap().lamports;
    let crank_ix2 = env.ix_crank_adapter(&a);
    let exec_rr_ix = env.ix_execute_lp(
        &a,
        env.payer.pubkey(),
        buyer.pubkey(),
        buyer_quote,
        buyer_shares,
        a.share_escrow,
        0,
        lot_pda,
    );
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![
            crank_ix2,
            ix_refresh_leg(core_id(), dex_id(), a.market, a.portfolio, false),
            exec_rr_ix,
        ],
    )
    .expect("positioned ExecuteLpRequest redeem should succeed");
    let locked = u64_at(&env.svm.get_account(&a.curve).unwrap().data, 392);
    assert!(locked > 0, "expected non-zero lockedShares while positioned");
    let lot_rent = env.svm.get_account(&lot_pda).unwrap().lamports;
    assert_eq!(
        env.svm.get_account(&env.payer.pubkey()).unwrap().lamports,
        keeper_sol_before - 5_000,
        "keeper must not lose lockLot rent (M-1)"
    );
    assert_eq!(
        env.svm.get_account(&buyer.pubkey()).unwrap().lamports,
        buyer_sol_pre_exec + (req_rr_rent - lot_rent),
        "buyer receives surplus lpReq rent immediately"
    );

    // SettleLocked refused when pay > q (5x I reserve protected) -> 929!
    let ep_end = a.epoch_end(0);
    let vault_addr = env.vault;
    let make_sl_ix = |payer: Address| {
        let mut sl_accs = vec![AccountMeta::new(payer, true)];
        sl_accs.extend(a.pool_metas(vault_addr, a.shares_v0));
        sl_accs.extend([
            AccountMeta::new(a.release, false),
            AccountMeta::new(ep_end, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ]);
        Instruction {
            program_id: launch_id(),
            data: vec![13],
            accounts: sl_accs,
        }
    };
    let sl_ix_blocked = make_sl_ix(env.payer.pubkey());
    assert_custom(
        send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![sl_ix_blocked]),
        929,
    );

    // A new LP deposits 100 USDC while LP STILL holds the open short position, raising q >= pay.
    let lp2 = Keypair::new();
    env.svm.airdrop(&lp2.pubkey(), 10_000_000_000).unwrap();
    let lp2_quote = create_quote_ata(&mut env.svm, lp2.pubkey(), 200_000_000);
    let lp2_shares = create_share_ata(&mut env.svm, a.shares_v0, lp2.pubkey());
    let lp2_req = env.ix_request_deposit(&a, lp2.pubkey(), lp2_quote, lp2_shares, 100_000_000, 1, 0);
    send_signed(&mut env.svm, &lp2, &[&lp2], vec![lp2_req]).unwrap();
    set_clock(&mut env.svm, BASE_SLOT + 11, BASE_TIME + 11);
    publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -9,
        BASE_SLOT + 11,
        BASE_TIME + 11,
        BASE_SLOT + 11,
        8,
        None,
    )
    .unwrap();
    let lp2_dummy = a.lock_lot(lp2.pubkey(), 0, 99);
    let lp2_exec = env.ix_execute_lp(&a, env.payer.pubkey(), lp2.pubkey(), lp2_quote, lp2_shares, a.dep_escrow, 0, lp2_dummy);
    let crank_ix3 = env.ix_crank_adapter(&a);
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![
            crank_ix3,
            ix_refresh_leg(core_id(), dex_id(), a.market, a.portfolio, false),
            lp2_exec,
        ],
    )
    .expect("lp2 deposit while positioned should succeed");

    // SettleLocked now succeeds WHILE LP IS STILL POSITIONED (8-account Core withdraw)!
    let sl_ix_ok = make_sl_ix(env.payer.pubkey());
    send_signed(&mut env.svm, &env.payer, &[&env.payer], vec![sl_ix_ok])
        .expect("SettleLocked while positioned should succeed");
    assert_eq!(u64_at(&env.svm.get_account(&a.curve).unwrap().data, 392), 0);

    // CollectLocked refuses curve-owned dest (935).
    let curve_owned_dest = create_quote_ata(&mut env.svm, a.curve, 0);
    let ix_collect = |dest: Address| Instruction {
        program_id: launch_id(),
        data: vec![14],
        accounts: vec![
            AccountMeta::new(buyer.pubkey(), true),
            AccountMeta::new_readonly(a.curve, false),
            AccountMeta::new(lot_pda, false),
            AccountMeta::new_readonly(ep_end, false),
            AccountMeta::new(a.release, false),
            AccountMeta::new(dest, false),
            AccountMeta::new_readonly(quote_mint_id(), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    };
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![ix_collect(curve_owned_dest)]),
        935,
    );

    // CollectLocked pays exact due, closes lockLot, and refunds 100% rent to holder.
    let buyer_sol_before = env.svm.get_account(&buyer.pubkey()).unwrap().lamports;
    let buyer_q_before = token_balance(&env.svm, buyer_quote);
    send_signed(&mut env.svm, &buyer, &[&buyer], vec![ix_collect(buyer_quote)])
        .expect("CollectLocked should succeed");
    assert!(token_balance(&env.svm, buyer_quote) > buyer_q_before);
    assert!(env.svm.get_account(&lot_pda).is_none() || env.svm.get_account(&lot_pda).unwrap().lamports == 0);
    assert_eq!(
        env.svm.get_account(&buyer.pubkey()).unwrap().lamports,
        buyer_sol_before + lot_rent - 5_000
    );
    println!("[PASS] g0002_launch_positioned_settle_locked_and_collect_rent");
}

// ============================================================================
// 6. Resolved market: RedeemResolved, SettleFees, frozen RecoverOrphan, ClearActiveMarket, Relaunch
// ============================================================================
#[test]
fn g0002_launch_resolved_fees_frozen_orphan_clear_relaunch() {
    let mut env = Env::new();
    let mint = [0x36u8; 32];
    let (a, buyer, buyer_quote, buyer_shares, _) = env.open_fund_graduate(mint);

    // Advance past MARKET_MAX_STALENESS_SLOTS (9000) so Core permits StartWindDown (H-2).
    set_clock(&mut env.svm, BASE_SLOT + 9_001, BASE_TIME + 3_600);
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![
            ix_start_wind_down(core_id(), a.market, env.payer.pubkey()),
            ix_resolve_market(core_id(), dex_id(), a.market),
        ],
    )
    .expect("wind-down + resolve should succeed");
    assert_eq!(env.svm.get_account(&a.market).unwrap().data[4], 2);

    // RequestRedeem on resolved market is refused with 900 (I-3).
    let rr_resolved = env.ix_request_redeem(&a, buyer.pubkey(), buyer_shares, buyer_quote, 1_000, 0, 1, 0, 0);
    assert_custom(
        send_signed(&mut env.svm, &buyer, &[&buyer], vec![rr_resolved]),
        900,
    );

    // Seed accrued fees on the market (above bufferSeed = 4_000_000) to verify order-independent split.
    let mut mkt_acc = env.svm.get_account(&a.market).unwrap();
    let extra_fee = 10_000_000u64;
    let total_accrued = BUFFER_SEED_TEST + extra_fee;
    put_u64(&mut mkt_acc.data, 304, total_accrued);
    // Keep Core's 5-bucket DEX accounting consistent (vaultBalance @ 88, totalRewards @ 120).
    let mut vault_acc = env.svm.get_account(&env.vault).unwrap();
    let vault_bal = u64_at(&vault_acc.data, 64);
    put_u64(&mut vault_acc.data, 64, vault_bal + extra_fee);
    let mut dex_acc = env.svm.get_account(&dex_id()).unwrap();
    let dv = u64_at(&dex_acc.data, 88);
    let dr = u64_at(&dex_acc.data, 120);
    put_u64(&mut dex_acc.data, 88, dv + extra_fee);
    put_u64(&mut dex_acc.data, 120, dr + extra_fee);
    env.svm.set_account(a.market, mkt_acc).unwrap();
    env.svm.set_account(env.vault, vault_acc).unwrap();
    env.svm.set_account(dex_id(), dex_acc).unwrap();

    // SettleFees (op 9) on resolved market splits only (accrued - bufferSeed) 80/20.
    let mut sf_accs = vec![
        AccountMeta::new(a.curve, false),
        AccountMeta::new(a.market, false),
        AccountMeta::new(a.portfolio, false),
        AccountMeta::new_readonly(a.reward, false),
        AccountMeta::new(a.fee_escrow, false),
        AccountMeta::new(dex_id(), false),
        AccountMeta::new(env.vault, false),
        AccountMeta::new_readonly(quote_mint_id(), false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        AccountMeta::new_readonly(core_id(), false),
    ];
    let pfl_before = u64_at(&env.svm.get_account(&a.portfolio).unwrap().data, 88);
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: vec![9],
            accounts: sf_accs.clone(),
        }],
    )
    .expect("SettleFees on resolved market should succeed");
    let pfl_after = u64_at(&env.svm.get_account(&a.portfolio).unwrap().data, 88);
    let lp_gain = pfl_after - pfl_before;
    assert_eq!(lp_gain, extra_fee * 80 / 100);
    let treasury_accrued = u64_at(&env.svm.get_account(&a.curve).unwrap().data, 424);
    assert_eq!(treasury_accrued, total_accrued - lp_gain);
    // M-5: curve.bufferSeed must be 0 after first resolved claim so a second SettleFees never double-deducts it!
    assert_eq!(u64_at(&env.svm.get_account(&a.curve).unwrap().data, 376), 0);
    let extra_fee_2 = 5_000_000u64;
    let mut mkt_acc2 = env.svm.get_account(&a.market).unwrap();
    put_u64(&mut mkt_acc2.data, 304, extra_fee_2);
    let mut vault_acc_sf2 = env.svm.get_account(&env.vault).unwrap();
    let vbal_sf2 = u64_at(&vault_acc_sf2.data, 64);
    put_u64(&mut vault_acc_sf2.data, 64, vbal_sf2 + extra_fee_2);
    let mut dex_acc_sf2 = env.svm.get_account(&dex_id()).unwrap();
    let dv2 = u64_at(&dex_acc_sf2.data, 88);
    let dr2 = u64_at(&dex_acc_sf2.data, 120);
    put_u64(&mut dex_acc_sf2.data, 88, dv2 + extra_fee_2);
    put_u64(&mut dex_acc_sf2.data, 120, dr2 + extra_fee_2);
    env.svm.set_account(a.market, mkt_acc2).unwrap();
    env.svm.set_account(env.vault, vault_acc_sf2).unwrap();
    env.svm.set_account(dex_id(), dex_acc_sf2).unwrap();
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: vec![9],
            accounts: sf_accs.clone(),
        }],
    )
    .expect("second resolved SettleFees should succeed");
    let pfl_after_2 = u64_at(&env.svm.get_account(&a.portfolio).unwrap().data, 88);
    assert_eq!(pfl_after_2 - pfl_after, extra_fee_2 * 80 / 100, "bufferSeed must not double-deduct (M-5)");
    let _ = sf_accs.pop();

    // RedeemResolved (op 7) burns ALL shares immediately (no request/lock queue).
    let all_shares = token_balance(&env.svm, buyer_shares);
    let mut rd = Vec::with_capacity(22);
    rd.push(7);
    rd.extend_from_slice(&all_shares.to_le_bytes());
    rd.extend_from_slice(&0u64.to_le_bytes());
    rd.push(1); // accept zero/dust
    rd.extend_from_slice(&0u32.to_le_bytes());
    let mut rd_accs = vec![AccountMeta::new(buyer.pubkey(), true)];
    rd_accs.extend(a.pool_metas(env.vault, a.shares_v0));
    rd_accs.extend([
        AccountMeta::new(buyer_shares, false),
        AccountMeta::new(a.lock_lot(buyer.pubkey(), 0, 0), false),
        AccountMeta::new(buyer_quote, false),
        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
    ]);
    send_signed(
        &mut env.svm,
        &buyer,
        &[&buyer],
        vec![Instruction {
            program_id: launch_id(),
            data: rd,
            accounts: rd_accs,
        }],
    )
    .expect("RedeemResolved should succeed immediately");
    assert_eq!(mint_supply(&env.svm, a.shares_v0), 0);

    // Leave orphan capital in portfolio and freeze treasury SPL account (state = 2).
    let orphan = 12_345u64;
    let mut pfl_acc = env.svm.get_account(&a.portfolio).unwrap();
    let pfl_cap = u64_at(&pfl_acc.data, 88);
    put_u64(&mut pfl_acc.data, 88, pfl_cap + orphan);
    let mut vault_acc2 = env.svm.get_account(&env.vault).unwrap();
    let vault_bal2 = u64_at(&vault_acc2.data, 64);
    put_u64(&mut vault_acc2.data, 64, vault_bal2 + orphan);
    let mut dex_acc_o = env.svm.get_account(&dex_id()).unwrap();
    let dvo = u64_at(&dex_acc_o.data, 88);
    let dco = u64_at(&dex_acc_o.data, 96);
    put_u64(&mut dex_acc_o.data, 88, dvo + orphan);
    put_u64(&mut dex_acc_o.data, 96, dco + orphan);
    env.svm.set_account(a.portfolio, pfl_acc).unwrap();
    env.svm.set_account(env.vault, vault_acc2).unwrap();
    env.svm.set_account(dex_id(), dex_acc_o).unwrap();
    let mut tr_acc = env.svm.get_account(&env.treasury_ata).unwrap();
    tr_acc.data[108] = 2; // Frozen!
    env.svm.set_account(env.treasury_ata, tr_acc).unwrap();

    let fee_before_orph = token_balance(&env.svm, a.fee_escrow);
    let mut orph_accs = a.pool_metas(env.vault, a.shares_v0);
    orph_accs.push(AccountMeta::new(env.treasury_ata, false));
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: vec![15],
            accounts: orph_accs,
        }],
    )
    .expect("RecoverOrphan with frozen treasury must succeed into feeEscrow");
    assert_eq!(token_balance(&env.svm, a.fee_escrow), fee_before_orph + orphan);
    assert_eq!(u64_at(&env.svm.get_account(&a.curve).unwrap().data, 432), orphan);

    // Unfreeze treasury and Sweep -> clears both treasuryAccrued and orphanEscrowed (L-1).
    let mut tr_acc_unfrozen = env.svm.get_account(&env.treasury_ata).unwrap();
    tr_acc_unfrozen.data[108] = 1;
    env.svm.set_account(env.treasury_ata, tr_acc_unfrozen).unwrap();
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: vec![10],
            accounts: vec![
                AccountMeta::new(a.curve, false),
                AccountMeta::new(a.fee_escrow, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new(env.treasury_ata, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
        }],
    )
    .expect("Sweep after unfreeze should succeed");
    let c_swept = env.svm.get_account(&a.curve).unwrap().data;
    assert_eq!(u64_at(&c_swept, 424), 0, "treasuryAccrued cleared");
    assert_eq!(u64_at(&c_swept, 432), 0, "orphanEscrowed cleared (L-1)");

    // ClearActiveMarket (op 20) unlocks FEED lotExp change and Relaunch (op 8).
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: vec![20],
            accounts: vec![
                AccountMeta::new(a.mint_state, false),
                AccountMeta::new_readonly(a.curve, false),
                AccountMeta::new_readonly(a.market, false),
            ],
        }],
    )
    .expect("ClearActiveMarket should succeed");
    assert_eq!(env.svm.get_account(&a.mint_state).unwrap().data[48], 0);

    // FEED now accepts a lotExp change (-9 -> -6).
    set_clock(&mut env.svm, BASE_SLOT + 9_050, BASE_TIME + 3_650);
    publish_feed_round(
        &mut env.svm,
        &env.payer,
        mint,
        INITIAL_PRICE,
        DEPTH_HALF,
        -6,
        BASE_SLOT + 9_050,
        BASE_TIME + 3_650,
        BASE_SLOT + 9_050,
        7,
        Some(a.mint_state),
    )
    .expect("FEED lotExp change should succeed after ClearActiveMarket");

    // Relaunch (op 8) opens epoch 1 curve for the same mint.
    let a1 = CurveAddrs::new(mint, 1);
    let mut rel_data = Vec::with_capacity(34);
    rel_data.push(8);
    rel_data.extend_from_slice(&mint);
    rel_data.push(0);
    send_signed(
        &mut env.svm,
        &env.payer,
        &[&env.payer],
        vec![Instruction {
            program_id: launch_id(),
            data: rel_data,
            accounts: vec![
                AccountMeta::new(env.payer.pubkey(), true),
                AccountMeta::new(a1.mint_state, false),
                AccountMeta::new(a1.curve, false),
                AccountMeta::new(a1.shares_v0, false),
                AccountMeta::new(a1.escrow, false),
                AccountMeta::new(a1.fee_escrow, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(env.vault, false),
                AccountMeta::new_readonly(a.curve, false),
                AccountMeta::new_readonly(a.market, false),
            ],
        }],
    )
    .expect("Relaunch epoch 1 should succeed");
    assert_eq!(u16_at(&env.svm.get_account(&a1.curve).unwrap().data, 12), 1);
    println!("[PASS] g0002_launch_resolved_fees_frozen_orphan_clear_relaunch");
}
