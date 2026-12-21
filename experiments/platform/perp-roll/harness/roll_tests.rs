// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Perp roll experiment: execute a complete perp roll (close on market A, move USDC, reopen on market B) as ONE
// v0 transaction with address lookup tables and one wallet signature, using the unchanged
// Generation 2 ELFs (Launch v2 draft, FEED v2 draft, Core, OracleAdapter, OracleAmmMatcher).
//
// Two independently addressed markets for the same mint: the same Launch v2 ELF is loaded at two
// program IDs (A = the draft identity, B = a second address). Each graduates its own curve into its
// own Core market, adapter, LP portfolio and matcher context. Both share the Core program, DEX,
// vault and FEED account (Launch v2 bakes the Core and DEX identities, see RESULT.md).
//
// Fixture code (feed publishing, seeding, curve PDAs) is adapted from
// generations/g0002/sources/launch/launch_tests.rs.
use super::*;
use sha2::{Digest, Sha256};
use solana_account::ReadableAccount;
use solana_message::compiled_instruction::CompiledInstruction;
use solana_message::v0;
use solana_message::{AddressLookupTableAccount, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;
use std::fmt::Write as _;

include!("perpup_launch_terms.rs");
include!("perpup_feed_terms.rs");

const ED25519_PROGRAM: Address = Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
const INSTRUCTIONS_SYSVAR: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const ALT_PROGRAM: Address = Address::from_str_const("AddressLookupTab1e1111111111111111111111111");
const FEED_DOMAIN: &[u8; 16] = b"PERPUP_FEED_OBS3";
const INITIAL_PRICE: u64 = 10_000_000;
const DEPTH_HALF: u64 = 15_000_000_000;
const BASE_SLOT: u64 = 1_000;
const BASE_TIME: i64 = 1_760_000_000;
const LAUNCH_TREASURY_ATA: [u8; 32] = [0x7a; 32];
const MINT: [u8; 32] = [0x51; 32];
const PFL_LEN: u64 = 976;
const MAX_TX_BYTES: usize = 1232;
const CU_LIMIT: u32 = 200_000;
const CU_PRICE_MICROLAMPORTS: u64 = 1_000;
const SLIPPAGE_BPS: u64 = 100;
const TRADER_DEPOSIT: u64 = 20_000_000;

fn launch_a_id() -> Address { Address::new_from_array(FEED_LAUNCH_PROGRAM) }
fn launch_b_id() -> Address {
    let h: [u8; 32] = Sha256::digest(b"perp-roll second Generation 2 Launch address").into();
    Address::new_from_array(h)
}
fn feed_id() -> Address { Address::new_from_array(LAUNCH_FEED_PROGRAM) }
fn core_id() -> Address { Address::new_from_array(LAUNCH_CORE_PROGRAM) }
fn adapter_id() -> Address { Address::new_from_array(LAUNCH_ADAPTER_PROGRAM) }
fn matcher_id() -> Address { Address::new_from_array(LAUNCH_MATCHER_PROGRAM) }
fn dex_id() -> Address { Address::new_from_array(LAUNCH_DEX) }
fn quote_mint_id() -> Address { Address::new_from_array(LAUNCH_QUOTE_MINT) }
fn treasury_owner_id() -> Address { Address::new_from_array(LAUNCH_TREASURY_OWNER) }
fn named(tag: &str) -> Address {
    let h: [u8; 32] = Sha256::digest(format!("perp-roll synthetic {tag}").as_bytes()).into();
    Address::new_from_array(h)
}

fn publisher_kp() -> Keypair {
    let seed: [u8; 32] = Sha256::digest(b"perpup g0002 test fixture: publisher").into();
    let kp = Keypair::new_from_array(seed);
    assert_eq!(kp.pubkey().to_bytes(), FEED_PUBLISHER);
    kp
}

fn u64_at(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
fn put_u64(d: &mut [u8], o: usize, v: u64) { d[o..o + 8].copy_from_slice(&v.to_le_bytes()); }
fn put_key(d: &mut [u8], o: usize, k: Address) { d[o..o + 32].copy_from_slice(k.as_ref()); }

fn acc_data(svm: &LiteSVM, a: &Address) -> Vec<u8> { svm.get_account(a).map(|x| x.data).unwrap_or_default() }
fn token_balance(svm: &LiteSVM, a: Address) -> u64 { u64_at(&acc_data(svm, &a), 64) }
fn lamports(svm: &LiteSVM, a: &Address) -> u64 { svm.get_account(a).map(|x| x.lamports).unwrap_or(0) }

fn set_clock(svm: &mut LiteSVM, slot: u64, ts: i64) {
    let mut clock = Clock::default();
    clock.slot = slot;
    clock.unix_timestamp = ts;
    svm.set_sysvar(&clock);
}
fn now_slot(svm: &LiteSVM) -> u64 { svm.get_sysvar::<Clock>().slot }

fn send_legacy(svm: &mut LiteSVM, payer: &Keypair, signers: &[&Keypair], ixs: Vec<Instruction>) -> Result<u64, String> {
    svm.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(&ixs, Some(&payer.pubkey()), signers, svm.latest_blockhash());
    svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| format!("{:?}", e.err))
}

fn put_account(svm: &mut LiteSVM, key: Address, owner: Address, data: Vec<u8>) {
    let lamports = svm.minimum_balance_for_rent_exemption(data.len());
    svm.set_account(key, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}
fn seed_mint(svm: &mut LiteSVM, mint: Address, authority: Address, supply: u64) {
    let mut d = vec![0u8; 82];
    d[0] = 1;
    put_key(&mut d, 4, authority);
    put_u64(&mut d, 36, supply);
    d[44] = 6;
    d[45] = 1;
    put_account(svm, mint, TOKEN_PROGRAM_ID, d);
}
fn seed_token(svm: &mut LiteSVM, acc: Address, mint: Address, owner: Address, amount: u64) {
    let mut d = vec![0u8; 165];
    put_key(&mut d, 0, mint);
    put_key(&mut d, 32, owner);
    put_u64(&mut d, 64, amount);
    d[108] = 1;
    put_account(svm, acc, TOKEN_PROGRAM_ID, d);
}

// ---------------------------------------------------------------------------------------------
// FEED v2 rounds with real Ed25519 checks (fixture publisher key derived as in launch_tests.rs)
// ---------------------------------------------------------------------------------------------
fn obs_message(mint: [u8; 32], pool: [u8; 32], peer: [u8; 32], venue: u16, peer_venue: u16, price: u64,
               depth: u64, slot: u64, time: i64, digest: [u8; 24]) -> Vec<u8> {
    let mut m = Vec::with_capacity(256);
    m.extend_from_slice(FEED_DOMAIN);
    m.extend_from_slice(&FEED_GENESIS);
    m.extend_from_slice(feed_id().as_ref());
    m.extend_from_slice(&mint);
    m.extend_from_slice(&pool);
    m.extend_from_slice(&peer);
    m.extend_from_slice(&venue.to_le_bytes());
    m.extend_from_slice(&peer_venue.to_le_bytes());
    m.extend_from_slice(&[6u8, 6u8, (-9i8) as u8, 0u8]);
    for v in [price, price / feed_conf_divisor(), depth, slot, time as u64, slot] {
        m.extend_from_slice(&v.to_le_bytes());
    }
    m.extend_from_slice(&digest);
    assert_eq!(m.len(), 256);
    m
}
// FEED confidence = price / divisor. Generation 2 launch_tests.rs uses 100 (1%); the OracleAmm
// matcher widens its quote by confidence x confMultBps, so 1% confidence alone moves each fill
// about 2%. Default here: 2000 (5 bps). Override with PERP_ROLL_FEED_CONF_DIVISOR.
fn feed_conf_divisor() -> u64 {
    std::env::var("PERP_ROLL_FEED_CONF_DIVISOR").ok().and_then(|v| v.parse().ok()).unwrap_or(2000)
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
    Instruction { program_id: ED25519_PROGRAM, accounts: vec![], data }
}
fn feed_pda(mint: [u8; 32]) -> Address { Address::find_program_address(&[b"mfed", &mint], &feed_id()).0 }

fn publish_feed(env: &mut Env, price: u64) -> Result<(), String> {
    env.digest += 1;
    let slot = now_slot(&env.svm);
    let time = BASE_TIME + (slot - BASE_SLOT) as i64;
    let h = Sha256::digest([env.digest]);
    let mut digest = [0u8; 24];
    digest.copy_from_slice(&h[..24]);
    let (pa, pb) = ([0x21u8; 32], [0x22u8; 32]);
    let rec = |venue: u16, pool: [u8; 32]| {
        let v = venue.to_le_bytes();
        Address::find_program_address(&[&[b'e', b'v', v[0], v[1]], &MINT, &pool], &feed_id()).0
    };
    let obs_ix = |r: Address, payer: Address| Instruction {
        program_id: feed_id(),
        data: vec![0],
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(r, false),
            AccountMeta::new_readonly(INSTRUCTIONS_SYSVAR, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };
    let pk = publisher_kp();
    let payer = env.keeper.pubkey();
    let ma = obs_message(MINT, pa, pb, 1, 3, price, DEPTH_HALF, slot, time, digest);
    let mb = obs_message(MINT, pb, pa, 3, 1, price, DEPTH_HALF, slot, time, digest);
    let ixs = vec![ed25519_ix(&pk, &ma), obs_ix(rec(1, pa), payer), ed25519_ix(&pk, &mb), obs_ix(rec(3, pb), payer)];
    let kp = env.keeper.insecure_clone();
    send_legacy(&mut env.svm, &kp, &[&kp], ixs)?;
    let agg = Instruction {
        program_id: feed_id(),
        data: vec![1],
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(feed_pda(MINT), false),
            AccountMeta::new_readonly(rec(1, pa), false),
            AccountMeta::new_readonly(rec(3, pb), false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };
    send_legacy(&mut env.svm, &kp, &[&kp], vec![agg])?;
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// One Generation 2 market (curve + graduated Core market) under a given Launch program ID
// ---------------------------------------------------------------------------------------------
#[derive(Clone)]
struct Mkt {
    name: &'static str,
    prog: Address,
    mint_state: Address,
    curve: Address,
    shares_v0: Address,
    escrow: Address,
    fee_escrow: Address,
    market: Address,
    adapter: Address,
    oracle: Address,
    portfolio: Address,
    matcher: Address,
    release: Address,
    reward: Address,
    dep_escrow: Address,
    share_escrow: Address,
    feed: Address,
}

impl Mkt {
    fn new(name: &'static str, prog: Address) -> Self {
        let mint = MINT;
        let mint_state = Address::find_program_address(&[b"mnts", &mint], &prog).0;
        let curve = Address::find_program_address(&[b"curv", &mint, &0u16.to_le_bytes()], &prog).0;
        let shares_v0 = Address::find_program_address(&[b"shar", curve.as_ref(), &0u16.to_le_bytes()], &prog).0;
        let pda = |tag: &[u8]| Address::find_program_address(&[tag, curve.as_ref()], &prog).0;
        let adapter = pda(b"adpt");
        Self {
            name,
            prog,
            mint_state,
            curve,
            shares_v0,
            escrow: pda(b"escr"),
            fee_escrow: pda(b"fesc"),
            market: pda(b"mrkt"),
            adapter,
            oracle: Address::find_program_address(&[b"orac", adapter.as_ref()], &adapter_id()).0,
            portfolio: pda(b"pfl_"),
            matcher: Address::find_program_address(&[b"mctx", curve.as_ref(), &0u32.to_le_bytes()], &prog).0,
            release: pda(b"resc"),
            reward: pda(b"rwrd"),
            dep_escrow: pda(b"desc"),
            share_escrow: pda(b"sesc"),
            feed: feed_pda(mint),
        }
    }
    fn matcher_ver(&self, v: u32) -> Address {
        Address::find_program_address(&[b"mctx", self.curve.as_ref(), &v.to_le_bytes()], &self.prog).0
    }
    fn lp_request(&self, user: Address, nonce: u32) -> Address {
        Address::find_program_address(&[b"lprq", self.curve.as_ref(), user.as_ref(), &nonce.to_le_bytes()], &self.prog).0
    }
    fn lock_lot(&self, holder: Address, epoch: u64, lot: u32) -> Address {
        Address::find_program_address(
            &[b"lot_", self.curve.as_ref(), holder.as_ref(), &epoch.to_le_bytes(), &lot.to_le_bytes()],
            &self.prog,
        )
        .0
    }
    fn ix_crank(&self) -> Instruction {
        Instruction {
            program_id: adapter_id(),
            data: vec![1],
            accounts: vec![
                AccountMeta::new_readonly(self.adapter, false),
                AccountMeta::new(self.market, false),
                AccountMeta::new_readonly(self.feed, false),
                AccountMeta::new_readonly(self.oracle, false),
                AccountMeta::new_readonly(core_id(), false),
            ],
        }
    }
    fn ix_refresh(&self, pfl: Address) -> Instruction {
        Instruction {
            program_id: core_id(),
            data: vec![10, 0],
            accounts: vec![
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(self.market, false),
                AccountMeta::new(pfl, false),
            ],
        }
    }
    fn ix_assert(&self, pfl: Address, side: u8, basis: u64) -> Instruction {
        let mut data = vec![17, side];
        data.extend_from_slice(&basis.to_le_bytes());
        Instruction {
            program_id: self.prog,
            data,
            accounts: vec![AccountMeta::new_readonly(pfl, false), AccountMeta::new_readonly(self.market, false)],
        }
    }
    // Same account order and data as the web builder coreTradeIx (trade-entry.jsx).
    fn ix_trade(&self, trader: Address, owner: Address, mode: u8, side: u8, qty: u64, limit: u64) -> Instruction {
        let mut data = vec![23u8, 1, mode, if side == 1 { 1 } else { 0 }];
        data.extend_from_slice(&qty.to_le_bytes());
        data.extend_from_slice(&limit.to_le_bytes());
        Instruction {
            program_id: core_id(),
            data,
            accounts: vec![
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(trader, false),
                AccountMeta::new_readonly(owner, true),
                AccountMeta::new(self.portfolio, false),
                AccountMeta::new_readonly(matcher_id(), false),
                AccountMeta::new(self.matcher, false),
                AccountMeta::new(self.market, false),
                AccountMeta::new_readonly(self.feed, false),
            ],
        }
    }
}

fn ix_vault(op: u8, pfl: Address, owner: Address, tok: Address, vault: Address, amount: u64) -> Instruction {
    let mut data = vec![op];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: core_id(),
        data,
        accounts: vec![
            AccountMeta::new(dex_id(), false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(tok, false),
            AccountMeta::new_readonly(quote_mint_id(), false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    }
}
fn ix_init_pfl(pfl: Address, owner: Address) -> Instruction {
    Instruction {
        program_id: core_id(),
        data: vec![5],
        accounts: vec![
            AccountMeta::new(dex_id(), false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
        ],
    }
}
// SystemInstruction::CreateAccountWithSeed (index 3), base == from, so no second signer
// (same shape as SystemProgram.createAccountWithSeed in trade-entry.jsx).
fn ix_create_with_seed(from: Address, new: Address, seed: &str, lamports: u64, space: u64, owner: Address) -> Instruction {
    let mut data = Vec::with_capacity(124);
    data.extend_from_slice(&3u32.to_le_bytes());
    data.extend_from_slice(from.as_ref());
    data.extend_from_slice(&(seed.len() as u64).to_le_bytes());
    data.extend_from_slice(seed.as_bytes());
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction {
        program_id: SYSTEM_PROGRAM_ID,
        data,
        accounts: vec![AccountMeta::new(from, true), AccountMeta::new(new, false)],
    }
}
fn seeded_address(base: Address, seed: &str, owner: Address) -> Address {
    let h: [u8; 32] = Sha256::new().chain_update(base.as_ref()).chain_update(seed.as_bytes())
        .chain_update(owner.as_ref()).finalize().into();
    Address::new_from_array(h)
}
// Web: seed = curve address base58 sliced to 32 characters.
fn web_seed(curve: Address) -> String { curve.to_string().chars().take(32).collect() }

fn ix_cu_limit(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}
fn ix_cu_price(micro: u64) -> Instruction {
    let mut data = vec![3u8];
    data.extend_from_slice(&micro.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

// ---------------------------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------------------------
struct Env {
    svm: LiteSVM,
    keeper: Keypair,
    vault: Address,
    a: Mkt,
    b: Mkt,
    digest: u8,
    price: u64,
}

impl Env {
    fn new() -> Self {
        let mut svm = super::mainnet_svm().with_precompiles();
        let launch = std::fs::read(std::env::var("PERPUP_G2_LAUNCH_ELF").expect("PERPUP_G2_LAUNCH_ELF")).unwrap();
        svm.add_program(launch_a_id(), &launch).unwrap();
        svm.add_program(launch_b_id(), &launch).unwrap();
        for (id, var) in [
            (feed_id(), "PERPUP_G2_FEED_ELF"),
            (core_id(), "PERPUP_G2_CORE_ELF"),
            (adapter_id(), "PERPUP_G2_ADAPTER_ELF"),
            (matcher_id(), "PERPUP_G2_MATCHER_ELF"),
        ] {
            let bytes = std::fs::read(std::env::var(var).unwrap_or_else(|_| panic!("{var} not set"))).unwrap();
            svm.add_program(id, &bytes).unwrap();
        }
        let keeper = Keypair::new_from_array(Sha256::digest(b"perp-roll keeper").into());
        svm.airdrop(&keeper.pubkey(), 100_000_000_000).unwrap();
        set_clock(&mut svm, BASE_SLOT, BASE_TIME);
        seed_mint(&mut svm, quote_mint_id(), keeper.pubkey(), 1_000_000_000_000);
        put_account(&mut svm, dex_id(), core_id(), vec![0u8; 136]);
        let (vault, bump) = Address::find_program_address(&[b"dvlt", dex_id().as_ref()], &core_id());
        let rent_min = svm.minimum_balance_for_rent_exemption(165).max(2_039_280);
        send_legacy(&mut svm, &keeper, &[&keeper], vec![ix_init_dex(
            core_id(), dex_id(), keeper.pubkey(), quote_mint_id(), vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
            bump, 6, 0, rent_min,
        )])
        .expect("Core InitDex");
        seed_token(&mut svm, Address::new_from_array(LAUNCH_TREASURY_ATA), quote_mint_id(), treasury_owner_id(), 0);
        let mut env = Self {
            svm,
            keeper,
            vault,
            a: Mkt::new("A", launch_a_id()),
            b: Mkt::new("B", launch_b_id()),
            digest: 0,
            price: INITIAL_PRICE,
        };
        let a = env.a.clone();
        env.graduate(&a);
        env.advance(1);
        let b = env.b.clone();
        env.graduate(&b);
        env.advance(1);
        env
    }

    fn advance(&mut self, slots: u64) {
        let s = now_slot(&self.svm) + slots;
        set_clock(&mut self.svm, s, BASE_TIME + (s - BASE_SLOT) as i64);
    }

    fn keeper_send(&mut self, ixs: Vec<Instruction>) -> Result<u64, String> {
        let kp = self.keeper.insecure_clone();
        send_legacy(&mut self.svm, &kp, &[&kp], ixs)
    }

    fn graduate(&mut self, m: &Mkt) {
        let payer = self.keeper.pubkey();
        let mut open = vec![0u8];
        open.extend_from_slice(&MINT);
        open.push(0);
        self.keeper_send(vec![Instruction {
            program_id: m.prog,
            data: open,
            accounts: vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(m.mint_state, false),
                AccountMeta::new(m.curve, false),
                AccountMeta::new(m.shares_v0, false),
                AccountMeta::new(m.escrow, false),
                AccountMeta::new(m.fee_escrow, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(self.vault, false),
            ],
        }])
        .unwrap_or_else(|e| panic!("OpenCurve {}: {e}", m.name));
        let buyer = Keypair::new();
        self.svm.airdrop(&buyer.pubkey(), 10_000_000_000).unwrap();
        let bq = named(&format!("buyer quote {}", m.name));
        let bs = named(&format!("buyer shares {}", m.name));
        seed_token(&mut self.svm, bq, quote_mint_id(), buyer.pubkey(), 2_000_000_000);
        seed_token(&mut self.svm, bs, m.shares_v0, buyer.pubkey(), 0);
        let mut buy = vec![1u8];
        buy.extend_from_slice(&510_000_000u64.to_le_bytes());
        buy.extend_from_slice(&1u64.to_le_bytes());
        buy.push(0);
        buy.extend_from_slice(&0u16.to_le_bytes());
        buy.extend_from_slice(&0u16.to_le_bytes());
        send_legacy(&mut self.svm, &buyer, &[&buyer], vec![Instruction {
            program_id: m.prog,
            data: buy,
            accounts: vec![
                AccountMeta::new_readonly(buyer.pubkey(), true),
                AccountMeta::new(m.curve, false),
                AccountMeta::new(m.shares_v0, false),
                AccountMeta::new(bs, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new(m.escrow, false),
                AccountMeta::new(bq, false),
                AccountMeta::new(m.fee_escrow, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
        }])
        .unwrap_or_else(|e| panic!("Buy {}: {e}", m.name));
        let p = self.price;
        publish_feed(self, p).expect("feed round");
        let g = Instruction {
            program_id: m.prog,
            data: vec![6],
            accounts: vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(m.curve, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(core_id(), false),
                AccountMeta::new_readonly(adapter_id(), false),
                AccountMeta::new_readonly(matcher_id(), false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new(m.escrow, false),
                AccountMeta::new_readonly(m.shares_v0, false),
                AccountMeta::new(dex_id(), false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new(m.market, false),
                AccountMeta::new_readonly(m.oracle, false),
                AccountMeta::new(m.adapter, false),
                AccountMeta::new(m.portfolio, false),
                AccountMeta::new(m.matcher, false),
                AccountMeta::new(m.release, false),
                AccountMeta::new_readonly(m.feed, false),
                AccountMeta::new(m.fee_escrow, false),
                AccountMeta::new(m.mint_state, false),
                AccountMeta::new(m.dep_escrow, false),
                AccountMeta::new(m.share_escrow, false),
            ],
        };
        self.keeper_send(vec![g]).unwrap_or_else(|e| panic!("Graduate {}: {e}", m.name));
    }

    // New feed round at the current slot (the publisher is a separate keeper transaction).
    fn new_round(&mut self, price: u64) {
        self.price = price;
        publish_feed(self, price).expect("feed round");
    }

    fn cranked_this_slot(&self, m: &Mkt) -> bool {
        u64_at(&acc_data(&self.svm, &m.market), 88) >= now_slot(&self.svm)
    }

    // LP deposit + RefreshCapacity: raises the market's per-fill and inventory capacity and
    // rotates its matcher context (Launch op 19). Requires the LP to be flat.
    fn boost_capacity(&mut self, which: char, amount: u64) {
        let m = if which == 'A' { self.a.clone() } else { self.b.clone() };
        let lp = Keypair::new();
        self.svm.airdrop(&lp.pubkey(), 10_000_000_000).unwrap();
        let lq = Keypair::new().pubkey();
        let ls = Keypair::new().pubkey();
        seed_token(&mut self.svm, lq, quote_mint_id(), lp.pubkey(), amount);
        seed_token(&mut self.svm, ls, m.shares_v0, lp.pubkey(), 0);
        let mut d = vec![12u8];
        d.extend_from_slice(&amount.to_le_bytes());
        d.extend_from_slice(&1u64.to_le_bytes());
        d.extend_from_slice(&0u32.to_le_bytes());
        send_legacy(&mut self.svm, &lp, &[&lp], vec![Instruction {
            program_id: m.prog,
            data: d,
            accounts: vec![
                AccountMeta::new(lp.pubkey(), true),
                AccountMeta::new(m.curve, false),
                AccountMeta::new_readonly(m.market, false),
                AccountMeta::new(m.dep_escrow, false),
                AccountMeta::new(m.lp_request(lp.pubkey(), 0), false),
                AccountMeta::new(lq, false),
                AccountMeta::new_readonly(ls, false),
                AccountMeta::new_readonly(m.shares_v0, false),
                AccountMeta::new_readonly(quote_mint_id(), false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
        }])
        .expect("RequestDeposit");
        self.advance(2);
        let p = self.price;
        self.new_round(p);
        let keeper = self.keeper.pubkey();
        let mut accs = vec![AccountMeta::new(keeper, true)];
        accs.extend([
            AccountMeta::new(m.curve, false),
            AccountMeta::new(m.shares_v0, false),
            AccountMeta::new(m.market, false),
            AccountMeta::new(m.portfolio, false),
            AccountMeta::new_readonly(m.feed, false),
            AccountMeta::new_readonly(m.reward, false),
            AccountMeta::new(m.fee_escrow, false),
            AccountMeta::new(dex_id(), false),
            AccountMeta::new(self.vault, false),
            AccountMeta::new_readonly(quote_mint_id(), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(core_id(), false),
            AccountMeta::new(m.lp_request(lp.pubkey(), 0), false),
            AccountMeta::new(lp.pubkey(), false),
            AccountMeta::new(lq, false),
            AccountMeta::new(ls, false),
            AccountMeta::new(m.dep_escrow, false),
            AccountMeta::new(m.lock_lot(lp.pubkey(), 0, 99), false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ]);
        self.keeper_send(vec![Instruction { program_id: m.prog, data: vec![21], accounts: accs }])
            .expect("ExecuteLpRequest");
        let v1 = m.matcher_ver(1);
        self.keeper_send(vec![Instruction {
            program_id: m.prog,
            data: vec![19],
            accounts: vec![
                AccountMeta::new(keeper, true),
                AccountMeta::new(m.curve, false),
                AccountMeta::new_readonly(m.market, false),
                AccountMeta::new(m.portfolio, false),
                AccountMeta::new_readonly(m.adapter, false),
                AccountMeta::new_readonly(m.feed, false),
                AccountMeta::new(v1, false),
                AccountMeta::new_readonly(core_id(), false),
                AccountMeta::new_readonly(matcher_id(), false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
        }])
        .expect("RefreshCapacity");
        if which == 'A' { self.a.matcher = v1 } else { self.b.matcher = v1 }
    }
}

// ---------------------------------------------------------------------------------------------
// Trader
// ---------------------------------------------------------------------------------------------
struct Trader {
    kp: Keypair,
    ata: Address,
    pfl_a: Address,
    seed_b: String,
    pfl_b: Address,
}

fn leg_of(svm: &LiteSVM, pfl: &Address, market: &Address) -> Option<(u8, u64, u64, u64, u64)> {
    let d = acc_data(svm, pfl);
    if d.len() != 976 { return None; }
    for i in 0..8 {
        let o = 144 + i * 104;
        if d[o] != 0 && &d[o + 16..o + 48] == market.as_ref() {
            // (side, rawBasis, entryK, posPnl, lockedMm)
            return Some((d[o + 1], u64_at(&d, o + 48), u64_at(&d, o + 56), u64_at(&d, o + 64), u64_at(&d, o + 96)));
        }
    }
    None
}
fn capital(svm: &LiteSVM, pfl: &Address) -> u64 { u64_at(&acc_data(svm, pfl), 88) }

fn new_trader(env: &mut Env, tag: &str) -> Trader {
    let kp = Keypair::new_from_array(Sha256::digest(format!("perp-roll trader {tag}").as_bytes()).into());
    env.svm.airdrop(&kp.pubkey(), 5_000_000_000).unwrap();
    let ata = named(&format!("trader ata {tag}"));
    seed_token(&mut env.svm, ata, quote_mint_id(), kp.pubkey(), 100_000_000);
    let seed_a = web_seed(env.a.curve);
    let pfl_a = seeded_address(kp.pubkey(), &seed_a, core_id());
    let seed_b = web_seed(env.b.curve);
    let pfl_b = seeded_address(kp.pubkey(), &seed_b, core_id());
    let rent = env.svm.minimum_balance_for_rent_exemption(976);
    let (k, vault) = (kp.pubkey(), env.vault);
    let ixs = vec![
        ix_create_with_seed(k, pfl_a, &seed_a, rent, PFL_LEN, core_id()),
        ix_init_pfl(pfl_a, k),
        ix_vault(6, pfl_a, k, ata, vault, TRADER_DEPOSIT),
    ];
    send_legacy(&mut env.svm, &kp, &[&kp], ixs).expect("trader setup on A");
    Trader { kp, ata, pfl_a, seed_b, pfl_b }
}

fn create_existing_dest(env: &mut Env, t: &Trader) {
    let rent = env.svm.minimum_balance_for_rent_exemption(976);
    let k = t.kp.pubkey();
    let ixs = vec![ix_create_with_seed(k, t.pfl_b, &t.seed_b, rent, PFL_LEN, core_id()), ix_init_pfl(t.pfl_b, k)];
    send_legacy(&mut env.svm, &t.kp, &[&t.kp], ixs).expect("existing destination portfolio");
}

fn limit_for(price: u64, buying: bool, bps: u64) -> u64 {
    if buying { price * (10_000 + bps) / 10_000 } else { price * (10_000 - bps) / 10_000 }
}

fn open_on(env: &mut Env, which: char, t: &Trader, side: u8, qty: u64) -> Result<u64, String> {
    let m = if which == 'A' { env.a.clone() } else { env.b.clone() };
    let pfl = if which == 'A' { t.pfl_a } else { t.pfl_b };
    let (cur_side, cur_basis) = leg_of(&env.svm, &pfl, &m.market).map(|l| (l.0, l.1)).unwrap_or((0, 0));
    let mut ixs = vec![];
    if !env.cranked_this_slot(&m) { ixs.push(m.ix_crank()); }
    if cur_side != 0 {
        ixs.push(m.ix_refresh(m.portfolio));
        ixs.push(m.ix_refresh(pfl));
    }
    ixs.push(m.ix_assert(pfl, cur_side, cur_basis));
    ixs.push(m.ix_trade(pfl, t.kp.pubkey(), 0, side, qty, limit_for(env.price, side == 1, 500)));
    ixs.push(m.ix_assert(pfl, side, cur_basis + qty));
    send_legacy(&mut env.svm, &t.kp, &[&t.kp], ixs)
}

// ---------------------------------------------------------------------------------------------
// v0 compilation, exact wire size, lookup tables
// ---------------------------------------------------------------------------------------------
fn short_len(n: usize) -> Vec<u8> {
    let mut out = vec![];
    let mut v = n as u16;
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 { b |= 0x80; }
        out.push(b);
        if v == 0 { break; }
    }
    out
}

// Full wire serialization of a one-signature v0 transaction (sig count, sigs, 0x80 prefix, message).
fn v0_wire(msg: &v0::Message, sigs: usize) -> Vec<u8> {
    let mut w = short_len(sigs);
    w.extend(std::iter::repeat(0u8).take(64 * sigs));
    w.push(0x80);
    w.extend([msg.header.num_required_signatures, msg.header.num_readonly_signed_accounts,
              msg.header.num_readonly_unsigned_accounts]);
    w.extend(short_len(msg.account_keys.len()));
    for k in &msg.account_keys { w.extend_from_slice(k.as_ref()); }
    w.extend_from_slice(msg.recent_blockhash.as_ref());
    w.extend(short_len(msg.instructions.len()));
    for ix in &msg.instructions {
        let ix: &CompiledInstruction = ix;
        w.push(ix.program_id_index);
        w.extend(short_len(ix.accounts.len()));
        w.extend_from_slice(&ix.accounts);
        w.extend(short_len(ix.data.len()));
        w.extend_from_slice(&ix.data);
    }
    w.extend(short_len(msg.address_table_lookups.len()));
    for l in &msg.address_table_lookups {
        w.extend_from_slice(l.account_key.as_ref());
        w.extend(short_len(l.writable_indexes.len()));
        w.extend_from_slice(&l.writable_indexes);
        w.extend(short_len(l.readonly_indexes.len()));
        w.extend_from_slice(&l.readonly_indexes);
    }
    w
}

fn put_alt(svm: &mut LiteSVM, key: Address, addrs: &[Address]) {
    // ProgramState::LookupTable: frozen (authority None), never deactivated, extended at slot 1.
    let mut d = vec![0u8; 56];
    d[0..4].copy_from_slice(&1u32.to_le_bytes());
    d[4..12].copy_from_slice(&u64::MAX.to_le_bytes());
    d[12..20].copy_from_slice(&1u64.to_le_bytes());
    for a in addrs { d.extend_from_slice(a.as_ref()); }
    let lamports = svm.minimum_balance_for_rent_exemption(d.len());
    svm.set_account(key, Account { lamports, data: d, owner: ALT_PROGRAM, executable: false, rent_epoch: 0 }).unwrap();
}

// Release tables: everything a release publishes once and never changes (frozen tables).
fn release_table(env: &Env, m: &Mkt) -> Vec<Address> {
    let mut v = vec![
        core_id(), dex_id(), env.vault, quote_mint_id(), TOKEN_PROGRAM_ID, matcher_id(), adapter_id(), m.prog,
        m.market, m.adapter, m.oracle, m.feed, m.portfolio, m.matcher,
    ];
    if m.matcher != m.matcher_ver(0) { v.push(m.matcher_ver(0)); }
    v
}

struct Alts { tables: Vec<AddressLookupTableAccount> }

fn install_alts(env: &mut Env, layout: &str) -> Alts {
    let ta = release_table(env, &env.a);
    let tb = release_table(env, &env.b);
    let mut tables = vec![];
    match layout {
        "two" => {
            for (name, addrs) in [("alt A", ta), ("alt B", tb)] {
                let key = named(name);
                put_alt(&mut env.svm, key, &addrs);
                tables.push(AddressLookupTableAccount { key, addresses: addrs });
            }
        }
        "one" => {
            let mut all = ta;
            for a in tb { if !all.contains(&a) { all.push(a); } }
            let key = named("alt combined");
            put_alt(&mut env.svm, key, &all);
            tables.push(AddressLookupTableAccount { key, addresses: all });
        }
        _ => {}
    }
    Alts { tables }
}

#[derive(Default, Clone)]
struct Size {
    bytes: usize,
    instructions: usize,
    static_keys: usize,
    lookup_keys: usize,
    total_accounts: usize,
    tables: usize,
    signatures: usize,
}

fn compile(env: &Env, payer: &Keypair, ixs: &[Instruction], alts: &Alts) -> (VersionedTransaction, Size) {
    let msg = v0::Message::try_compile(&payer.pubkey(), ixs, &alts.tables, env.svm.latest_blockhash()).expect("compile v0");
    let sigs = msg.header.num_required_signatures as usize;
    let wire = v0_wire(&msg, sigs);
    let lookup_keys: usize = msg.address_table_lookups.iter().map(|l| l.writable_indexes.len() + l.readonly_indexes.len()).sum();
    let size = Size {
        bytes: wire.len(),
        instructions: msg.instructions.len(),
        static_keys: msg.account_keys.len(),
        lookup_keys,
        total_accounts: msg.account_keys.len() + lookup_keys,
        tables: msg.address_table_lookups.len(),
        signatures: sigs,
    };
    let tx = VersionedTransaction::try_new(VersionedMessage::V0(msg), &[payer]).expect("sign");
    (tx, size)
}

// ---------------------------------------------------------------------------------------------
// Fill planner
//
// Rules taken from the pinned Generation 2 programs and confirmed by the executed cases below:
// - OracleAmmMatcher: a fill that reduces the LP's inventory is "reducing"; it requires mode 1 or 4
//   (mode 0 fails with 103) and is capped at the LP's inventory. Every fill is capped at maxFillQty.
//   An increasing fill may not take |LP inventory| above maxInvQty (602).
// - Core op 23: mode 1 is a taker reduce whose side flag is the taker's position side; it needs a
//   reducing LP (a mode-1 fill after the LP went flat failed with 125). Modes 0 and 4 take the trade
//   direction as the flag (1 = buy). Mode 4 nets against an existing taker position and also opens.
// ---------------------------------------------------------------------------------------------
const SIDE_FLAT: u8 = 0;
const SIDE_LONG: u8 = 1;
const SIDE_SHORT: u8 = 2;
const MAX_FILLS_PER_LEG: usize = 4;
const ROUND_ATOMS_PER_FILL: u64 = 2;
// Generation 2 markets are graduated with zero funding (Graduate.lean:193 MARKET_FUNDING_CFG,
// Graduate.lean:227 ADAPTER_FUNDING_BPS_PER_STEP; measured 0 in both markets), so the funding
// cushion is zero. The delayed-landing case below measures this instead of assuming it.
const FUNDING_CUSHION: u64 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fill { mode: u8, flag: u8, qty: u64 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LpState { side: u8, inv: u64 }

#[derive(Clone, Copy, Debug)]
struct Caps { max_fill: u64, max_inv: u64, max_fills: usize }

#[derive(Debug, PartialEq, Eq)]
enum PlanError { ZeroQuantity, InventoryCap { planned: u64 }, TooManyFills { planned: u64 } }

/// Splits one leg of a roll into fills the matcher accepts in full.
/// `taker_reduces`: the trader is closing an existing position. `taker_buys`: trade direction.
fn plan_fills(taker_reduces: bool, taker_buys: bool, qty: u64, lp: LpState, caps: Caps) -> Result<Vec<Fill>, PlanError> {
    if qty == 0 { return Err(PlanError::ZeroQuantity); }
    let mut lp = lp;
    let mut left = qty;
    let mut fills = vec![];
    while left > 0 {
        if fills.len() == caps.max_fills { return Err(PlanError::TooManyFills { planned: qty - left }); }
        let lp_reducing = lp.inv > 0 && ((taker_buys && lp.side == SIDE_LONG) || (!taker_buys && lp.side == SIDE_SHORT));
        let mut q = left.min(caps.max_fill);
        if lp_reducing {
            q = q.min(lp.inv);
        } else {
            let room = caps.max_inv.saturating_sub(lp.inv);
            q = q.min(room);
            if q == 0 { return Err(PlanError::InventoryCap { planned: qty - left }); }
        }
        let dir_flag = if taker_buys { SIDE_LONG } else { SIDE_SHORT };
        let fill = if taker_reduces && lp_reducing {
            Fill { mode: 1, flag: if taker_buys { SIDE_SHORT } else { SIDE_LONG }, qty: q }
        } else if taker_reduces || lp_reducing {
            Fill { mode: 4, flag: dir_flag, qty: q }
        } else {
            Fill { mode: 0, flag: dir_flag, qty: q }
        };
        fills.push(fill);
        if lp_reducing {
            lp.inv -= q;
            if lp.inv == 0 { lp.side = SIDE_FLAT; }
        } else {
            lp.side = if taker_buys { SIDE_SHORT } else { SIDE_LONG };
            lp.inv += q;
        }
        left -= q;
    }
    Ok(fills)
}

#[cfg(test)]
mod planner_tests {
    use super::*;
    const CAPS: Caps = Caps { max_fill: 555_555, max_inv: 3_333_333, max_fills: 4 };
    fn flat() -> LpState { LpState { side: SIDE_FLAT, inv: 0 } }
    fn f(mode: u8, flag: u8, qty: u64) -> Fill { Fill { mode, flag, qty } }

    #[test]
    fn perp_roll_planner_open_flat_lp() {
        assert_eq!(plan_fills(false, true, 400_000, flat(), CAPS), Ok(vec![f(0, SIDE_LONG, 400_000)]));
        assert_eq!(plan_fills(false, false, 400_000, flat(), CAPS), Ok(vec![f(0, SIDE_SHORT, 400_000)]));
    }
    #[test]
    fn perp_roll_planner_open_per_fill_capacity() {
        assert_eq!(plan_fills(false, true, 700_000, flat(), CAPS), Ok(vec![f(0, SIDE_LONG, 555_555), f(0, SIDE_LONG, 144_445)]));
        assert_eq!(plan_fills(false, true, 555_555, flat(), CAPS), Ok(vec![f(0, SIDE_LONG, 555_555)]));
    }
    #[test]
    fn perp_roll_planner_open_against_lp_inventory_both_directions() {
        let lp_long = LpState { side: SIDE_LONG, inv: 200_000 };
        let lp_short = LpState { side: SIDE_SHORT, inv: 200_000 };
        // smaller than, equal to and larger than the LP inventory
        assert_eq!(plan_fills(false, true, 150_000, lp_long, CAPS), Ok(vec![f(4, SIDE_LONG, 150_000)]));
        assert_eq!(plan_fills(false, true, 200_000, lp_long, CAPS), Ok(vec![f(4, SIDE_LONG, 200_000)]));
        assert_eq!(plan_fills(false, true, 400_000, lp_long, CAPS), Ok(vec![f(4, SIDE_LONG, 200_000), f(0, SIDE_LONG, 200_000)]));
        assert_eq!(plan_fills(false, false, 150_000, lp_short, CAPS), Ok(vec![f(4, SIDE_SHORT, 150_000)]));
        assert_eq!(plan_fills(false, false, 200_000, lp_short, CAPS), Ok(vec![f(4, SIDE_SHORT, 200_000)]));
        assert_eq!(plan_fills(false, false, 400_000, lp_short, CAPS), Ok(vec![f(4, SIDE_SHORT, 200_000), f(0, SIDE_SHORT, 200_000)]));
    }
    #[test]
    fn perp_roll_planner_open_with_lp_inventory_same_direction() {
        // Taker buys, LP already short: the LP increases, mode 0, bounded by maxInvQty.
        let lp_short = LpState { side: SIDE_SHORT, inv: 3_000_000 };
        assert_eq!(plan_fills(false, true, 300_000, lp_short, CAPS), Ok(vec![f(0, SIDE_LONG, 300_000)]));
        assert_eq!(plan_fills(false, true, 400_000, lp_short, CAPS), Err(PlanError::InventoryCap { planned: 333_333 }));
    }
    #[test]
    fn perp_roll_planner_close_both_directions() {
        // Close long = sell. LP short (took the other side): reducing, mode 1, flag = position side.
        let lp_short = LpState { side: SIDE_SHORT, inv: 400_000 };
        assert_eq!(plan_fills(true, false, 400_000, lp_short, CAPS), Ok(vec![f(1, SIDE_LONG, 400_000)]));
        assert_eq!(plan_fills(true, false, 300_000, LpState { side: SIDE_SHORT, inv: 600_000 }, CAPS), Ok(vec![f(1, SIDE_LONG, 300_000)]));
        // LP inventory smaller than the position: mode 1 up to the inventory, mode 4 (sell) for the rest.
        assert_eq!(plan_fills(true, false, 400_000, LpState { side: SIDE_SHORT, inv: 100_000 }, CAPS),
            Ok(vec![f(1, SIDE_LONG, 100_000), f(4, SIDE_SHORT, 300_000)]));
        // LP flat or LP on the same side as the closer: LP increases, mode 4.
        assert_eq!(plan_fills(true, false, 400_000, flat(), CAPS), Ok(vec![f(4, SIDE_SHORT, 400_000)]));
        assert_eq!(plan_fills(true, false, 400_000, LpState { side: SIDE_LONG, inv: 50_000 }, CAPS), Ok(vec![f(4, SIDE_SHORT, 400_000)]));
        // Close short = buy, mirror image.
        assert_eq!(plan_fills(true, true, 400_000, LpState { side: SIDE_LONG, inv: 400_000 }, CAPS), Ok(vec![f(1, SIDE_SHORT, 400_000)]));
        assert_eq!(plan_fills(true, true, 400_000, LpState { side: SIDE_LONG, inv: 100_000 }, CAPS),
            Ok(vec![f(1, SIDE_SHORT, 100_000), f(4, SIDE_LONG, 300_000)]));
    }
    #[test]
    fn perp_roll_planner_close_per_fill_capacity_and_limits() {
        let lp_short = LpState { side: SIDE_SHORT, inv: 1_000_000 };
        assert_eq!(plan_fills(true, false, 1_000_000, lp_short, CAPS), Ok(vec![f(1, SIDE_LONG, 555_555), f(1, SIDE_LONG, 444_445)]));
        let tight = Caps { max_fills: 1, ..CAPS };
        assert_eq!(plan_fills(true, false, 1_000_000, lp_short, tight), Err(PlanError::TooManyFills { planned: 555_555 }));
        assert_eq!(plan_fills(true, false, 0, lp_short, CAPS), Err(PlanError::ZeroQuantity));
    }
}

// ---------------------------------------------------------------------------------------------
// Roll plan and builder
// ---------------------------------------------------------------------------------------------
#[derive(Clone)]
struct PlannedFill { fill: Fill, limit: u64, sim_px: u64 }

#[derive(Clone)]
struct RollPlan {
    side: u8,
    close: Vec<PlannedFill>,
    open: Vec<PlannedFill>,
    withdraw: u64,
    deposit: u64,
    fresh: bool,
    crank_a: bool,
    crank_b: bool,
    refresh_lp_b: bool,
    cp_refresh: Vec<Address>,
    trader_first: bool,
    flat_assert: bool,
    final_assert: bool,
    cu_price: bool,
    trailing_a: bool,
    open_qty: u64,
    sim_capital: u64,
    sim_pending: u64,
    cushion: u64,
}

#[derive(Clone)]
struct Opts {
    fresh: bool,
    exact_withdraw: bool,
    include_pending: bool,
    trader_first: bool,
    cu_price: bool,
    cp_refresh: Vec<Address>,
    open_qty: Option<u64>,
    naive_close: bool,
    naive_open: Option<u8>,
    flat_assert: bool,
    final_assert: bool,
    tol_bps: u64,
    withdraw_override: Option<u64>,
    trailing_a: bool,
    // Controls only: build the transaction even if the pre-sign simulation fails, with limits from
    // the FEED price. The product planner never does this.
    unchecked: bool,
}

impl Default for Opts {
    fn default() -> Self {
        Self { fresh: true, exact_withdraw: false, include_pending: false, trader_first: false, cu_price: true,
               cp_refresh: vec![], open_qty: None, naive_close: false, naive_open: None, flat_assert: true,
               final_assert: true, tol_bps: SLIPPAGE_BPS, withdraw_override: None, trailing_a: false, unchecked: false }
    }
}

fn lp_state(svm: &LiteSVM, m: &Mkt) -> LpState {
    leg_of(svm, &m.portfolio, &m.market).map(|l| LpState { side: l.0, inv: l.1 }).unwrap_or(LpState { side: SIDE_FLAT, inv: 0 })
}
fn caps_of(svm: &LiteSVM, m: &Mkt) -> Caps {
    let c = acc_data(svm, &m.matcher);
    Caps { max_fill: u64_at(&c, 384 + 16), max_inv: u64_at(&c, 384 + 8), max_fills: MAX_FILLS_PER_LEG }
}
fn buys(f: &Fill) -> bool { if f.mode == 1 { f.flag == SIDE_SHORT } else { f.flag == SIDE_LONG } }

fn close_part(env: &Env, t: &Trader, p: &RollPlan) -> Vec<Instruction> {
    let a = &env.a;
    let (side, basis) = leg_of(&env.svm, &t.pfl_a, &a.market).map(|l| (l.0, l.1)).unwrap_or((0, 0));
    let mut ixs = vec![];
    if p.crank_a { ixs.push(a.ix_crank()); }
    let mut order = if p.trader_first { vec![t.pfl_a, a.portfolio] } else { vec![a.portfolio, t.pfl_a] };
    // A portfolio without a leg on this market cannot be refreshed (125); a flat LP needs none.
    if leg_of(&env.svm, &a.portfolio, &a.market).is_none() { order.retain(|k| *k != a.portfolio); }
    for cp in &p.cp_refresh { order.insert(0, *cp); }
    for pf in order { ixs.push(a.ix_refresh(pf)); }
    ixs.push(a.ix_assert(t.pfl_a, side, basis));
    for pf in &p.close { ixs.push(a.ix_trade(t.pfl_a, t.kp.pubkey(), pf.fill.mode, pf.fill.flag, pf.fill.qty, pf.limit)); }
    if p.flat_assert { ixs.push(a.ix_assert(t.pfl_a, 0, 0)); }
    ixs
}
fn budget(p: &RollPlan) -> Vec<Instruction> {
    let mut v = vec![ix_cu_limit(CU_LIMIT)];
    if p.cu_price { v.push(ix_cu_price(CU_PRICE_MICROLAMPORTS)); }
    v
}
fn step1(env: &Env, t: &Trader, p: &RollPlan) -> Vec<Instruction> {
    let mut ixs = budget(p);
    ixs.extend(close_part(env, t, p));
    let mut w = ix_vault(7, t.pfl_a, t.kp.pubkey(), t.ata, env.vault, p.withdraw);
    if p.trailing_a { w.accounts.push(AccountMeta::new_readonly(env.a.market, false)); }
    ixs.push(w);
    ixs
}
fn step2(env: &Env, t: &Trader, p: &RollPlan, with_budget: bool) -> Vec<Instruction> {
    let b = &env.b;
    let k = t.kp.pubkey();
    let mut ixs = if with_budget { budget(p) } else { vec![] };
    if p.crank_b { ixs.push(b.ix_crank()); }
    if p.refresh_lp_b { ixs.push(b.ix_refresh(b.portfolio)); }
    if p.fresh {
        let rent = env.svm.minimum_balance_for_rent_exemption(976);
        ixs.push(ix_create_with_seed(k, t.pfl_b, &t.seed_b, rent, PFL_LEN, core_id()));
        ixs.push(ix_init_pfl(t.pfl_b, k));
    }
    ixs.push(ix_vault(6, t.pfl_b, k, t.ata, env.vault, p.deposit));
    for pf in &p.open { ixs.push(b.ix_trade(t.pfl_b, k, pf.fill.mode, pf.fill.flag, pf.fill.qty, pf.limit)); }
    if p.final_assert { ixs.push(b.ix_assert(t.pfl_b, p.side, p.open_qty)); }
    ixs
}
fn roll_ixs(env: &Env, t: &Trader, p: &RollPlan) -> Vec<Instruction> {
    let mut ixs = step1(env, t, p);
    ixs.extend(step2(env, t, p, false));
    ixs
}

fn simulate(env: &Env, payer: &Keypair, ixs: &[Instruction], alts: &Alts) -> Result<Vec<(Address, Vec<u8>)>, String> {
    let (tx, _) = compile(env, payer, ixs, alts);
    let sim = env.svm.simulate_transaction(tx).map_err(|e| format!("{:?}", e.err))?;
    Ok(sim.post_accounts.into_iter().map(|(k, a)| (k, a.data().to_vec())).collect())
}
fn post_of(post: &[(Address, Vec<u8>)], k: &Address) -> Option<Vec<u8>> { post.iter().find(|(a, _)| a == k).map(|(_, d)| d.clone()) }
fn is_trade(ix: &Instruction) -> bool { ix.program_id == core_id() && ix.data.first() == Some(&23) }

// Price of every fill, by simulating each prefix of the transaction that ends with that fill and
// reading the matcher return slot (ctx[16..24]). Deterministic for an unchanged state.
fn fill_prices(env: &Env, payer: &Keypair, ixs: &[Instruction], alts: &Alts) -> Result<Vec<(Address, u64)>, String> {
    let mut out = vec![];
    for (i, ix) in ixs.iter().enumerate() {
        if !is_trade(ix) { continue; }
        let ctx = ix.accounts[5].pubkey;
        let post = simulate(env, payer, &ixs[..=i], alts).map_err(|e| format!("prefix to fill {}: {e}", out.len()))?;
        out.push((ctx, u64_at(&post_of(&post, &ctx).ok_or("ctx missing")?, 16)));
    }
    Ok(out)
}

fn pfl_pending(d: &[u8]) -> u64 {
    if d.len() != 976 { return 0; }
    (0..8).map(|i| 144 + i * 104).filter(|o| d[*o] != 0).map(|o| u64_at(d, o + 64)).sum()
}

fn plan_roll(env: &Env, t: &Trader, side: u8, o: &Opts, alts: &Alts) -> Result<RollPlan, String> {
    let (pos_side, basis) = leg_of(&env.svm, &t.pfl_a, &env.a.market).map(|l| (l.0, l.1)).ok_or("no position on A")?;
    if pos_side != side { return Err("position side mismatch".into()); }
    let open_qty = o.open_qty.unwrap_or(basis);
    let close_fills = if o.naive_close { vec![Fill { mode: 1, flag: side, qty: basis }] } else {
        plan_fills(true, side == SIDE_SHORT, basis, lp_state(&env.svm, &env.a), caps_of(&env.svm, &env.a))
            .map_err(|e| format!("close plan: {e:?}"))?
    };
    let open_fills = match o.naive_open {
        Some(mode) => vec![Fill { mode, flag: side, qty: open_qty }],
        None => plan_fills(false, side == SIDE_LONG, open_qty, lp_state(&env.svm, &env.b), caps_of(&env.svm, &env.b))
            .map_err(|e| format!("open plan: {e:?}"))?,
    };
    let pf = |f: Fill| PlannedFill { fill: f, limit: 0, sim_px: 0 };
    let mut p = RollPlan {
        side, close: close_fills.into_iter().map(pf).collect(), open: open_fills.into_iter().map(pf).collect(),
        withdraw: 1, deposit: 1, fresh: o.fresh,
        crank_a: !env.cranked_this_slot(&env.a), crank_b: !env.cranked_this_slot(&env.b),
        refresh_lp_b: lp_state(&env.svm, &env.b).side != SIDE_FLAT,
        cp_refresh: o.cp_refresh.clone(), trader_first: o.trader_first, flat_assert: o.flat_assert,
        final_assert: o.final_assert, cu_price: o.cu_price, trailing_a: o.trailing_a, open_qty,
        sim_capital: 0, sim_pending: 0, cushion: 0,
    };
    // 1. Post-close free capital and pending profit.
    let mut close_ixs = budget(&p);
    close_ixs.extend(close_part(env, t, &p));
    match simulate(env, &t.kp, &close_ixs, alts) {
        Ok(post) => {
            let d = post_of(&post, &t.pfl_a).ok_or("pfl A missing")?;
            p.sim_capital = u64_at(&d, 88);
            p.sim_pending = pfl_pending(&d);
        }
        Err(e) if !o.unchecked => return Err(format!("close simulation failed: {e}")),
        Err(_) => { p.sim_capital = capital(&env.svm, &t.pfl_a); }
    }
    p.withdraw = p.sim_capital.max(1);
    p.deposit = p.withdraw;
    // 2. Price of every fill; 3. nonzero limits on every fill.
    let prices = fill_prices(env, &t.kp, &roll_ixs(env, t, &p), alts);
    let fallback = env.price;
    match prices {
        Ok(px) => {
            for (i, f) in p.close.iter_mut().chain(p.open.iter_mut()).enumerate() { f.sim_px = px[i].1; }
        }
        Err(e) if !o.unchecked => return Err(format!("quote simulation failed: {e}")),
        Err(_) => { for f in p.close.iter_mut().chain(p.open.iter_mut()) { f.sim_px = fallback; } }
    }
    for f in p.close.iter_mut().chain(p.open.iter_mut()) {
        f.limit = limit_for(f.sim_px, buys(&f.fill), o.tol_bps);
        assert!(f.limit > 0);
    }
    // 4. Withdrawal: capital guaranteed if every close fill executes at its limit.
    let worst: u64 = p.close.iter().map(|f| {
        let d = f.sim_px.abs_diff(f.limit) as u128 * f.fill.qty as u128;
        ((d + 999_999) / 1_000_000) as u64
    }).sum();
    p.cushion = worst + ROUND_ATOMS_PER_FILL * p.close.len() as u64 + FUNDING_CUSHION;
    p.withdraw = if o.exact_withdraw { p.sim_capital } else { p.sim_capital.saturating_sub(p.cushion) };
    if o.include_pending { p.withdraw = p.sim_capital + p.sim_pending; }
    if let Some(w) = o.withdraw_override { p.withdraw = w; }
    p.withdraw = p.withdraw.max(1);
    p.deposit = p.withdraw;
    // 5. The final transaction must simulate successfully.
    if !o.unchecked {
        simulate(env, &t.kp, &roll_ixs(env, t, &p), alts).map_err(|e| format!("final simulation failed: {e}"))?;
    }
    Ok(p)
}

fn fills_str(v: &[PlannedFill]) -> String {
    v.iter().map(|f| format!("m{}{}x{}", f.fill.mode, if buys(&f.fill) { "B" } else { "S" }, f.fill.qty)).collect::<Vec<_>>().join("+")
}

// ---------------------------------------------------------------------------------------------
// Execution with enforced expectations, rollback proof and reconciliation
// ---------------------------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, PartialEq)]
enum Expect { Ok, Err(&'static str) }

#[derive(Default, Clone)]
struct Row {
    case: String,
    kind: String,
    expected: String,
    outcome: String,
    pass: bool,
    error: String,
    size: Size,
    cu: u64,
    fills: String,
    m: Vec<(&'static str, i128)>,
    f: Vec<(&'static str, f64)>,
    checks: Vec<String>,
    note: String,
}
impl Row {
    fn mi(&mut self, k: &'static str, v: i128) { self.m.push((k, v)); }
    fn mf(&mut self, k: &'static str, v: f64) { self.f.push((k, v)); }
    fn get(&self, k: &str) -> Option<i128> { self.m.iter().find(|(a, _)| *a == k).map(|(_, v)| *v) }
}

struct World {
    rows: Vec<Row>,
    violations: Vec<String>,
}
impl World {
    fn push(&mut self, r: Row) {
        if !r.pass { self.violations.push(format!("{}: expected {}, got {} {} {:?}", r.case, r.expected, r.outcome, r.error, r.checks)); }
        print_row(&r);
        self.rows.push(r);
    }
}

fn dex_buckets(svm: &LiteSVM) -> [u64; 6] {
    let d = acc_data(svm, &dex_id());
    [u64_at(&d, 88), u64_at(&d, 96), u64_at(&d, 104), u64_at(&d, 112), u64_at(&d, 120), u64_at(&d, 128)]
}
// (capital, totalLockedMm, pending posPnl)
fn pfl_parts(svm: &LiteSVM, p: &Address) -> (u64, u64, u64) {
    let d = acc_data(svm, p);
    if d.len() != 976 { return (0, 0, 0); }
    (u64_at(&d, 88), u64_at(&d, 16), pfl_pending(&d))
}

fn tx_keys(ixs: &[Instruction], alts: &Alts, payer: &Address) -> Vec<Address> {
    let mut v = vec![*payer];
    for ix in ixs {
        v.push(ix.program_id);
        for m in &ix.accounts { v.push(m.pubkey); }
    }
    for t in &alts.tables { v.push(t.key); }
    v.sort();
    v.dedup();
    v
}

fn expected_fee(ixs: &[Instruction]) -> u64 {
    let mut limit = 200_000u64 * ixs.iter().filter(|i| i.program_id != COMPUTE_BUDGET).count() as u64;
    let mut price = 0u64;
    for ix in ixs.iter().filter(|i| i.program_id == COMPUTE_BUDGET) {
        if ix.data[0] == 2 { limit = u32::from_le_bytes(ix.data[1..5].try_into().unwrap()) as u64; }
        if ix.data[0] == 3 { price = u64::from_le_bytes(ix.data[1..9].try_into().unwrap()); }
    }
    5_000 + ((limit as u128 * price as u128 + 999_999) / 1_000_000) as u64
}

struct Ctx<'a> { case: &'a str, kind: &'a str, expect: Expect, note: String, plan: Option<&'a RollPlan>, decompose: bool }

fn run(env: &mut Env, t: &Trader, ixs: Vec<Instruction>, alts: &Alts, c: Ctx) -> Row {
    let (tx, size) = compile(env, &t.kp, &ixs, alts);
    run_signed(env, t, ixs, tx, size, alts, c)
}

fn custom_code(s: &str) -> Option<u32> {
    let i = s.find("Custom(")? + 7;
    let j = s[i..].find(')')? + i;
    s[i..j].parse().ok()
}
// Exact match: a custom program error by number, or the transaction error's exact Debug text.
fn error_matches(expected: &str, err_debug: &str) -> bool {
    match custom_code(expected) {
        Some(code) => custom_code(err_debug) == Some(code),
        None => err_debug == expected,
    }
}

// Accounts as the runtime loads them: static keys, then all writable lookups, then all readonly.
fn loaded_keys(tx: &VersionedTransaction, alts: &Alts) -> Vec<Address> {
    let mut keys: Vec<Address> = tx.message.static_account_keys().to_vec();
    if let VersionedMessage::V0(m) = &tx.message {
        let table = |k: &Address| alts.tables.iter().find(|t| t.key == *k).expect("table");
        for l in &m.address_table_lookups { for i in &l.writable_indexes { keys.push(table(&l.account_key).addresses[*i as usize]); } }
        for l in &m.address_table_lookups { for i in &l.readonly_indexes { keys.push(table(&l.account_key).addresses[*i as usize]); } }
    }
    keys
}

// One executed fill reconstructed from the instruction and account deltas.
struct ExecFill { market: Address, buy: bool, qty: u64, px: u64 }

fn k_settle(rawb: u64, entry_k: u64, k_now: u64) -> i128 {
    let den: u128 = 1_000_000 * 10_000;
    if k_now >= entry_k { ((rawb as u128 * (k_now - entry_k) as u128) / den) as i128 }
    else { -(((rawb as u128 * (entry_k - k_now) as u128 + den - 1) / den) as i128) }
}

fn run_signed(env: &mut Env, t: &Trader, ixs: Vec<Instruction>, tx: VersionedTransaction, size: Size, alts: &Alts, c: Ctx) -> Row {
    let payer = t.kp.pubkey();
    let keys = tx_keys(&ixs, alts, &payer);
    let lkeys = loaded_keys(&tx, alts);
    let snap: Vec<(Address, Option<Account>)> = keys.iter().map(|k| (*k, env.svm.get_account(k))).collect();
    // Per-fill prices in exactly the state the transaction will meet.
    let pre_px = fill_prices(env, &t.kp, &ixs, alts).ok();
    let mark = |env: &Env, m: &Address| u64_at(&acc_data(&env.svm, m), 80);
    let (ata0, vault0, dex0) = (token_balance(&env.svm, t.ata), token_balance(&env.svm, env.vault), dex_buckets(&env.svm));
    let pa0 = pfl_parts(&env.svm, &t.pfl_a);
    let pb0 = pfl_parts(&env.svm, &t.pfl_b);
    let legs0: Vec<Option<(u8, u64, u64, u64, u64)>> = vec![leg_of(&env.svm, &t.pfl_a, &env.a.market), leg_of(&env.svm, &t.pfl_b, &env.b.market)];
    let ma0 = mark(env, &env.a.market);
    let touched: Vec<Address> = {
        let mut v = vec![t.pfl_a, t.pfl_b, env.a.portfolio, env.b.portfolio];
        if let Some(p) = c.plan { v.extend(p.cp_refresh.iter().copied()); }
        v
    };
    let touched0: Vec<(u64, u64, u64)> = touched.iter().map(|p| pfl_parts(&env.svm, p)).collect();
    let lam0 = lamports(&env.svm, &payer);
    let fee = expected_fee(&ixs);
    // Intended gross token movements, as signed by the user.
    let intended = |op: u8| -> u64 { ixs.iter().filter(|i| i.program_id == core_id() && i.data.len() == 9 && i.data[0] == op).map(|i| u64_at(&i.data, 1)).sum() };
    let (want_out, want_in) = (intended(7), intended(6));

    let res = env.svm.send_transaction(tx);
    let mut r = Row { case: c.case.into(), kind: c.kind.into(), size, note: c.note.clone(), expected: format!("{:?}", c.expect), ..Default::default() };
    if let Some(p) = c.plan { r.fills = format!("close {} | open {}", fills_str(&p.close), fills_str(&p.open)); }
    match res {
        Ok(meta) => {
            r.outcome = "executed".into();
            r.cu = meta.compute_units_consumed;
            r.pass = c.expect == Expect::Ok;
            let (ata1, vault1, dex1) = (token_balance(&env.svm, t.ata), token_balance(&env.svm, env.vault), dex_buckets(&env.svm));
            let pa1 = pfl_parts(&env.svm, &t.pfl_a);
            let pb1 = pfl_parts(&env.svm, &t.pfl_b);
            let created: u64 = snap.iter().filter(|(k, a)| a.is_none() && *k != payer).map(|(k, _)| lamports(&env.svm, k)).sum();
            let dlam = lamports(&env.svm, &payer) as i128 - lam0 as i128;
            let d = |a: u64, b: u64| b as i128 - a as i128;
            // Gross token transfers actually executed (TransferChecked CPIs in the inner instructions).
            let (mut gross_out, mut gross_in, mut other) = (0u64, 0u64, 0u64);
            for inner in meta.inner_instructions.iter().flatten() {
                let ci = &inner.instruction;
                if lkeys.get(ci.program_id_index as usize) != Some(&TOKEN_PROGRAM_ID) || ci.data.first() != Some(&12) { continue; }
                let amt = u64_at(&ci.data, 1);
                let src = lkeys[ci.accounts[0] as usize];
                let dst = lkeys[ci.accounts[2] as usize];
                if src == env.vault && dst == t.ata { gross_out += amt; } else if src == t.ata && dst == env.vault { gross_in += amt; } else { other += amt; }
            }
            r.mi("grossWithdrawnFromVault", gross_out as i128);
            r.mi("grossDepositedToVault", gross_in as i128);
            r.mi("dWalletToken", d(ata0, ata1));
            r.mi("dVaultToken", d(vault0, vault1));
            r.mi("dCapitalA", d(pa0.0, pa1.0));
            r.mi("dLockedA", d(pa0.1, pa1.1));
            r.mi("dPendingA", d(pa0.2, pa1.2));
            r.mi("dCapitalB", d(pb0.0, pb1.0));
            r.mi("dLockedB", d(pb0.1, pb1.1));
            r.mi("dPendingB", d(pb0.2, pb1.2));
            r.mi("feesToRewards", d(dex0[4], dex1[4]));
            r.mi("dRealizedPool", d(dex0[3], dex1[3]));
            r.mi("rentLamports", created as i128);
            r.mi("txFeeLamports", fee as i128);
            r.mi("dWalletLamports", dlam);
            r.mi("residualCapitalA", pa1.0 as i128);
            r.mi("residualPendingA", pa1.2 as i128);
            let mut cks: Vec<(bool, String)> = vec![];
            let mut chk = |ok: bool, what: String| cks.push((ok, what));
            chk(dlam == -(fee as i128) - created as i128, format!("lamports: dWallet {dlam} == -fee {fee} - rent {created}"));
            chk(gross_out == want_out, format!("gross vault->wallet {gross_out} == signed withdrawal {want_out}"));
            chk(gross_in == want_in, format!("gross wallet->vault {gross_in} == signed deposit {want_in}"));
            chk(other == 0, format!("no other nonzero TransferChecked movement ({other})"));
            chk(d(ata0, ata1) == gross_out as i128 - gross_in as i128, format!("wallet token delta {} == {gross_out} - {gross_in}", d(ata0, ata1)));
            chk(d(vault0, vault1) == gross_in as i128 - gross_out as i128, format!("vault token delta {} == {gross_in} - {gross_out}", d(vault0, vault1)));
            chk(dex1[0] == vault1, format!("DEX vaultBalance {} == vault tokens {}", dex1[0], vault1));
            let sum5 = dex1[1] + dex1[2] + dex1[3] + dex1[4] + dex1[5];
            chk(sum5 == dex1[0], format!("DEX C+I+R+F+B {} == V {}", sum5, dex1[0]));
            let touched1: Vec<(u64, u64, u64)> = touched.iter().map(|p| pfl_parts(&env.svm, p)).collect();
            let dfunds: i128 = touched0.iter().zip(&touched1).map(|(a, b)| (b.0 + b.1) as i128 - (a.0 + a.1) as i128).sum();
            chk(dfunds == d(dex0[1], dex1[1]), format!("touched capital+locked {} == dTotalCapital {}", dfunds, d(dex0[1], dex1[1])));
            let ma1 = mark(env, &env.a.market);
            let mb1 = mark(env, &env.b.market);
            r.mi("markA_before", ma0 as i128); r.mi("markA", ma1 as i128); r.mi("markB", mb1 as i128);

            // Executed quantities per market from the trader's leg deltas; fills from the instructions.
            let trades: Vec<(&Instruction, u64)> = ixs.iter().filter(|i| is_trade(i)).zip(pre_px.clone().unwrap_or_default().into_iter().map(|(_, p)| p)).collect();
            let mut fills: Vec<ExecFill> = vec![];
            for (mk, pfl, leg0) in [(env.a.market, t.pfl_a, legs0[0]), (env.b.market, t.pfl_b, legs0[1])] {
                let leg1 = leg_of(&env.svm, &pfl, &mk);
                let pos = |l: Option<(u8, u64, u64, u64, u64)>| -> i128 { match l { Some((1, b, ..)) => b as i128, Some((2, b, ..)) => -(b as i128), _ => 0 } };
                let mut left = (pos(leg1) - pos(leg0)).unsigned_abs() as u64;
                let req: u64 = trades.iter().filter(|(i, _)| i.accounts[6].pubkey == mk).map(|(i, _)| u64_at(&i.data, 4)).sum();
                for (ix, px) in trades.iter().filter(|(i, _)| i.accounts[6].pubkey == mk) {
                    let (mode, long_flag, q) = (ix.data[2], ix.data[3] == 1, u64_at(&ix.data, 4));
                    let buy = if mode == 1 { !long_flag } else { long_flag };
                    let qe = q.min(left);
                    left -= qe;
                    fills.push(ExecFill { market: mk, buy, qty: qe, px: *px });
                }
                let exec: u64 = fills.iter().filter(|f| f.market == mk).map(|f| f.qty).sum();
                if req > 0 { r.mi(if mk == env.a.market { "executedQtyA" } else { "executedQtyB" }, exec as i128); }
                if req > 0 && exec != req { r.checks.push(format!("note: market {} filled {exec} of {req} requested", if mk == env.a.market { "A" } else { "B" })); }
            }
            if !trades.is_empty() && pre_px.is_none() { chk(false, "per-fill price simulation failed before sending".into()); }
            // Cross-check the last fill per market against the post-state matcher return slot.
            for (mk, ctxk) in [(env.a.market, env.a.matcher), (env.b.market, env.b.matcher)] {
                if let Some(f) = fills.iter().filter(|f| f.market == mk && f.qty > 0).last() {
                    chk(u64_at(&acc_data(&env.svm, &ctxk), 16) == f.px, format!("last fill price {} matches matcher return", f.px));
                }
            }
            // Trader fees: Core charges the opening party (Kernels.lean:1021-1028, 1127-1134).
            let fee_bps = |m: &Address| u64_at(&acc_data(&env.svm, m), 152) as u128;
            let mut pos: [i128; 2] = [0, 0];
            for (i, l) in legs0.iter().enumerate() { pos[i] = match l { Some((1, b, ..)) => *b as i128, Some((2, b, ..)) => -(*b as i128), _ => 0 }; }
            let mut trader_fee: i128 = 0;
            let mut spread_terms: i128 = 0;
            for f in &fills {
                let i = if f.market == env.a.market { 0 } else { 1 };
                let mk = if i == 0 { ma1 } else { mb1 };
                let sq: i128 = if f.buy { f.qty as i128 } else { -(f.qty as i128) };
                if (pos[i] + sq).abs() > pos[i].abs() {
                    let n = (f.qty as u128 * mk as u128 + 999_999) / 1_000_000;
                    trader_fee += ((n * fee_bps(&f.market) + 9_999) / 10_000) as i128;
                }
                pos[i] += sq;
                spread_terms += sq * (mk as i128 - f.px as i128);
            }
            r.mi("traderFees", trader_fee);
            // Settlement of pre-existing trader legs through the K index (funding is zero).
            let mut settle: i128 = 0;
            for (i, (mk, l)) in [(env.a.market, legs0[0]), (env.b.market, legs0[1])].iter().enumerate() {
                let _ = i;
                if let Some((side, rawb, entry_k, _, _)) = l {
                    if *side == 0 || *rawb == 0 { continue; }
                    let md = acc_data(&env.svm, mk);
                    let k_now = u64_at(&md, if *side == 1 { 256 } else { 264 });
                    settle += k_settle(*rawb, *entry_k, k_now) * if *side == 1 { 1 } else { 1 };
                }
            }
            // Trader value: wallet tokens + capital + locked margin + pending PnL on both portfolios.
            let dv = d(ata0, ata1) + d(pa0.0 + pa0.1 + pa0.2, pa1.0 + pa1.1 + pa1.2) + d(pb0.0 + pb0.1 + pb0.2, pb1.0 + pb1.1 + pb1.2);
            let expect = settle + spread_terms / 1_000_000 - trader_fee;
            let nf = fills.iter().filter(|f| f.qty > 0).count() as i128;
            let tol = 2 * nf + 2;
            r.mi("decompositionDiff", dv - expect);
            chk((dv - expect).abs() <= tol, format!("trader value change {dv} == K settlement {settle} + spreads {} - fees {trader_fee} (tolerance {tol})", spread_terms / 1_000_000));
            // Economics, quantity-weighted over executed fills.
            let vwap = |mk: Address| -> (u128, f64) {
                let v: Vec<&ExecFill> = fills.iter().filter(|f| f.market == mk && f.qty > 0).collect();
                let q: u128 = v.iter().map(|f| f.qty as u128).sum();
                (q, if q == 0 { 0.0 } else { v.iter().map(|f| f.qty as u128 * f.px as u128).sum::<u128>() as f64 / q as f64 })
            };
            let ((qc, pc), (qo, po)) = (vwap(env.a.market), vwap(env.b.market));
            if qc > 0 { r.mf("closeVwap", pc); }
            if qo > 0 { r.mf("openVwap", po); }
            if qc > 0 && qo > 0 {
                let s: f64 = if fills.iter().any(|f| f.market == env.b.market && f.buy) { 1.0 } else { -1.0 };
                let gap = s * (po - pc) * (qo.min(qc)) as f64 / 1e12;
                let notional = qc as f64 * pc / 1e12;
                r.mf("notionalUsdc", notional);
                r.mf("priceGapCostUsdc", gap);
                r.mf("traderFeesUsdc", trader_fee as f64 / 1e6);
                r.mf("totalRollCostUsdc", gap + trader_fee as f64 / 1e6);
                r.mf("totalRollCostBps", (gap + trader_fee as f64 / 1e6) / notional * 1e4);
                r.mf("closeSpreadBps", s * (ma1 as f64 - pc) / ma1 as f64 * 1e4);
                r.mf("openSpreadBps", s * (po - mb1 as f64) / mb1 as f64 * 1e4);
                r.mf("markDiffBps", (mb1 as f64 - ma1 as f64) / ma1 as f64 * 1e4);
            }
            for (ok, what) in cks {
                if !ok { r.pass = false; }
                r.checks.push(format!("{}{}", if ok { "ok " } else { "FAIL " }, what));
            }
        }
        Err(e) => {
            r.outcome = "rejected".into();
            let logs: Vec<&String> = e.meta.logs.iter().filter(|l| l.contains("failed")).collect();
            let err_dbg = format!("{:?}", e.err);
            r.error = format!("{}{}", err_dbg, logs.first().map(|l| format!(" | {l}")).unwrap_or_default());
            r.pass = match c.expect { Expect::Err(s) => error_matches(s, &err_dbg), Expect::Ok => false };
            // Complete rollback: every account the transaction references is byte-identical
            // (data, owner, lamports), except the fee payer, which pays exactly the fee or nothing.
            let mut diffs = vec![];
            for (k, a0) in &snap {
                let a1 = env.svm.get_account(k);
                if *k == payer {
                    let dl = lamports(&env.svm, k) as i128 - a0.as_ref().map(|a| a.lamports).unwrap_or(0) as i128;
                    let no_fee = r.error.contains("AlreadyProcessed") || r.error.contains("BlockhashNotFound");
                    let want = if no_fee { 0 } else { -(fee as i128) };
                    r.m.push(("dWalletLamports", dl));
                    if dl != want { diffs.push(format!("payer lamports {dl} != {want}")); }
                    if a0.as_ref().map(|a| &a.data) != a1.as_ref().map(|a| &a.data) { diffs.push("payer data".into()); }
                    continue;
                }
                let same = match (a0, &a1) {
                    (None, None) => true,
                    (Some(x), Some(y)) => x.data == y.data && x.lamports == y.lamports && x.owner == y.owner,
                    _ => false,
                };
                if !same { diffs.push(k.to_string()); }
            }
            r.checks.push(format!("rollback over {} accounts: {}", snap.len(), if diffs.is_empty() { "complete".into() } else { diffs.join(",") }));
            if !diffs.is_empty() { r.pass = false; }
        }
    }
    r
}

fn print_row(r: &Row) {
    let m: Vec<String> = r.m.iter().map(|(k, v)| format!("{k}={v}")).collect();
    let f: Vec<String> = r.f.iter().map(|(k, v)| format!("{k}={v:.6}")).collect();
    println!("[perp-roll] {} | {} | expect {} | {} {} | pass={} | bytes={} margin={} ix={} acct={} ({}+{}) alts={} sigs={} cu={} | {} | {} {} | checks: {} | {}",
        r.case, r.kind, r.expected, r.outcome, r.error, r.pass, r.size.bytes, MAX_TX_BYTES as i64 - r.size.bytes as i64,
        r.size.instructions, r.size.total_accounts, r.size.static_keys, r.size.lookup_keys, r.size.tables, r.size.signatures, r.cu,
        r.fills, m.join(" "), f.join(" "), r.checks.join("; "), r.note);
}

fn json_escape(s: &str) -> String { s.replace('\\', "\\\\").replace('"', "\\\"") }

fn write_results(rows: &[Row]) {
    let mut out = String::from("[\n");
    for (i, r) in rows.iter().enumerate() {
        let mut fields = vec![
            format!("\"case\":\"{}\"", json_escape(&r.case)), format!("\"kind\":\"{}\"", r.kind),
            format!("\"expected\":\"{}\"", json_escape(&r.expected)), format!("\"outcome\":\"{}\"", r.outcome),
            format!("\"pass\":{}", r.pass), format!("\"error\":\"{}\"", json_escape(&r.error)),
            format!("\"bytes\":{}", r.size.bytes), format!("\"marginBytes\":{}", MAX_TX_BYTES as i64 - r.size.bytes as i64),
            format!("\"instructions\":{}", r.size.instructions), format!("\"accounts\":{}", r.size.total_accounts),
            format!("\"staticKeys\":{}", r.size.static_keys), format!("\"lookupKeys\":{}", r.size.lookup_keys),
            format!("\"lookupTables\":{}", r.size.tables), format!("\"signatures\":{}", r.size.signatures),
            format!("\"computeUnits\":{}", r.cu), format!("\"fills\":\"{}\"", r.fills),
        ];
        for (k, v) in &r.m { fields.push(format!("\"{k}\":{v}")); }
        for (k, v) in &r.f { fields.push(format!("\"{k}\":{v:.4}")); }
        fields.push(format!("\"checks\":[{}]", r.checks.iter().map(|c| format!("\"{}\"", json_escape(c))).collect::<Vec<_>>().join(",")));
        fields.push(format!("\"note\":\"{}\"", json_escape(&r.note)));
        let _ = write!(out, "  {{{}}}{}\n", fields.join(","), if i + 1 < rows.len() { "," } else { "" });
    }
    out.push_str("]\n");
    if let Ok(path) = std::env::var("PERP_ROLL_RESULTS") { std::fs::write(path, out).unwrap(); }
}

fn size_row(name: &str, s: Size, note: &str) -> Row {
    Row { case: name.into(), kind: "estimate".into(), expected: "fits".into(), pass: s.bytes <= MAX_TX_BYTES,
          outcome: if s.bytes <= MAX_TX_BYTES { "fits".into() } else { "too large".into() }, size: s, note: note.into(), ..Default::default() }
}
fn plan_refusal(case: &str, stage: &'static str, code: u32, res: Result<RollPlan, String>, note: &str) -> Row {
    let (outcome, err) = match &res { Ok(_) => ("planned".to_string(), String::new()), Err(e) => ("refused before submission".to_string(), e.clone()) };
    let pass = res.is_err() && err.starts_with(stage) && custom_code(&err) == Some(code);
    Row { case: case.into(), kind: "planner".into(), expected: format!("refuse at {stage} with Custom({code})"), pass,
          outcome, error: err, note: note.into(), ..Default::default() }
}

// ---------------------------------------------------------------------------------------------
// Scenarios
// ---------------------------------------------------------------------------------------------
const POS_QTY: u64 = 400_000;

fn scenario(side: u8, qty: u64, move_bps: i64, existing_dest: bool, tag: &str) -> (Env, Trader) {
    let mut env = Env::new();
    let t = new_trader(&mut env, tag);
    if existing_dest { create_existing_dest(&mut env, &t); }
    open_planned(&mut env, 'A', &t.kp, t.pfl_a, side, qty).unwrap_or_else(|e| panic!("open on A: {e}"));
    env.advance(5);
    let p = (env.price as i64 * (10_000 + move_bps) / 10_000) as u64;
    env.new_round(p);
    env.advance(1);
    (env, t)
}

// Opens (or adds to) a position with planner-shaped fills, LP leg refreshed when positioned.
fn open_planned(env: &mut Env, which: char, kp: &Keypair, pfl: Address, side: u8, qty: u64) -> Result<u64, String> {
    let m = if which == 'A' { env.a.clone() } else { env.b.clone() };
    let (cur_side, cur_basis) = leg_of(&env.svm, &pfl, &m.market).map(|l| (l.0, l.1)).unwrap_or((0, 0));
    let fills = plan_fills(false, side == SIDE_LONG, qty, lp_state(&env.svm, &m), caps_of(&env.svm, &m)).map_err(|e| format!("{e:?}"))?;
    let mut ixs = vec![];
    if !env.cranked_this_slot(&m) { ixs.push(m.ix_crank()); }
    if lp_state(&env.svm, &m).side != SIDE_FLAT { ixs.push(m.ix_refresh(m.portfolio)); }
    if cur_side != 0 { ixs.push(m.ix_refresh(pfl)); }
    ixs.push(m.ix_assert(pfl, cur_side, cur_basis));
    for f in fills { ixs.push(m.ix_trade(pfl, kp.pubkey(), f.mode, f.flag, f.qty, limit_for(env.price, f.flag == SIDE_LONG, 500))); }
    ixs.push(m.ix_assert(pfl, side, cur_basis + qty));
    send_legacy(&mut env.svm, kp, &[kp], ixs)
}

fn fund_on_b(env: &mut Env, t: &Trader) {
    create_existing_dest(env, t);
    let dep = ix_vault(6, t.pfl_b, t.kp.pubkey(), t.ata, env.vault, TRADER_DEPOSIT);
    send_legacy(&mut env.svm, &t.kp, &[&t.kp], vec![dep]).expect("deposit on B");
}

fn check_positions(env: &Env, t: &Trader, p: &RollPlan, r: &mut Row) {
    if r.outcome != "executed" { return; }
    let la = leg_of(&env.svm, &t.pfl_a, &env.a.market);
    let flat = la.map(|l| l.0 == 0 && l.1 == 0).unwrap_or(true);
    let lb = leg_of(&env.svm, &t.pfl_b, &env.b.market);
    let exact = lb.map(|l| (l.0, l.1)) == Some((p.side, p.open_qty));
    if !(flat && exact) && p.flat_assert && p.final_assert { r.pass = false; }
    r.checks.push(format!("positions: A flat {flat}, B exact {exact} ({:?})", lb.map(|l| (l.0, l.1))));
}

fn ctx<'a>(case: &'a str, kind: &'a str, expect: Expect, plan: Option<&'a RollPlan>, decompose: bool, note: String) -> Ctx<'a> {
    Ctx { case, kind, expect, note, plan, decompose }
}

#[test]
fn perp_roll_all_cases() {
    let mut w = World { rows: vec![], violations: vec![] };
    {
        let env = Env::new();
        for m in [&env.a, &env.b] {
            let c = acc_data(&env.svm, &m.matcher);
            let k = acc_data(&env.svm, &m.market);
            let ad = acc_data(&env.svm, &m.adapter);
            println!("[perp-roll] market {} params: baseSpreadBps {} reduceSpreadBps {} confMultBps {} maxInvQty {} maxFillQty {} | Core tradeFeeBps {} imBps {} mmBps {} maxMoveBps {} maxStaleness {} | adapter fundingBpsPerStep {} market fundingCfg {} maxFrontBps {} insurance {} buffer {}",
                m.name, u64_at(&c, 144), u64_at(&c, 152), u64_at(&c, 248), u64_at(&c, 384 + 8), u64_at(&c, 384 + 16),
                u64_at(&k, 152), u64_at(&k, 128), u64_at(&k, 136), u64_at(&k, 160), u64_at(&k, 112),
                u64_at(&ad, 120), u64_at(&k, 344), u16::from_le_bytes([k[6], k[7]]), u64_at(&k, 184), u64_at(&k, 400));
            assert_eq!((u64_at(&ad, 120), u64_at(&k, 344)), (0, 0), "funding is zero in Generation 2 markets");
        }
    }

    // 1. Main rolls: long and short, fresh and existing destination, two and one lookup table.
    for (side, fresh, name) in [(SIDE_LONG, true, "long, fresh destination"), (SIDE_SHORT, true, "short, fresh destination"),
                                (SIDE_LONG, false, "long, existing destination"), (SIDE_SHORT, false, "short, existing destination")] {
        for layout in ["two", "one"] {
            let (mut env, t) = scenario(side, POS_QTY, if side == SIDE_LONG { 200 } else { -200 }, !fresh, name);
            let alts = install_alts(&mut env, layout);
            let p = plan_roll(&env, &t, side, &Opts { fresh, ..Default::default() }, &alts).expect("plan");
            let ixs = roll_ixs(&env, &t, &p);
            if side == SIDE_LONG && fresh && layout == "two" {
                if let Ok(path) = std::env::var("PERP_ROLL_RESULTS") {
                    let (tx, _) = compile(&env, &t.kp, &ixs, &alts);
                    let VersionedMessage::V0(m) = &tx.message else { unreachable!() };
                    let mut wire = v0_wire(m, 1);
                    wire[1..65].copy_from_slice(tx.signatures[0].as_ref());
                    let hex: String = wire.iter().map(|b| format!("{b:02x}")).collect();
                    std::fs::write(path.replace("results.json", "roll-long-fresh-two-alt.hex"), hex + "\n").unwrap();
                }
            }
            let case = format!("{name} [{layout} ALT]");
            let mut r = run(&mut env, &t, ixs, &alts, ctx(&case, "roll", Expect::Ok, Some(&p), true, format!("feed {:+} bps", if side == SIDE_LONG { 200 } else { -200 })));
            check_positions(&env, &t, &p, &mut r);
            w.push(r);
        }
    }
    {
        let (mut env, t) = scenario(SIDE_LONG, 50_000, 200, false, "small");
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let alts0 = install_alts(&mut env, "none");
        let (_, s0) = compile(&env, &t.kp, &ixs, &alts0);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("long 50k, fresh destination [two ALT]", "roll", Expect::Ok, Some(&p), true, "size comparison".into()));
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
        w.push(Row { pass: s0.bytes > MAX_TX_BYTES, expected: "too large".into(), ..size_row("long, fresh, no lookup table (compiled only)", s0, "lookup tables are required") });
    }

    // 2. Split planner, executed.
    // 2a. Per-fill capacity: a 1,000,000 position (two opens) closes in two fills and reopens in two.
    {
        let mut env = Env::new();
        let t = new_trader(&mut env, "capacity");
        open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, 500_000).expect("open 1");
        env.advance(1); let p0 = env.price; env.new_round(p0); env.advance(1);
        open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, 500_000).expect("open 2");
        env.advance(2); env.new_round(p0); env.advance(1);
        let alts = install_alts(&mut env, "two");
        // Naive single-fill shape (planner bypassed): the flat assertion catches the partial close.
        let p2 = plan_roll(&env, &t, SIDE_LONG, &Opts { naive_close: true, unchecked: true, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p2);
        w.push(run(&mut env, &t, ixs, &alts, ctx("naive single close of 1,000k (planner bypassed)", "control", Expect::Err("Custom(926)"), Some(&p2), false, "flat AssertPosition rolls back".into())));
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("planner: 1,000k > max fill, split close and split open", "roll", Expect::Ok, Some(&p), false, "two opens on A; decomposition n/a (two entry slots)".into()));
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
    }
    // 2b. Split close and split open together in one roll: another trader netted LP A down to
    //     100k, and LP B holds 200k inventory that the reopen runs against.
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 0, false, "split both");
        let other = new_trader(&mut env, "split other A");
        open_planned(&mut env, 'A', &other.kp, other.pfl_a, SIDE_SHORT, 300_000).expect("other short on A");
        let other_b = new_trader(&mut env, "split other B");
        fund_on_b(&mut env, &other_b);
        open_planned(&mut env, 'B', &other_b.kp, other_b.pfl_b, SIDE_SHORT, 200_000).expect("other short on B");
        env.advance(1); let p0 = env.price; env.new_round(p0); env.advance(1);
        let alts = install_alts(&mut env, "two");
        println!("[perp-roll] split both: LP A {:?} LP B {:?}", lp_state(&env.svm, &env.a), lp_state(&env.svm, &env.b));
        // Naive shapes for comparison, same state, each rolled back.
        let p2 = plan_roll(&env, &t, SIDE_LONG, &Opts { naive_close: true, unchecked: true, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p2);
        w.push(run(&mut env, &t, ixs, &alts, ctx("naive single close against 100k LP inventory", "control", Expect::Err("Custom(926)"), Some(&p2), false, "capped at LP inventory".into())));
        let p3 = plan_roll(&env, &t, SIDE_LONG, &Opts { naive_open: Some(0), unchecked: true, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p3);
        w.push(run(&mut env, &t, ixs, &alts, ctx("naive mode-0 open against LP B inventory", "control", Expect::Err("Custom(103)"), Some(&p3), false, "matcher requires mode 1 or 4 for reducing fills".into())));
        let p4 = plan_roll(&env, &t, SIDE_LONG, &Opts { naive_open: Some(4), unchecked: true, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p4);
        w.push(run(&mut env, &t, ixs, &alts, ctx("naive single mode-4 open against LP B inventory", "control", Expect::Err("Custom(926)"), Some(&p4), false, "fill capped at 200k".into())));
            let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("planner: split close (LP A 100k < 400k) + split open (LP B long 200k)", "roll", Expect::Ok, Some(&p), false, String::new()));
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
    }
    // 2c. Requested quantity smaller than the LP inventory: another long on A leaves LP A short 600k.
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 0, false, "lp larger");
        let other = new_trader(&mut env, "lp larger other");
        open_planned(&mut env, 'A', &other.kp, other.pfl_a, SIDE_LONG, 200_000).expect("other long on A");
        env.advance(1); let p0 = env.price; env.new_round(p0); env.advance(1);
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("planner: close 400k with LP A short 600k", "roll", Expect::Ok, Some(&p), false, String::new()));
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
    }
    // 2d. Per-fill capacity on the open: 700k reopen on B (max fill 555,555), A boosted to hold it.
    {
        let mut env = Env::new();
        env.boost_capacity('A', 300_000_000);
        let t = new_trader(&mut env, "open capacity");
        env.advance(1);
        open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, 700_000).expect("open 700k on boosted A");
        env.advance(2); let p0 = env.price; env.new_round(p0); env.advance(1);
        let alts = install_alts(&mut env, "two");
        let p2 = plan_roll(&env, &t, SIDE_LONG, &Opts { naive_open: Some(0), unchecked: true, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p2);
        w.push(run(&mut env, &t, ixs, &alts, ctx("naive single 700k open (planner bypassed)", "control", Expect::Err("Custom(926)"), Some(&p2), false, "final AssertPosition rolls back".into())));
        let mut p3 = p2.clone();
        p3.final_assert = false;
        let snapshot_env = (env.svm.clone(), env.price);
        let ixs = roll_ixs(&env, &t, &p3);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("naive 700k open, final assert removed", "control", Expect::Ok, Some(&p3), false, "shows the partial commit the assertion prevents".into()));
        let leg_b = leg_of(&env.svm, &t.pfl_b, &env.b.market).map(|l| (l.0, l.1));
        r.checks.push(format!("partial commit: B leg {leg_b:?}, expected exactly (long, 555555)"));
        if leg_b != Some((SIDE_LONG, 555_555)) { r.pass = false; }
        w.push(r);
        env.svm = snapshot_env.0;
        env.price = snapshot_env.1;
        env.svm.expire_blockhash();
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("planner: 700k reopen split by B max fill", "roll", Expect::Ok, Some(&p), true, String::new()));
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
    }
    // 2e. Planner refuses when the quote simulation fails (never signs with zero limits).
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 0, false, "refuse");
        let alts = install_alts(&mut env, "two");
        env.advance(10_000);
        let res = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts);
        w.push(plan_refusal("planner: stale price", "close simulation failed", 300, res, "no transaction is built"));
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts { unchecked: true, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        w.push(run(&mut env, &t, ixs, &alts, ctx("stale price, sent anyway (unchecked)", "control", Expect::Err("Custom(300)"), Some(&p), false, "adapter rejects the stale FEED".into())));
    }

    // 3. Withdrawal policy: cushion = sum over close fills of |simulated price - limit| x qty
    //    (rounded up) + 2 atoms per fill + funding cushion 0. Adverse moves inside the limit,
    //    multiple fills, delayed landing. A move beyond the limit must fail with 130, never 108.
    for (label, qty, move_bps, delay, exact) in [
        ("exact withdraw, feed -0.3% after planning", POS_QTY, -30i64, 1u64, true),
        ("cushion, feed -0.3% after planning", POS_QTY, -30, 1, false),
        ("cushion, feed -0.6% after planning", POS_QTY, -60, 1, false),
        ("cushion, feed -0.9% after planning", POS_QTY, -90, 1, false),
        ("cushion, feed -1.5% after planning", POS_QTY, -150, 1, false),
        ("cushion, 2-fill close, feed -0.6% after planning", 1_000_000, -60, 1, false),
        ("cushion, landing 60 slots later, no move", POS_QTY, 0, 60, false),
    ] {
        let mut env = Env::new();
        let t = new_trader(&mut env, label);
        if qty > 555_555 {
            open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, 500_000).expect("open 1");
            env.advance(1); let p0 = env.price; env.new_round(p0); env.advance(1);
            open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, qty - 500_000).expect("open 2");
        } else {
            open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, qty).expect("open");
        }
        env.advance(2); let p0 = env.price; env.new_round(p0); env.advance(1);
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts { exact_withdraw: exact, ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        for _ in 0..delay.saturating_sub(1) { env.advance(1); let q = env.price; env.new_round(q); }
        env.advance(1);
        let pn = (env.price as i64 * (10_000 + move_bps) / 10_000) as u64;
        env.new_round(pn);
        let expect = if exact { Expect::Err("Custom(108)") } else if move_bps <= -150 { Expect::Err("Custom(130)") } else { Expect::Ok };
        let note = format!("sim capital {} cushion {} withdraw {}", p.sim_capital, p.cushion, p.withdraw);
        let mut r = run(&mut env, &t, ixs, &alts, ctx(label, "withdraw policy", expect, Some(&p), false, note));
        if r.error.contains("Custom(108)") && !exact { r.pass = false; r.checks.push("withdrawal failed inside the limit".into()); }
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
    }

    // 4. Insufficient liquid profit, reached through instructions only. T long 400k; Y opens short
    //    400k (planner mode 4, LP A goes flat); the price rises over keeper-cranked rounds and
    //    nobody refreshes Y. T's gain is credited to posPnl but Core realizes it only when the
    //    realized pool covers all pending winner PnL (Kernels.lean:655-688, maxFrontBps = 0), and Y's
    //    loss reaches the pool only when Y's leg is settled.
    let illiquid = || {
        let mut env = Env::new();
        let t = new_trader(&mut env, "illiquid T");
        let y = new_trader(&mut env, "illiquid Y");
        open_planned(&mut env, 'A', &t.kp, t.pfl_a, SIDE_LONG, POS_QTY).expect("T long");
        env.advance(1); let p0 = env.price; env.new_round(p0); env.advance(1);
        open_planned(&mut env, 'A', &y.kp, y.pfl_a, SIDE_SHORT, POS_QTY).expect("Y short");
        for _ in 0..6 {
            env.advance(1);
            let p = env.price * 101 / 100;
            env.new_round(p);
            let (ca, cb) = (env.a.ix_crank(), env.b.ix_crank());
            env.keeper_send(vec![ca, cb]).expect("keeper cranks");
        }
        env.advance(1); let p1 = env.price; env.new_round(p1); env.advance(1);
        (env, t, y)
    };
    {
        let (mut env, t, _y) = illiquid();
        let alts = install_alts(&mut env, "two");
        println!("[perp-roll] illiquid: LP A {:?}", lp_state(&env.svm, &env.a));
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts { include_pending: true, unchecked: true, ..Default::default() }, &alts).expect("plan");
        let note = format!("sim liquid capital {} pending {}", p.sim_capital, p.sim_pending);
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("illiquid profit: withdraw liquid + pending", "roll", Expect::Err("Custom(108)"), Some(&p), false, note));
        if p.sim_pending == 0 { r.pass = false; r.checks.push("no pending profit was produced".into()); }
        w.push(r);
    }
    {
        let (mut env, t, y) = illiquid();
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("illiquid profit: planner withdraws liquid capital only", "roll", Expect::Ok, Some(&p), false,
            format!("sim liquid capital {} pending {}", p.sim_capital, p.sim_pending)));
        check_positions(&env, &t, &p, &mut r);
        let pending = pfl_parts(&env.svm, &t.pfl_a).2;
        r.checks.push(format!("pending left on A after roll: {pending}"));
        if pending == 0 { r.pass = false; }
        w.push(r);
        // Recovery: anyone settles Y (permissionless RefreshLeg), then anyone refreshes T's flat
        // leg on A, which realizes the pending profit into T's capital; T withdraws it (signed).
        env.advance(1);
        let p1 = env.price; env.new_round(p1);
        let a = env.a.clone();
        let cap_before = capital(&env.svm, &t.pfl_a);
        let mut rec = vec![a.ix_crank()];
        if leg_of(&env.svm, &a.portfolio, &a.market).is_some() { rec.push(a.ix_refresh(a.portfolio)); }
        rec.extend([a.ix_refresh(y.pfl_a), a.ix_refresh(t.pfl_a)]);
        let r1 = env.keeper_send(rec);
        let parts = pfl_parts(&env.svm, &t.pfl_a);
        let recovered = parts.0 as i128 - cap_before as i128;
        let mut rr = Row { case: "illiquid profit: recovery (keeper refreshes Y then T, T withdraws)".into(), kind: "recovery".into(),
            expected: "Ok, pending fully realized".into(), ..Default::default() };
        let ata_before = token_balance(&env.svm, t.ata);
        let wd = if parts.0 > 0 { send_legacy(&mut env.svm, &t.kp, &[&t.kp], vec![ix_vault(7, t.pfl_a, t.kp.pubkey(), t.ata, env.vault, parts.0)]) } else { Err("nothing".into()) };
        let credited = token_balance(&env.svm, t.ata) as i128 - ata_before as i128;
        let final_parts = pfl_parts(&env.svm, &t.pfl_a);
        rr.outcome = format!("refresh {:?}, withdraw {:?}", r1.is_ok(), wd.is_ok());
        rr.pass = r1.is_ok() && wd.is_ok() && recovered == pending as i128 && parts.2 == 0
            && credited == parts.0 as i128 && final_parts == (0, 0, 0);
        rr.mi("walletCredited", credited);
        rr.checks.push(format!("wallet credited {credited} == withdrawn {}; final A capital/locked/pending {:?} == (0,0,0)", parts.0, final_parts));
        rr.mi("pendingBefore", pending as i128); rr.mi("realizedIntoCapital", recovered); rr.mi("pendingAfter", parts.2 as i128);
        rr.mi("withdrawnLater", parts.0 as i128); rr.mi("capitalAAfter", capital(&env.svm, &t.pfl_a) as i128);
        rr.error = format!("{:?} {:?}", r1.err(), wd.err());
        w.push(rr);
    }
    {
        let (mut env, t, y) = illiquid();
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts { cp_refresh: vec![y.pfl_a], ..Default::default() }, &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let mut r = run(&mut env, &t, ixs, &alts, ctx("illiquid profit: roll also refreshes the losing counterparty Y", "roll", Expect::Ok, Some(&p), false,
            format!("sim liquid capital {} pending {}", p.sim_capital, p.sim_pending)));
        check_positions(&env, &t, &p, &mut r);
        let pending_after = pfl_parts(&env.svm, &t.pfl_a).2;
        r.checks.push(format!("executed: pending left on A {pending_after} (must be 0)"));
        if pending_after != 0 { r.pass = false; }
        w.push(r);
    }

    // 5. Failure cases (all through instructions), each rolled back completely.
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 200, false, "collision");
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let (tx, size) = compile(&env, &t.kp, &ixs, &alts);
        let kp = env.keeper.insecure_clone();
        let crank = Transaction::new_signed_with_payer(&[env.b.ix_crank()], Some(&kp.pubkey()), &[&kp], env.svm.latest_blockhash());
        env.svm.send_transaction(crank).expect("keeper crank B");
        w.push(run_signed(&mut env, &t, ixs, tx, size, &alts, ctx("keeper cranked B first (same slot)", "roll", Expect::Err("Custom(126)"), Some(&p), false, String::new())));
    }
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 200, false, "matcher rotate");
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        env.boost_capacity('B', 300_000_000);
        w.push(run(&mut env, &t, ixs, &alts, ctx("changed matcher context on B", "roll", Expect::Err("Custom(131)"), Some(&p), false, "re-signed after rotation (LiteSVM accepts only its latest blockhash)".into())));
    }
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 0, false, "price jump");
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        env.advance(1);
        let pn = env.price * 105 / 100;
        env.new_round(pn);
        w.push(run(&mut env, &t, ixs, &alts, ctx("feed +5% after planning (beyond 1% limits)", "roll", Expect::Err("Custom(130)"), Some(&p), false, String::new())));
    }
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 200, false, "resend");
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let ixs = roll_ixs(&env, &t, &p);
        let (tx, size) = compile(&env, &t.kp, &ixs, &alts);
        let mut r = run_signed(&mut env, &t, ixs.clone(), tx.clone(), size.clone(), &alts, ctx("resend: first delivery", "roll", Expect::Ok, Some(&p), true, String::new()));
        check_positions(&env, &t, &p, &mut r);
        w.push(r);
        w.push(run_signed(&mut env, &t, ixs, tx, size, &alts, ctx("resend: identical second delivery", "roll", Expect::Err("AlreadyProcessed"), None, false, String::new())));
        let (mut env2, t2) = scenario(SIDE_LONG, POS_QTY, 200, false, "expired");
        let alts2 = install_alts(&mut env2, "two");
        let p2 = plan_roll(&env2, &t2, SIDE_LONG, &Opts::default(), &alts2).expect("plan");
        let ixs2 = roll_ixs(&env2, &t2, &p2);
        let (tx2, size2) = compile(&env2, &t2.kp, &ixs2, &alts2);
        env2.svm.expire_blockhash();
        w.push(run_signed(&mut env2, &t2, ixs2, tx2, size2, &alts2, ctx("expired blockhash", "roll", Expect::Err("BlockhashNotFound"), None, false, String::new())));
    }
    // 6. Two-step fallback.
    for (side, name) in [(SIDE_LONG, "long"), (SIDE_SHORT, "short")] {
        let (mut env, t) = scenario(side, POS_QTY, if side == SIDE_LONG { 200 } else { -200 }, false, &format!("two-step {name}"));
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, side, &Opts::default(), &alts).expect("plan");
        let s1 = step1(&env, &t, &p);
        let mut r1 = run(&mut env, &t, s1, &alts, ctx(&format!("two-step {name}: step 1 (close + withdraw)"), "step", Expect::Ok, None, false, String::new()));
        let flat = leg_of(&env.svm, &t.pfl_a, &env.a.market).map(|l| l.0 == 0).unwrap_or(true);
        r1.checks.push(format!("A flat {flat}")); if !flat { r1.pass = false; }
        w.push(r1);
        env.advance(1);
        let mut p2 = p.clone();
        p2.crank_b = !env.cranked_this_slot(&env.b);
        let s2 = step2(&env, &t, &p2, true);
        let mut r2 = run(&mut env, &t, s2, &alts, ctx(&format!("two-step {name}: step 2 (deposit + reopen)"), "step", Expect::Ok, None, false, String::new()));
        check_positions(&env, &t, &p2, &mut r2);
        w.push(r2);
    }

    // 7. Size estimates (compiled only).
    {
        let (mut env, t) = scenario(SIDE_LONG, POS_QTY, 200, false, "variants");
        let alts = install_alts(&mut env, "two");
        let p = plan_roll(&env, &t, SIDE_LONG, &Opts::default(), &alts).expect("plan");
        let size_of = |ixs: &[Instruction], alts: &Alts| compile(&env, &t.kp, ixs, alts).1;
        let mut est = vec![];
        let mut p3 = p.clone(); p3.cu_price = false;
        est.push(size_row("estimate: no compute-unit price instruction", size_of(&roll_ixs(&env, &t, &p3), &alts), "compiled only"));
        let mut p4 = p.clone(); p4.crank_a = false; p4.crank_b = false;
        est.push(size_row("estimate: both markets already cranked", size_of(&roll_ixs(&env, &t, &p4), &alts), "compiled only"));
        // 8-character seed: destination address re-derived for the shorter seed.
        let short = &t.seed_b[..8];
        let addr = seeded_address(t.kp.pubkey(), short, core_id());
        let mut ixs = roll_ixs(&env, &t, &p);
        let rent = env.svm.minimum_balance_for_rent_exemption(976);
        for ix in ixs.iter_mut() {
            if ix.program_id == SYSTEM_PROGRAM_ID { *ix = ix_create_with_seed(t.kp.pubkey(), addr, short, rent, PFL_LEN, core_id()); }
            for m in ix.accounts.iter_mut() { if m.pubkey == t.pfl_b { m.pubkey = addr; } }
        }
        est.push(size_row("estimate: 8-character seed", size_of(&ixs, &alts), "compiled only; seeded address re-derived"));
        // Independent release B: new Core, DEX, vault, adapter, matcher and Launch IDs. The seeded
        // destination portfolio is re-derived for the new Core owner and the createAccountWithSeed
        // owner field is the new Core. Not executable: see RESULT.md.
        let core_b = named("core B");
        let dex_b = named("dex B");
        let vault_b = Address::find_program_address(&[b"dvlt", dex_b.as_ref()], &core_b).0;
        let launch_b2 = named("launch B independent");
        let pfl_b2 = seeded_address(t.kp.pubkey(), &t.seed_b, core_b);
        let rename = |a: Address| -> Address {
            if a == core_id() { core_b } else if a == dex_id() { dex_b } else if a == env.vault { vault_b }
            else if a == adapter_id() { named("adapter B") } else if a == matcher_id() { named("matcher B") }
            else if a == env.b.prog { launch_b2 } else if a == t.pfl_b { pfl_b2 } else { a }
        };
        let build_ind = |p: &RollPlan| -> Vec<Instruction> {
            let mut s2 = step2(&env, &t, p, false);
            for ix in s2.iter_mut() {
                if ix.program_id == SYSTEM_PROGRAM_ID {
                    *ix = ix_create_with_seed(t.kp.pubkey(), pfl_b2, &t.seed_b, rent, PFL_LEN, core_b);
                    continue;
                }
                ix.program_id = rename(ix.program_id);
                for m in ix.accounts.iter_mut() { m.pubkey = rename(m.pubkey); }
            }
            let mut all = step1(&env, &t, p);
            all.extend(s2);
            all
        };
        let mut tb: Vec<Address> = release_table(&env, &env.b).into_iter().map(rename).collect();
        tb.dedup();
        let ind_alts = Alts { tables: vec![
            AddressLookupTableAccount { key: named("alt A"), addresses: release_table(&env, &env.a) },
            AddressLookupTableAccount { key: named("alt B ind"), addresses: tb.clone() },
        ] };
        est.push(size_row("estimate: independent release B", size_of(&build_ind(&p), &ind_alts), "compiled only"));
        // 2+2-fill composite: split close (2 fills), LP-B refresh, split open (2 fills).
        let mut p6 = p.clone();
        p6.refresh_lp_b = true;
        let f0 = p.close[0].clone();
        p6.close = vec![PlannedFill { fill: Fill { mode: 1, flag: SIDE_LONG, qty: 100_000 }, ..f0.clone() }, PlannedFill { fill: Fill { mode: 4, flag: SIDE_SHORT, qty: 300_000 }, ..f0.clone() }];
        let o0 = p.open[0].clone();
        p6.open = vec![PlannedFill { fill: Fill { mode: 4, flag: SIDE_LONG, qty: 200_000 }, ..o0.clone() }, PlannedFill { fill: Fill { mode: 0, flag: SIDE_LONG, qty: 200_000 }, ..o0.clone() }];
        est.push(size_row("estimate: 2+2-fill composite (independent B, LP-B refresh, 2+2 fills)", size_of(&build_ind(&p6), &ind_alts), "compiled only"));
        let mut p7 = p6.clone();
        p7.cp_refresh = vec![named("counterparty Y")];
        est.push(size_row("estimate: 2+2-fill composite + counterparty refresh", size_of(&build_ind(&p7), &ind_alts), "compiled only"));
        let mut one: Vec<Address> = release_table(&env, &env.a);
        for a in tb { if !one.contains(&a) { one.push(a); } }
        let one_alt = Alts { tables: vec![AddressLookupTableAccount { key: named("alt one ind"), addresses: one }] };
        est.push(size_row("estimate: 2+2-fill composite, one combined table", size_of(&build_ind(&p6), &one_alt), "compiled only"));
        for r in est { w.push(r); }
    }

    write_results(&w.rows);
    assert!(w.violations.is_empty(), "violations:\n{}", w.violations.join("\n"));
}
