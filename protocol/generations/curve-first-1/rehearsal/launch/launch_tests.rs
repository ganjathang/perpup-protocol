// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// LiteSVM tests of the curve-first-1 Launch against the real upstream ELFs (Core, Oracle Adapter, Vault,
// OracleAmmMatcher at percolator-lean f8be70ef, built by ../../build.sh) and the test-profile Launch ELF.
// Copied into percolator-lean's svm-runner by ../../build.sh --launch-test together with the generated
// constants (perpup_launch_terms.rs); it uses the upstream harness helpers (ix_* builders, create_* accounts).
// Amounts are asserted exactly: every expectation is recomputed here from the curve state with the Launch's own
// curve formulas (buy, sell, fee and dust rules), and the first purchase is also pinned
// to literal values. Measured Graduate figures are printed as `PERPUP_LAUNCH {json}` lines.
// Price evidence is written by the test-profile FEED program (sources/feed) from Ed25519-signed observations of
// the fixture publisher, relayed by the test payer; no evidence or feed account is injected. These tests therefore
// run in the precompile-enabled copy of svm-runner that sources/feed/test.sh prepares.
use super::*;
use super::perpup_feed_tests::{feed_address, observe_ixs, publish_two_venues, record_address, feed_publisher, Obs, FEED_VENUES,
    FEED_MAX_CONF_BPS, E_FEED_WIDE_CONFIDENCE, E_FEED_DISAGREE, ix_aggregate};
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;

include!("perpup_launch_terms.rs");
include!("perpup_launch_elf_hashes.rs");

const E_BAD_STATE: u32 = 900;
const E_BAD_ACCOUNT: u32 = 901;
const E_STALE: u32 = 906;
const E_SAME_VENUE: u32 = 907;
/// A claim with an open vault position while the publisher is silent: the Vault's withdrawal refuses the stale
/// portfolio leg, upstream `stalePortfolioLeg` 122 (Layout.lean:97), propagated through the Launch's CPI.
const STALE_CLAIM_ERROR: &str = "InstructionError(0, Custom(122))";
const E_DISAGREE: u32 = 908;
const E_TOO_EARLY: u32 = 909;

const CURVE_SIZE: usize = 288;
const OFF_PHASE: usize = 8;
const OFF_REOPENED: usize = 10;
const OFF_VQUOTE: usize = 112;
const OFF_VSHARES: usize = 120;
const OFF_RESERVE: usize = 128;
const OFF_FROZEN_AT: usize = 136;
const PACKET_BYTES: usize = 1232;
const START_TS: i64 = 1_760_000_000;
const BPS: u64 = 10_000;
const PRICE_A: u64 = 100_000_000;
const PRICE_B: u64 = 100_400_000;
const PRICE_MEAN: u64 = 100_200_000;
const RENT_SYSVAR: Address = Address::from_str_const("SysvarRent111111111111111111111111111111111");
const E_BAD_AMOUNT: u32 = 902;
const E_BAD_EVIDENCE: u32 = 905;
const E_DUST: u32 = 911;
const SPLITTER_TREASURY_BPS: u64 = 2_000;
// Observed ClaimResolved outcome after ClearDeadLeg, per portfolio (trader, trader, vault); pinned so a change
// in upstream resolution is noticed.
const CLAIM_RESOLVED_OUTCOME: [&str; 3] = ["ok", "ok", "125"];
const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const GRADUATE_CU_LIMIT: u32 = 1_400_000;
// Measured with the draft Launch address from the build's identity set; wire, keys and lookups are exact,
// compute units within GRADUATE_CU_TOLERANCE.
const GRADUATE_WIRE: usize = 299;
const GRADUATE_KEYS: usize = 29;
const GRADUATE_LOOKED_UP: usize = 26;
const GRADUATE_CU: u64 = 94_555;
const GRADUATE_CU_TOLERANCE: u64 = 1_500;

/// Loads an ELF and asserts it is byte-for-byte the one build.sh recorded in build-receipt.json.
fn launch_elf(name: &str) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let bytes = std::fs::read(crate::repo_root().join("build").join(name)).unwrap_or_else(|e| panic!("build/{name} missing ({e})"));
    let expected = match name {
        "percolator.so" => RECEIPT_SHA256_CORE,
        "oracle_adapter.so" => RECEIPT_SHA256_ORACLEADAPTER,
        "percolator_vault.so" => RECEIPT_SHA256_VAULT,
        "oracle_amm_matcher.so" => RECEIPT_SHA256_MATCHER,
        "perpup_launch.so" => RECEIPT_SHA256_LAUNCH,
        "perpup_fee_splitter.so" => RECEIPT_SHA256_FEESPLITTER,
        "perpup_feed.so" => RECEIPT_SHA256_FEED,
        other => panic!("no receipt hash for {other}"),
    };
    let actual: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(actual, expected, "{name} is not the ELF build.sh recorded");
    bytes
}

fn md(a: u64, b: u64, d: u64) -> u64 { ((a as u128 * b as u128) / d as u128) as u64 }
fn md_ceil(a: u64, b: u64, d: u64) -> u64 { ((a as u128 * b as u128 + d as u128 - 1) / d as u128) as u64 }

struct Env {
    svm: LiteSVM,
    launch: Address,
    core: Address,
    adapter: Address,
    vault_prog: Address,
    matcher: Address,
    feed_owner: Address,
    splitter: Address,
    alt_curve: Address,
    dex: Address,
    dex_vault: Address,
    quote: Address,
    treasury: Address,
    payer: Keypair,
    slot: u64,
    ts: i64,
}

struct User { kp: Keypair, quote: Address, shares: Address }

struct Curve { mint: [u8; 32], curve: Address, shares: Address, escrow: Address }

impl Env {
    fn new() -> Env { Env::with_launch("perpup_launch.so") }

    fn with_launch(launch_elf_name: &str) -> Env {
        let mut svm = LiteSVM::new();
        let core = Address::from(CORE_ID);
        let adapter = Address::from(ADAPTER_ID);
        let vault_prog = Address::from(VAULT_ID);
        let matcher = Address::from(MATCHER_ID);
        svm.add_program(core, &launch_elf("percolator.so")).unwrap();
        svm.add_program(adapter, &launch_elf("oracle_adapter.so")).unwrap();
        svm.add_program(vault_prog, &launch_elf("percolator_vault.so")).unwrap();
        svm.add_program(matcher, &launch_elf("oracle_amm_matcher.so")).unwrap();
        // The draft Launch address of the build's identity set: fixed, so every PDA bump and the compute units
        // are reproducible, and the same set release validation rejects.
        let launch = Address::from(LAUNCH_ID);
        svm.add_program(launch, &launch_elf(launch_elf_name)).unwrap();
        svm.add_program(Address::from(SPLITTER_ID), &launch_elf("perpup_fee_splitter.so")).unwrap();
        svm.add_program(Address::from(FEED_ID), &launch_elf("perpup_feed.so")).unwrap();
        let payer = Keypair::new();
        let admin = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        svm.airdrop(&admin.pubkey(), 10_000_000_000).unwrap();
        let quote = Address::from(QUOTE_MINT_ID);
        svm.set_account(quote, Account { lamports: 10_000_000, data: make_spl_mint(QUOTE_DECIMALS as u8, 1u64 << 60, &admin.pubkey()),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let dex = Address::from(DEX_ID);
        create_prog_acc_at(&mut svm, dex, &core, DEX_SIZE);
        let (dex_vault, bump) = derive_dex_vault(&core, &dex);
        let mut e = Env { svm, launch, core, adapter, vault_prog, matcher, feed_owner: Address::from(FEED_ID),
            splitter: Address::from(SPLITTER_ID), alt_curve: Address::default(), dex, dex_vault, quote, treasury: Address::default(), payer, slot: 100, ts: START_TS };
        e.set_clock();
        send_ok(&mut e.svm, ix_init_dex(core, dex, admin.pubkey(), quote, dex_vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
            bump, QUOTE_DECIMALS as u8, 0, SPL_TOKEN_RENT_MIN), &e.payer, &[&e.payer, &admin]);
        e.treasury = create_tok_acc(&mut e.svm, &quote, &Address::from(TREASURY_OWNER_ID), 0);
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

    fn user(&mut self, quote_amount: u64, c: &Curve) -> User {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        let quote = create_tok_acc(&mut self.svm, &self.quote, &kp.pubkey(), quote_amount);
        let shares = create_tok_acc(&mut self.svm, &c.shares, &kp.pubkey(), 0);
        User { kp, quote, shares }
    }

    fn bal(&self, acc: &Address) -> u64 { read_u64(&self.svm, acc, 64) }
    fn supply(&self, c: &Curve) -> u64 { read_u64(&self.svm, &c.shares, 36) }
    fn cu64(&self, c: &Curve, off: usize) -> u64 { read_u64(&self.svm, &c.curve, off) }
    fn phase(&self, c: &Curve) -> u8 { read_u8(&self.svm, &c.curve, OFF_PHASE) }

    fn try_send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        let payer = self.payer.insecure_clone();
        let mut all: Vec<&Keypair> = vec![&payer];
        all.extend_from_slice(signers);
        send_ixs_try(&mut self.svm, ixs, &payer, &all)
    }

    /// Sends one legacy transaction and returns (compute units, wire bytes, account keys).
    fn measured(&mut self, ix: Instruction, signers: &[&Keypair]) -> (u64, usize, usize) {
        let payer = self.payer.insecure_clone();
        let mut all: Vec<&Keypair> = vec![&payer];
        all.extend_from_slice(signers);
        let keys = Message::new(&[ix.clone()], Some(&payer.pubkey())).account_keys.len();
        let (cu, wire) = send_ixs_ok_measured(&mut self.svm, &[ix], &payer, &all);
        (cu, wire, keys)
    }

    fn ok(&mut self, ix: Instruction, signers: &[&Keypair]) -> u64 {
        self.try_send(&[ix], signers).unwrap_or_else(|e| panic!("transaction failed: {e}"))
    }

    /// As `err`, for refusals reported as a full error text (for example an upstream program's error).
    fn err_raw(&mut self, ix: Instruction, signers: &[&Keypair], needle: &str, label: &str) {
        let payer = self.payer.pubkey();
        let before = snapshot(self, &[ix.clone()]);
        let msg = self.try_send(&[ix], signers).expect_err(&format!("{label}: expected {needle}, but it succeeded"));
        assert!(msg.contains(needle), "{label}: expected {needle}, got {msg}");
        assert_unchanged(self, &before, &payer, label);
    }

    fn err(&mut self, ix: Instruction, signers: &[&Keypair], code: u32, label: &str) {
        let payer = self.payer.pubkey();
        let before = snapshot(self, &[ix.clone()]);
        let res = self.try_send(&[ix], signers);
        let msg = res.expect_err(&format!("{label}: expected Custom({code}), but it succeeded"));
        assert!(msg.contains(&format!("Custom({code})")), "{label}: expected Custom({code}), got {msg}");
        assert_unchanged(self, &before, &payer, label);
    }
}

/// Every writable account of `ixs` with its complete state (lamports, data, owner), absent accounts as None.
fn snapshot(e: &Env, ixs: &[Instruction]) -> Vec<(Address, Option<Account>)> {
    let mut keys: Vec<Address> = Vec::new();
    for ix in ixs {
        for m in &ix.accounts {
            if m.is_writable && !keys.contains(&m.pubkey) { keys.push(m.pubkey); }
        }
    }
    keys.into_iter().map(|k| (k, e.svm.get_account(&k))).collect()
}

/// A refused transaction leaves every writable account byte-identical; only the fee payer's lamports move.
fn assert_unchanged(e: &Env, before: &[(Address, Option<Account>)], fee_payer: &Address, label: &str) {
    for (k, old) in before {
        let now = e.svm.get_account(k);
        match (old, &now) {
            (Some(o), Some(n)) => {
                assert_eq!(o.data, n.data, "{label}: data of {k} changed");
                assert_eq!(o.owner, n.owner, "{label}: owner of {k} changed");
                if k != fee_payer { assert_eq!(o.lamports, n.lamports, "{label}: lamports of {k} changed"); }
            }
            (None, None) => {}
            (None, Some(n)) => assert!(n.lamports == 0 && n.data.is_empty(), "{label}: {k} was created"),
            (Some(_), None) => panic!("{label}: {k} disappeared"),
        }
    }
}

fn curve_for(e: &Env, mint: [u8; 32]) -> Curve {
    let (curve, _) = Address::find_program_address(&[b"curv", &mint], &e.launch);
    let pda = |tag: &[u8]| Address::find_program_address(&[tag, curve.as_ref()], &e.launch).0;
    Curve { mint, curve, shares: pda(b"shar"), escrow: pda(b"escr") }
}

fn ix_open(e: &Env, payer: Address, c: &Curve) -> Instruction {
    let mut data = vec![0u8];
    data.extend_from_slice(&c.mint);
    Instruction { program_id: e.launch, data, accounts: vec![
        AccountMeta::new(payer, true), AccountMeta::new(c.curve, false), AccountMeta::new(c.shares, false),
        AccountMeta::new(c.escrow, false), AccountMeta::new_readonly(e.quote, false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false), AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        AccountMeta::new_readonly(RENT_SYSVAR, false),
    ] }
}

fn trade_accounts(e: &Env, u: &User, c: &Curve) -> Vec<AccountMeta> {
    vec![
        AccountMeta::new(u.kp.pubkey(), true), AccountMeta::new(c.curve, false), AccountMeta::new(c.shares, false),
        AccountMeta::new(u.shares, false), AccountMeta::new_readonly(e.quote, false), AccountMeta::new(c.escrow, false),
        AccountMeta::new(u.quote, false), AccountMeta::new(e.treasury, false), AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ]
}

fn data3(op: u8, a: u64, b: u64) -> Vec<u8> {
    let mut d = vec![op];
    d.extend_from_slice(&a.to_le_bytes());
    d.extend_from_slice(&b.to_le_bytes());
    d
}

fn ix_buy(e: &Env, u: &User, c: &Curve, amount: u64, min: u64) -> Instruction {
    Instruction { program_id: e.launch, accounts: trade_accounts(e, u, c), data: data3(1, amount, min) }
}

fn ix_buy_evidence(e: &Env, u: &User, c: &Curve, amount: u64, ev: &Evidence) -> Instruction {
    let mut accounts = trade_accounts(e, u, c);
    accounts.extend([AccountMeta::new_readonly(ev.a, false), AccountMeta::new_readonly(ev.b, false), AccountMeta::new_readonly(ev.feed, false)]);
    Instruction { program_id: e.launch, accounts, data: data3(1, amount, 1) }
}

fn ix_sell(e: &Env, u: &User, c: &Curve, shares: u64, min: u64) -> Instruction {
    let mut data = data3(3, shares, min);
    data.push(0);
    Instruction { program_id: e.launch, accounts: trade_accounts(e, u, c), data }
}

fn ix_reopen(e: &Env, c: &Curve) -> Instruction {
    Instruction { program_id: e.launch, data: vec![5], accounts: vec![AccountMeta::new(c.curve, false)] }
}

struct Evidence { a: Address, b: Address, feed: Address }

/// Two FEED records (registry venues 0 and 1) at `pa`, `pb` and the market feed aggregated from them, written in
/// one transaction through FEED one slot and one second after the current clock; `age_slots` then advances the
/// clock so the evidence is that many slots old.
fn fresh_evidence(e: &mut Env, c: &Curve, pa: u64, pb: u64, age_slots: u64) -> Evidence {
    publish(e, c, pa, pb, pa.min(pb) / 1_000, age_slots)
}

fn publish(e: &mut Env, c: &Curve, pa: u64, pb: u64, conf_a: u64, age_slots: u64) -> Evidence {
    e.advance(1, 1);
    let payer = e.payer.insecure_clone();
    let (a, b, feed) = publish_two_venues(&mut e.svm, e.feed_owner, &payer, c.mint, pa, pb, conf_a, e.slot, e.ts)
        .unwrap_or_else(|err| panic!("FEED publication failed: {err}"));
    if age_slots > 0 { e.advance(age_slots, 0); }
    Evidence { a, b, feed }
}

/// Both venues at `price` and a new aggregate, at the current slot and time (no clock advance, so the market's
/// oracle pacing is as before FEED existed; the caller has advanced the clock by at least one second).
fn refresh_feed(e: &mut Env, c: &Curve, price: u64) {
    let payer = e.payer.insecure_clone();
    publish_two_venues(&mut e.svm, e.feed_owner, &payer, c.mint, price, price, price / 1_000, e.slot, e.ts)
        .unwrap_or_else(|err| panic!("FEED refresh failed: {err}"));
}

/// New signed observations for both venues without aggregation (the market feed keeps its last value).
fn observe_only(e: &mut Env, c: &Curve, pa: u64, pb: u64) {
    e.advance(1, 1);
    let payer = e.payer.insecure_clone();
    let publisher = feed_publisher();
    let mut ixs = observe_ixs(&Obs::new(e.feed_owner, c.mint, 0, pa, e.slot, e.ts), &publisher, payer.pubkey());
    ixs.extend(observe_ixs(&Obs::new(e.feed_owner, c.mint, 1, pb, e.slot, e.ts), &publisher, payer.pubkey()));
    send_ixs_try(&mut e.svm, &ixs, &payer, &[&payer]).unwrap_or_else(|err| panic!("FEED observation failed: {err}"));
}

struct Migration {
    market: Address, oracle: Address, adapter: Address, vault: Address, portfolio: Address, vault_auth: Address,
    vault_fee: Address, ctx: Address, receipt: Address, recipient: Address, split_escrow: Address,
}

fn migration_for(e: &Env, c: &Curve) -> Migration {
    let pda = |tag: &[u8]| Address::find_program_address(&[tag, c.curve.as_ref()], &e.launch).0;
    let adapter = pda(b"adpt");
    let vault = pda(b"vlt_");
    Migration {
        market: pda(b"mrkt"), oracle: Address::find_program_address(&[b"orac", adapter.as_ref()], &e.adapter).0, adapter, vault,
        portfolio: pda(b"pfl_"), vault_auth: Address::find_program_address(&[b"pvlt", vault.as_ref()], &e.vault_prog).0,
        vault_fee: pda(b"vfee"), ctx: pda(b"mctx"), receipt: pda(b"rcpt"),
        // Independent of the Launch: sources/fee-splitter/FeeSplitter.lean requireRecipientPda signs with
        // ["fees", market, vault, bump]; the canonical bump is the one the Launch must have used.
        recipient: Address::find_program_address(&[b"fees", pda(b"mrkt").as_ref(), vault.as_ref()], &e.splitter).0,
        split_escrow: pda(b"sesc"),
    }
}

fn ix_graduate(e: &Env, caller: Address, c: &Curve, m: &Migration, ev: &Evidence) -> Instruction {
    let w = |a: Address| AccountMeta::new(a, false);
    let r = |a: Address| AccountMeta::new_readonly(a, false);
    Instruction { program_id: e.launch, data: vec![6], accounts: vec![
        AccountMeta::new(caller, true), w(c.curve), r(SYSTEM_PROGRAM_ID), r(TOKEN_PROGRAM_ID), r(e.core), r(e.adapter),
        r(e.vault_prog), r(e.matcher), r(e.quote), w(c.escrow), w(c.shares), w(e.dex), w(e.dex_vault),
        w(m.market), r(m.oracle), w(m.adapter), w(m.vault), w(m.portfolio), r(m.vault_auth), w(m.vault_fee), w(m.ctx),
        w(m.receipt), r(ev.feed), r(ev.a), r(ev.b), r(RENT_SYSVAR), w(m.split_escrow),
    ] }
}

fn ix_claim(e: &Env, u: &User, c: &Curve, m: &Migration, shares: u64, min: u64, legs: Option<&Evidence>) -> Instruction {
    let w = |a: Address| AccountMeta::new(a, false);
    let r = |a: Address| AccountMeta::new_readonly(a, false);
    let mut accounts = vec![
        AccountMeta::new_readonly(u.kp.pubkey(), true), w(c.curve), w(c.shares), w(u.shares), w(u.quote), r(e.vault_prog),
        w(m.vault), w(m.receipt), w(e.dex), w(m.portfolio), r(m.vault_auth), r(e.quote), w(e.dex_vault),
        r(TOKEN_PROGRAM_ID), r(e.core), w(m.market), r(e.splitter), r(m.recipient), w(m.split_escrow), w(e.treasury),
    ];
    if let Some(ev) = legs { accounts.extend([r(m.ctx), r(ev.feed)]); }
    let mut data = data3(7, shares, min);
    data.push(0);
    Instruction { program_id: e.launch, accounts, data }
}

fn compute_limit_ix(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

fn install_table(e: &mut Env, addresses: &[Address]) -> Address {
    let key = Keypair::new().pubkey();
    let mut data = vec![0u8; 56];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..12].copy_from_slice(&u64::MAX.to_le_bytes());
    for a in addresses { data.extend_from_slice(a.as_ref()); }
    let lamports = e.svm.minimum_balance_for_rent_exemption(data.len());
    let owner = Address::from_str_const("AddressLookupTab1e1111111111111111111111111");
    e.svm.set_account(key, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    key
}

fn v0_wire(sigs: usize, m: &v0::Message) -> usize {
    let mut n = compact_u16_len(sigs) + sigs * 64 + 1 + 3;
    n += compact_u16_len(m.account_keys.len()) + m.account_keys.len() * 32 + 32;
    n += compact_u16_len(m.instructions.len());
    for ix in &m.instructions {
        n += 1 + compact_u16_len(ix.accounts.len()) + ix.accounts.len() + compact_u16_len(ix.data.len()) + ix.data.len();
    }
    n += compact_u16_len(m.address_table_lookups.len());
    for l in &m.address_table_lookups {
        n += 32 + compact_u16_len(l.writable_indexes.len()) + l.writable_indexes.len()
            + compact_u16_len(l.readonly_indexes.len()) + l.readonly_indexes.len();
    }
    n
}

fn max_depth(logs: &[String]) -> usize {
    logs.iter().filter_map(|l| l.split(" invoke [").nth(1)).filter_map(|r| r.trim_end_matches(']').parse().ok()).max().unwrap_or(0)
}

struct Measured { wire: usize, keys: usize, looked_up: usize, cu: u64, depth: usize }

/// Sends Graduate signed only by `caller` as ONE v0 transaction with a compute-unit limit and one lookup table
/// holding every key that is neither the signer nor a top-level program.
/// Sends a Graduate that must fail with `code`; every writable account stays byte-identical.
fn graduate_refused(e: &mut Env, caller: &Keypair, ix: Instruction, code: u32, label: &str) {
    let before = snapshot(e, &[ix.clone()]);
    let r = send_graduate(e, caller, ix).err().unwrap_or_else(|| panic!("{label}: graduate must fail"));
    assert!(r.contains(&format!("Custom({code})")), "{label}: expected Custom({code}), got {r}");
    assert_unchanged(e, &before, &caller.pubkey(), label);
}

fn send_graduate(e: &mut Env, caller: &Keypair, ix: Instruction) -> Result<Measured, String> {
    send_v0(e, caller, vec![compute_limit_ix(GRADUATE_CU_LIMIT), ix])
}

/// FEED Aggregate of the evidence's two records into its market feed, then Graduate, in ONE v0 transaction: the
/// market is born from the aggregate of exactly the records the transaction names, whatever was relayed before.
fn send_graduate_atomic(e: &mut Env, caller: &Keypair, graduate: Instruction, ev: &Evidence) -> Result<Measured, String> {
    let aggregate = ix_aggregate(e.feed_owner, caller.pubkey(), ev.feed, ev.a, ev.b);
    send_v0(e, caller, vec![compute_limit_ix(GRADUATE_CU_LIMIT), aggregate, graduate])
}

/// `ixs` signed only by `caller` as ONE v0 transaction with one lookup table holding every key that is neither the
/// signer nor a top-level program.
fn send_v0(e: &mut Env, caller: &Keypair, ixs: Vec<Instruction>) -> Result<Measured, String> {
    let legacy = Message::new(&ixs, Some(&caller.pubkey()));
    let keys = legacy.account_keys.len();
    let programs: Vec<Address> = ixs.iter().map(|ix| ix.program_id).collect();
    let table: Vec<Address> = legacy.account_keys.iter().copied()
        .filter(|k| *k != caller.pubkey() && !programs.contains(k)).collect();
    let lut = install_table(e, &table);
    e.advance(1, 0);
    let alt = AddressLookupTableAccount { key: lut, addresses: table };
    let msg = v0::Message::try_compile(&caller.pubkey(), &ixs, &[alt], e.svm.latest_blockhash()).unwrap();
    let wire = v0_wire(1, &msg);
    let looked_up = msg.address_table_lookups.iter().map(|l| l.writable_indexes.len() + l.readonly_indexes.len()).sum();
    let tx = VersionedTransaction::try_new(VersionedMessage::V0(msg), &[caller]).unwrap();
    let res = e.svm.send_transaction(tx).map_err(|err| format!("{:?}", err))?;
    Ok(Measured { wire, keys, looked_up, cu: res.compute_units_consumed, depth: max_depth(&res.logs) })
}

/// Buys `gross` and asserts the exact spend, fee, shares and state change the formulas give.
fn buy_exact(e: &mut Env, u: &User, c: &Curve, gross: u64) -> (u64, u64, u64) {
    let (vq, vs, reserve) = (e.cu64(c, OFF_VQUOTE), e.cu64(c, OFF_VSHARES), e.cu64(c, OFF_RESERVE));
    let spend = md(gross, BPS, BPS + CURVE_FEE_BPS).min(TARGET_NET - reserve);
    let fee = md_ceil(spend, CURVE_FEE_BPS, BPS);
    let out = md(spend, vs, vq + spend);
    let (q0, s0, esc0, t0, sup0) = (e.bal(&u.quote), e.bal(&u.shares), e.bal(&c.escrow), e.bal(&e.treasury), e.supply(c));
    e.ok(ix_buy(e, u, c, gross, out), &[&u.kp]);
    assert_eq!(q0 - e.bal(&u.quote), spend + fee, "buyer pays spend + fee");
    assert_eq!(e.bal(&u.shares) - s0, out, "shares minted");
    assert_eq!(e.bal(&c.escrow) - esc0, spend, "escrow receives spend");
    assert_eq!(e.bal(&e.treasury) - t0, fee, "treasury receives the curve fee");
    assert_eq!(e.supply(c) - sup0, out, "supply");
    assert_eq!(e.cu64(c, OFF_RESERVE), reserve + spend, "reserve");
    assert_eq!(e.cu64(c, OFF_VQUOTE), vq + spend, "virtual quote");
    assert_eq!(e.cu64(c, OFF_VSHARES), vs - out, "virtual shares");
    (spend, fee, out)
}

/// Sells `shares` and asserts the exact output, fee and net.
fn sell_exact(e: &mut Env, u: &User, c: &Curve, shares: u64) -> (u64, u64, u64) {
    let (vq, vs, reserve, supply) = (e.cu64(c, OFF_VQUOTE), e.cu64(c, OFF_VSHARES), e.cu64(c, OFF_RESERVE), e.supply(c));
    let output = if shares == supply { reserve } else { md(shares, vq, vs + shares) };
    let fee = md_ceil(output, CURVE_FEE_BPS, BPS).min(output - 1);
    let net = output - fee;
    let (q0, s0, esc0, t0) = (e.bal(&u.quote), e.bal(&u.shares), e.bal(&c.escrow), e.bal(&e.treasury));
    e.ok(ix_sell(e, u, c, shares, net), &[&u.kp]);
    assert_eq!(e.bal(&u.quote) - q0, net, "seller receives net");
    assert_eq!(s0 - e.bal(&u.shares), shares, "shares burned");
    assert_eq!(esc0 - e.bal(&c.escrow), output, "escrow pays output");
    assert_eq!(e.bal(&e.treasury) - t0, fee, "treasury receives the curve fee");
    assert_eq!(e.cu64(c, OFF_RESERVE), reserve - output, "reserve");
    (output, fee, net)
}

fn opened(e: &mut Env, mint: [u8; 32]) -> Curve {
    let c = curve_for(e, mint);
    let opener = Keypair::new();
    e.svm.airdrop(&opener.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_open(e, opener.pubkey(), &c);
    e.ok(ix, &[&opener]);
    c
}

/// Fills the curve to the target with buyer `u` and returns the curve's quote balance.
fn fill(e: &mut Env, u: &User, c: &Curve) {
    let remaining = TARGET_NET - e.cu64(c, OFF_RESERVE);
    let gross = md_ceil(remaining, BPS + CURVE_FEE_BPS, BPS) + 1;
    buy_exact(e, u, c, gross);
    assert_eq!(e.cu64(c, OFF_RESERVE), TARGET_NET, "reserve at target");
}

#[test]
fn launch_open_by_any_wallet_and_uniqueness() {
    let mut e = Env::new();
    let c = curve_for(&e, [7u8; 32]);
    // A wallet unrelated to PerpUp opens and pays the rent of all four accounts.
    let opener = Keypair::new();
    e.svm.airdrop(&opener.pubkey(), 1_000_000_000).unwrap();
    let before = e.svm.get_account(&opener.pubkey()).unwrap().lamports;
    let ix = ix_open(&e, opener.pubkey(), &c);
    e.ok(ix, &[&opener]);
    let rent: u64 = [CURVE_SIZE, 82, 165].iter().map(|s| e.svm.minimum_balance_for_rent_exemption(*s)).sum();
    assert_eq!(before - e.svm.get_account(&opener.pubkey()).unwrap().lamports, rent, "opener pays exactly the rent");
    assert_eq!(e.svm.get_account(&c.curve).unwrap().owner, e.launch);
    assert_eq!(e.phase(&c), 0);
    assert_eq!(e.cu64(&c, OFF_RESERVE), 0);
    assert_eq!(e.supply(&c), 0);
    assert_eq!(e.cu64(&c, OFF_VQUOTE), VIRTUAL_QUOTE);
    assert_eq!(e.cu64(&c, OFF_VSHARES), VIRTUAL_SHARES);
    assert_eq!(read_u8(&e.svm, &c.shares, 44), SHARE_DECIMALS as u8);
    assert_eq!(&e.svm.get_account(&c.shares).unwrap().data[4..36], c.curve.as_ref(), "mint authority = curve");
    assert_eq!(&e.svm.get_account(&c.escrow).unwrap().data[32..64], c.curve.as_ref(), "escrow owner = curve");
    // Second open for the same mint by another wallet: refused (badState 900, the canonical address is taken).
    let other = Keypair::new();
    e.svm.airdrop(&other.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_open(&e, other.pubkey(), &c);
    e.err(ix, &[&other], E_BAD_STATE, "second open for the same mint");
    // A non-canonical curve address for the same mint is refused (badAccount 901).
    let (_, bump) = Address::find_program_address(&[b"curv", &c.mint], &e.launch);
    let noncanonical = (0..bump).rev().find_map(|b| Address::create_program_address(&[b"curv", &c.mint, &[b]], &e.launch).ok());
    if let Some(alt) = noncanonical {
        let mut ix = ix_open(&e, other.pubkey(), &c);
        ix.accounts[1].pubkey = alt;
        e.err(ix, &[&other], E_BAD_ACCOUNT, "non-canonical curve address");
    }
    // Lamports sent to a curve address in advance do not block its opening.
    let c2 = curve_for(&e, [8u8; 32]);
    let prefund = e.svm.minimum_balance_for_rent_exemption(0);
    e.svm.airdrop(&c2.curve, prefund).unwrap();
    let ix = ix_open(&e, other.pubkey(), &c2);
    e.ok(ix, &[&other]);
    assert_eq!(e.phase(&c2), 0);
}

#[test]
fn launch_buy_sell_round_trip_fee_arithmetic() {
    let mut e = Env::new();
    let c = opened(&mut e, [9u8; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    let (spend, fee, out) = buy_exact(&mut e, &u, &c, 100 * POS_SCALE);
    assert_eq!((spend, fee, out), (99_058_940, 941_060, 20_639_302_377), "first purchase of 100 USDC (literal)");
    let (output, sfee, net) = sell_exact(&mut e, &u, &c, out / 2);
    assert_eq!((output, sfee, net), (49_786_358, 472_971, 49_313_387), "sale of half (literal)");
    // Selling the rest returns the whole remaining reserve less the fee; nothing stays in escrow.
    let rest = e.bal(&u.shares);
    sell_exact(&mut e, &u, &c, rest);
    assert_eq!(e.cu64(&c, OFF_RESERVE), 0);
    assert_eq!(e.bal(&c.escrow), 0);
    assert_eq!(e.supply(&c), 0);
    // Conservation: the buyer's loss equals the two curve fees plus the buy fee.
    assert_eq!(1_000 * POS_SCALE - e.bal(&u.quote), e.bal(&e.treasury), "the buyer lost exactly the fees");
}

#[test]
fn launch_freeze_reopen_and_no_refreeze_without_evidence() {
    let mut e = Env::new();
    let c = opened(&mut e, [10u8; 32]);
    let u = e.user(2_000 * POS_SCALE, &c);
    buy_exact(&mut e, &u, &c, 300 * POS_SCALE);
    fill(&mut e, &u, &c);
    assert_eq!(e.phase(&c), 1, "frozen at the target");
    assert_eq!(e.cu64(&c, OFF_FROZEN_AT), e.ts as u64);
    // Frozen: buying and selling refused.
    let ix = ix_buy(&e, &u, &c, POS_SCALE, 1);
    e.err(ix, &[&u.kp], E_BAD_STATE, "buy while frozen");
    let ix = ix_sell(&e, &u, &c, 1_000, 1);
    e.err(ix, &[&u.kp], E_BAD_STATE, "sell while frozen");
    // Reopen refused before 600 s, allowed at exactly 600 s, by a wallet that holds nothing.
    e.advance(10, REOPEN_DELAY_SECONDS as i64 - 1);
    let ix = ix_reopen(&e, &c);
    e.err(ix, &[], E_TOO_EARLY, "reopen at 599 s");
    e.advance(1, 1);
    let (esc, sup) = (e.bal(&c.escrow), e.supply(&c));
    let ix = ix_reopen(&e, &c);
    e.ok(ix, &[]);
    assert_eq!((e.phase(&c), read_u8(&e.svm, &c.curve, OFF_REOPENED)), (0, 1), "open and marked reopened");
    assert_eq!((e.bal(&c.escrow), e.supply(&c), e.cu64(&c, OFF_RESERVE)), (esc, sup, TARGET_NET), "reopen moves no funds");
    let ix = ix_reopen(&e, &c);
    e.err(ix, &[], E_BAD_STATE, "reopen of an open curve");
    // Selling works again; refilling without evidence does not freeze.
    sell_exact(&mut e, &u, &c, 1_000_000_000);
    fill(&mut e, &u, &c);
    assert_eq!(e.phase(&c), 0, "no refreeze without price evidence");
    // Sells still work at the target; a refill that carries valid evidence freezes again.
    sell_exact(&mut e, &u, &c, 1_000_000_000);
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let remaining = TARGET_NET - e.cu64(&c, OFF_RESERVE);
    let ix = ix_buy_evidence(&e, &u, &c, md_ceil(remaining, BPS + CURVE_FEE_BPS, BPS) + 1, &ev);
    e.ok(ix, &[&u.kp]);
    assert_eq!(e.phase(&c), 1, "refreeze with valid evidence");
    // Evidence attached to a buy that does not reach the target is refused.
    let c2 = opened(&mut e, [11u8; 32]);
    let u2 = e.user(100 * POS_SCALE, &c2);
    let ev2 = fresh_evidence(&mut e, &c2, PRICE_A, PRICE_B, 0);
    let ix = ix_buy_evidence(&e, &u2, &c2, POS_SCALE, &ev2);
    e.err(ix, &[&u2.kp], E_BAD_ACCOUNT, "evidence on a non-filling buy");
}

#[test]
fn launch_graduate_claim_trade_and_refusals() {
    let mut e = Env::new();
    let c = opened(&mut e, [12u8; 32]);
    let alice = e.user(1_000 * POS_SCALE, &c);
    let bob = e.user(1_000 * POS_SCALE, &c);
    let carol = e.user(1_000 * POS_SCALE, &c);
    buy_exact(&mut e, &alice, &c, 200 * POS_SCALE);
    buy_exact(&mut e, &carol, &c, 100 * POS_SCALE);
    fill(&mut e, &bob, &c);
    assert_eq!(e.phase(&c), 1);
    let m = migration_for(&e, &c);
    let stranger = Keypair::new();
    e.svm.airdrop(&stranger.pubkey(), 10_000_000_000).unwrap();

    // Refusals, each with FEED-written evidence in the same one-transaction form.
    // Stale: written fresh through FEED, one slot past the evidence age at Graduate.
    let stale = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, EVIDENCE_MAX_AGE_SLOTS + 1);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &stale);
    graduate_refused(&mut e, &stranger, ix, E_STALE, "stale evidence");
    // Stale by Mainnet observation time alone: Devnet slots fresh, the signed observation 61 s old.
    let aged = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    e.advance(0, EVIDENCE_MAX_OBSERVATION_AGE_SECONDS as i64 + 1);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &aged);
    graduate_refused(&mut e, &stranger, ix, E_STALE, "observation time older than the evidence age");
    // Single venue: the same FEED record as both A and B (a mint has one record per venue, FEED PDA).
    let one = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &Evidence { a: one.a, b: one.a, feed: one.feed });
    graduate_refused(&mut e, &stranger, ix, E_BAD_ACCOUNT, "single venue: one record twice");
    // Two records of the same venue can only belong to two mints: the other mint's record is refused.
    let other = opened(&mut e, [13u8; 32]);
    let theirs = fresh_evidence(&mut e, &other, PRICE_A, PRICE_B, 0);
    let ours = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &Evidence { a: ours.a, b: theirs.a, feed: ours.feed });
    graduate_refused(&mut e, &stranger, ix, E_BAD_EVIDENCE, "same venue, record of another mint");
    let _ = E_SAME_VENUE; // reachable only with two records of one venue and mint, which FEED's PDA rules out
    // Disagreeing venues: FEED refuses to aggregate them, so the feed keeps its last agreed value; the records
    // themselves disagree and Graduate refuses.
    let apart = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    observe_only(&mut e, &c, PRICE_A, PRICE_A + md(PRICE_A, PRICE_AGREEMENT_BPS, BPS) + 1);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &apart);
    graduate_refused(&mut e, &stranger, ix, E_DISAGREE, "disagreeing venues");
    // Binding: records updated after the last aggregate (agreeing, fresh, but never aggregated) do not match the
    // market feed's recorded sources, so Graduate refuses until someone aggregates them.
    let unbound = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    observe_only(&mut e, &c, PRICE_A, PRICE_B);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &unbound);
    graduate_refused(&mut e, &stranger, ix, E_BAD_EVIDENCE, "market feed not aggregated from the records shown");
    assert_eq!(e.phase(&c), 1, "refused graduations leave the curve frozen");

    // Graduate by a stranger in one v0 transaction with a lookup table.
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let escrow_before = e.bal(&c.escrow);
    let dex_before = e.bal(&e.dex_vault);
    let quote_total_before = e.bal(&c.escrow) + e.bal(&e.dex_vault) + e.bal(&e.treasury);
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &ev);
    let meas = send_graduate(&mut e, &stranger, ix).unwrap_or_else(|err| panic!("graduate failed: {err}"));
    println!("PERPUP_LAUNCH {{\"instruction\":\"graduate\",\"format\":\"v0\",\"wireBytes\":{},\"accountKeys\":{},\"lookedUp\":{},\"signatures\":1,\"cu\":{},\"maxInvokeDepth\":{}}}",
        meas.wire, meas.keys, meas.looked_up, meas.cu, meas.depth);
    assert!(meas.wire <= PACKET_BYTES, "graduate exceeds the packet: {}", meas.wire);
    assert_eq!(meas.wire, GRADUATE_WIRE, "graduate wire bytes");
    assert_eq!(meas.keys, GRADUATE_KEYS, "account keys: 27 accounts, the Launch and the compute-budget program");
    assert_eq!(meas.looked_up, GRADUATE_LOOKED_UP, "keys loaded from the lookup table");
    assert_eq!(meas.depth, 4, "Launch -> Vault -> Core -> Token");
    assert!(meas.cu.abs_diff(GRADUATE_CU) <= GRADUATE_CU_TOLERANCE, "graduate CU {} vs {GRADUATE_CU}", meas.cu);
    assert_eq!(e.phase(&c), 2, "graduated");
    assert_eq!(escrow_before, TARGET_NET, "escrow held exactly the target");
    assert_eq!(e.bal(&c.escrow), 0, "escrow emptied");
    assert_eq!(e.bal(&e.dex_vault) - dex_before, TARGET_NET, "500 USDC arrived in the DEX vault");
    assert_eq!(e.bal(&c.escrow) + e.bal(&e.dex_vault) + e.bal(&e.treasury), quote_total_before, "quote conserved");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES), TARGET_NET, "vault shares = deposit");
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_SHARES), TARGET_NET - 1_000, "curve receipt holds all but the dead shares");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_DEPOSITED), TARGET_NET, "deposited through the Vault");
    assert_eq!(pfl_total_capital(&e.svm, &m.portfolio), TARGET_NET, "500 USDC are the vault portfolio's capital");
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_PENDING_WITHDRAW_SHARES), 0, "no pending receipt withdrawal");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_PENDING_SHARES), 0, "no pending vault withdrawal");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_WITHDRAW_DELAY_SLOTS), VAULT_WITHDRAW_DELAY_SLOTS, "withdraw delay from the term (0)");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_LOCKUP_SLOTS), VAULT_LOCKUP_SLOTS, "deposit lockup from the term (0)");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_DEPOSIT_CAP), VAULT_DEPOSIT_CAP, "deposit cap from the term (0)");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MAX_STALENESS), MARKET_MAX_STALENESS_SLOTS, "staleness 2,667 slots");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_TRADE_FEE_BPS), MARKET_TRADE_FEE_BPS, "trade fee 30 bps");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MARK_PRICE), PRICE_MEAN, "initial mark = evidence mean");
    assert_eq!(&e.svm.get_account(&m.market).unwrap().data[MKT_REWARD_RECIPIENT..MKT_REWARD_RECIPIENT + 32], m.recipient.as_ref(),
        "rewardRecipient = the splitter's PDA [\"fees\", market, vault]");
    let esc = e.svm.get_account(&m.split_escrow).unwrap();
    assert_eq!((&esc.data[0..32], &esc.data[32..64]), (e.quote.as_ref(), m.recipient.as_ref()), "splitter escrow: quote, owned by the recipient");
    // The adapter is pinned to FEED's market feed PDA for this mint (key at AdpOff.feedAccount 72, owner at 128,
    // feed_id pinned with flag bit 1); every later crank and matcher quote reads that FEED-written account.
    let adp = e.svm.get_account(&m.adapter).unwrap().data;
    assert_eq!(ev.feed, feed_address(&e.feed_owner, &c.mint), "market feed is FEED's PDA [\"mfed\", mint]");
    assert_eq!((&adp[72..104], &adp[128..160]), (ev.feed.as_ref(), e.feed_owner.as_ref()), "adapter pins the FEED feed and owner");
    assert_eq!(adp[7] & 2, 2, "adapter pins feed_id = mint");
    // A second graduation is refused.
    let ix = ix_graduate(&e, stranger.pubkey(), &c, &m, &ev);
    graduate_refused(&mut e, &stranger, ix, E_BAD_STATE, "second graduate");

    // Alice claims all her shares from the flat vault: payout = her fraction of the curve's vault shares.
    let supply = e.supply(&c);
    let held = read_u64(&e.svm, &m.receipt, PVR_SHARES);
    let a_shares = e.bal(&alice.shares);
    let burn = md(a_shares, held, supply);
    let cap = read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES);
    let expected = md(burn, TARGET_NET, cap);
    let q0 = e.bal(&alice.quote);
    let ix = ix_claim(&e, &alice, &c, &m, a_shares, expected, None);
    let (cu, wire, keys) = e.measured(ix, &[&alice.kp]);
    println!("PERPUP_LAUNCH {{\"instruction\":\"claimFlat\",\"format\":\"legacy\",\"wireBytes\":{wire},\"accountKeys\":{keys},\"cu\":{cu},\"feesSettled\":0}}");
    assert!(wire <= PACKET_BYTES, "flat claim fits a legacy packet");
    assert_eq!(e.bal(&alice.quote) - q0, expected, "alice's claim pays exactly her fraction");
    assert_eq!(e.bal(&alice.shares), 0);
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_SHARES), held - burn);
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_PENDING_SHARES), 0, "no pending withdrawal after a claim");

    // A trade on the new market accrues the 30 bps fee to the market's reward account for the splitter PDA.
    e.advance(2, 1);
    let ev = fresh_evidence(&mut e, &c, PRICE_MEAN, PRICE_MEAN, 0);
    let crank = Instruction { program_id: e.adapter, data: vec![1], accounts: vec![
        AccountMeta::new_readonly(m.adapter, false), AccountMeta::new(m.market, false), AccountMeta::new_readonly(ev.feed, false),
        AccountMeta::new_readonly(m.oracle, false), AccountMeta::new_readonly(e.core, false)] };
    e.ok(crank, &[]);
    let trader = Keypair::new();
    e.svm.airdrop(&trader.pubkey(), 1_000_000_000).unwrap();
    let ttok = create_tok_acc(&mut e.svm, &e.quote, &trader.pubkey(), 100 * POS_SCALE);
    let tpfl = create_prog_acc(&mut e.svm, &e.core, PFL_SIZE);
    let ix = ix_init_portfolio(e.core, e.dex, tpfl, trader.pubkey());
    e.ok(ix, &[&trader]);
    let ix = ix_deposit_collateral(e.core, e.dex, tpfl, trader.pubkey(), ttok, e.quote, e.dex_vault, TOKEN_PROGRAM_ID, 50 * POS_SCALE);
    e.ok(ix, &[&trader]);
    let reward_before = read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED);
    let qty = md(POS_SCALE, POS_SCALE, PRICE_MEAN) * 5;
    let ix = ix_trade_with_matcher(e.core, e.dex, m.market, tpfl, trader.pubkey(), m.portfolio, e.matcher, m.ctx, Some(ev.feed),
        4, true, qty, PRICE_MEAN * 102 / 100);
    e.ok(ix, &[&trader]);
    let accrued = read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED) - reward_before;
    let notional = md(qty, PRICE_MEAN, POS_SCALE);
    println!("PERPUP_LAUNCH {{\"instruction\":\"trade\",\"qty\":{qty},\"notional\":{notional},\"rewardAccrued\":{accrued}}}");
    assert_eq!(accrued, 2 * md_ceil(notional, MARKET_TRADE_FEE_BPS, BPS), "30 bps on both opening sides, for the splitter PDA");

    // Bob claims while the vault holds a position. Upstream alignment rules: in the claim's slot the Adapter is
    // cranked and the vault portfolio's leg refreshed (one transaction); the claim (market, matcher context and feed
    // attached) follows in the same slot and pays exactly floor(burn * totalCapital / totalShares).
    let ev = fresh_evidence(&mut e, &c, PRICE_MEAN, PRICE_MEAN, 0);
    let crank = Instruction { program_id: e.adapter, data: vec![1], accounts: vec![
        AccountMeta::new_readonly(m.adapter, false), AccountMeta::new(m.market, false), AccountMeta::new_readonly(ev.feed, false),
        AccountMeta::new_readonly(m.oracle, false), AccountMeta::new_readonly(e.core, false)] };
    let refresh = ix_refresh_leg(e.core, e.dex, m.market, m.portfolio, false);
    e.try_send(&[crank, refresh], &[]).unwrap_or_else(|err| panic!("crank and refresh failed: {err}"));
    let b_shares = e.bal(&bob.shares);
    let (supply, held, tot_sh, cap) = (e.supply(&c), read_u64(&e.svm, &m.receipt, PVR_SHARES),
        read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES), pfl_total_capital(&e.svm, &m.portfolio));
    let burn = md(b_shares, held, supply);
    // Fees accrued by the trade are settled inside the claim before pricing: 20 % to the treasury,
    // 80 % into the vault portfolio's capital, so Bob receives his share of them.
    let fees = read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED);
    assert!(fees > 0, "fees accrued before Bob's claim");
    let to_treasury = md(fees, SPLITTER_TREASURY_BPS, BPS);
    let cap = cap + (fees - to_treasury);
    let expected = md(burn, cap, tot_sh);
    let without_fees = md(burn, cap - (fees - to_treasury), tot_sh);
    let (qb, tb) = (e.bal(&bob.quote), e.bal(&e.treasury));
    let claim = ix_claim(&e, &bob, &c, &m, b_shares, expected, Some(&ev));
    let (cu, wire, keys) = e.measured(claim, &[&bob.kp]);
    println!("PERPUP_LAUNCH {{\"instruction\":\"claimWithPositionAndFees\",\"format\":\"legacy\",\"wireBytes\":{wire},\"accountKeys\":{keys},\"cu\":{cu},\"feesSettled\":{fees}}}");
    assert!(wire <= PACKET_BYTES, "positioned claim fits a legacy packet");
    assert_eq!(e.bal(&e.treasury) - tb, to_treasury, "treasury receives 20 % of the settled fees");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED), 0, "fees settled");
    assert!(expected > without_fees, "bob's payout includes his share of the fees accrued before his claim");
    println!("PERPUP_LAUNCH {{\"instruction\":\"claimWithPosition\",\"burn\":{burn},\"capital\":{cap},\"totalShares\":{tot_sh},\"payout\":{}}}",
        e.bal(&bob.quote) - qb);
    assert_eq!(e.bal(&bob.quote) - qb, expected, "bob's claim with an open position pays exactly his fraction");
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_SHARES), held - burn);
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_PENDING_SHARES), 0, "no pending withdrawal");

    // The publisher disappears: no feed update, no crank. A claim needing alignment is refused (stale feed); after
    // the 2,667-slot staleness limit anyone winds the market down and Carol claims without any PerpUp service.
    e.advance(MARKET_MAX_STALENESS_SLOTS + 1, 1_000);
    let c_shares = e.bal(&carol.shares);
    let claim = ix_claim(&e, &carol, &c, &m, c_shares, 1, Some(&ev));
    e.err_raw(claim, &[&carol.kp], STALE_CLAIM_ERROR, "a claim needing a fresh price while the publisher is gone");
    let ix = ix_start_wind_down(e.core, m.market, stranger.pubkey());
    e.ok(ix, &[&stranger]);
    // Upstream exit path without any PerpUp service: anyone clears the dead legs (op 13), resolves the market after
    // its exit window and settles each portfolio (the trader's and the vault's), which frees the vault's margin.
    let ix = ix_clear_dead_leg(e.core, e.dex, m.market, tpfl);
    e.ok(ix, &[]);
    let ix = ix_clear_dead_leg(e.core, e.dex, m.market, m.portfolio);
    e.ok(ix, &[]);
    e.advance(MARKET_EXIT_WINDOW_SLOTS + 1, 10);
    let ix = ix_resolve_market(e.core, e.dex, m.market);
    e.ok(ix, &[]);
    // ClearDeadLeg already settled both legs; ClaimResolved then finds no leg (upstream legNotFound, 125).
    for pfl in [tpfl, m.portfolio] {
        let r = e.try_send(&[ix_claim_resolved(e.core, e.dex, m.market, pfl)], &[]).expect_err("legs already settled");
        assert!(r.contains("Custom(125)"), "ClaimResolved after ClearDeadLeg: upstream legNotFound, got {r}");
    }
    let (supply, held, tot_sh) = (e.supply(&c), read_u64(&e.svm, &m.receipt, PVR_SHARES), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let cap = pfl_total_capital(&e.svm, &m.portfolio);
    let burn = if c_shares == supply { held } else { md(c_shares, held, supply) };
    let expected = md(burn, cap, tot_sh);
    let qc = e.bal(&carol.quote);
    let claim = ix_claim(&e, &carol, &c, &m, c_shares, expected, Some(&ev));
    let res = e.try_send(&[claim], &[&carol.kp]);
    println!("PERPUP_LAUNCH {{\"instruction\":\"claimAfterResolution\",\"result\":\"{}\"}}",
        match &res { Ok(_) => "ok".to_string(), Err(e) => e.chars().take(120).collect() });
    res.unwrap_or_else(|err| panic!("claim after resolution failed: {err}"));
    assert_eq!(e.bal(&carol.quote) - qc, expected, "carol's claim after wind-down and resolution pays exactly her fraction");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_PENDING_SHARES), 0, "no pending withdrawal");
}

#[test]
fn launch_graduate_from_reopened_open_curve() {
    let mut e = Env::new();
    let c = opened(&mut e, [14u8; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(&mut e, &u, &c);
    assert_eq!(e.phase(&c), 1);
    e.advance(10, REOPEN_DELAY_SECONDS as i64);
    let ix = ix_reopen(&e, &c);
    e.ok(ix, &[]);
    assert_eq!((e.phase(&c), e.cu64(&c, OFF_RESERVE)), (0, TARGET_NET), "open at the target after a reopen");
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let dex_before = e.bal(&e.dex_vault);
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    send_graduate(&mut e, &caller, ix).unwrap_or_else(|err| panic!("graduate from a reopened curve failed: {err}"));
    assert_eq!(e.phase(&c), 2);
    assert_eq!((e.bal(&c.escrow), e.bal(&e.dex_vault) - dex_before), (0, TARGET_NET));
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_SHARES), TARGET_NET - 1_000);
    // The holder exits completely from the flat vault.
    let shares = e.bal(&u.shares);
    let held = read_u64(&e.svm, &m.receipt, PVR_SHARES);
    let expected = md(held, TARGET_NET, read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let q0 = e.bal(&u.quote);
    let ix = ix_claim(&e, &u, &c, &m, shares, expected, None);
    e.ok(ix, &[&u.kp]);
    assert_eq!(e.bal(&u.quote) - q0, expected, "the last holder redeems the whole receipt");
    assert_eq!(e.supply(&c), 0);
}

/// Opens a curve, fills it with one buyer and graduates it at evidence prices `pa`, `pb` (feed at their mean).
fn graduated(e: &mut Env, mint: [u8; 32], pa: u64, pb: u64) -> (Curve, Migration, Evidence, User) {
    let c = opened(e, mint);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(e, &u, &c);
    let m = migration_for(e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(e, &c, pa, pb, 0);
    let ix = ix_graduate(e, caller.pubkey(), &c, &m, &ev);
    send_graduate(e, &caller, ix).unwrap_or_else(|err| panic!("graduate failed: {err}"));
    (c, m, ev, u)
}

#[test]
fn launch_claim_with_foreign_pending_withdrawal() {
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [16u8; 32], PRICE_A, PRICE_B);
    // An unrelated LP deposits into the same Vault and requests a withdrawal: its receipt and the Vault's total
    // now carry pending shares that are not the curve's.
    let lp = Keypair::new();
    e.svm.airdrop(&lp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.quote, &lp.pubkey(), 100 * POS_SCALE);
    let lp_rec = Keypair::new();
    create_prog_acc_at(&mut e.svm, lp_rec.pubkey(), &e.vault_prog, PV_REC_SIZE);
    let ix = with_fresh_pv_receipt(ix_deposit_pv(e.vault_prog, m.vault, lp_rec.pubkey(), lp.pubkey(), lp_tok, e.dex, m.portfolio,
        e.quote, e.dex_vault, TOKEN_PROGRAM_ID, e.core, 100 * POS_SCALE));
    e.ok(ix, &[&lp, &lp_rec]);
    let lp_shares = read_u64(&e.svm, &lp_rec.pubkey(), PVR_SHARES);
    let ix = ix_request_withdraw_pv(e.vault_prog, m.vault, lp_rec.pubkey(), lp.pubkey(), m.portfolio, e.core, lp_shares / 2, &[]);
    e.ok(ix, &[&lp]);
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_PENDING_SHARES), lp_shares / 2, "a foreign pending request exists");
    // The curve holder claims half of the shares with the exact expected amount.
    let shares = e.bal(&u.shares) / 2;
    let (supply, held, tot) = (e.supply(&c), read_u64(&e.svm, &m.receipt, PVR_SHARES), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let cap = pfl_total_capital(&e.svm, &m.portfolio);
    let expected = md(md(shares, held, supply), cap, tot);
    let q0 = e.bal(&u.quote);
    let ix = ix_claim(&e, &u, &c, &m, shares, expected, None);
    e.ok(ix, &[&u.kp]);
    assert_eq!(e.bal(&u.quote) - q0, expected, "claim succeeds exactly despite the foreign pending request");
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_PENDING_WITHDRAW_SHARES), 0, "the curve receipt never pends");
    assert_eq!(read_u64(&e.svm, &m.vault, PV_TOTAL_PENDING_SHARES), lp_shares / 2, "the foreign request is untouched");
}

#[test]
fn launch_dust_rules_and_final_claimant() {
    let mut e = Env::new();
    let c = opened(&mut e, [17u8; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    let d = e.user(0, &c);
    buy_exact(&mut e, &u, &c, 100 * POS_SCALE);
    // A sale whose payout rounds to zero is refused with `dust` and changes nothing.
    let ix = ix_sell(&e, &u, &c, 1, 0);
    e.err(ix, &[&u.kp], E_DUST, "sale of one share atom");
    fill(&mut e, &u, &c);
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    send_graduate(&mut e, &caller, ix).unwrap();
    // D holds 200 share atoms: its pro-rata vault share rounds to zero while others hold shares.
    let ix = Instruction { program_id: TOKEN_PROGRAM_ID, data: { let mut v = vec![3u8]; v.extend_from_slice(&200u64.to_le_bytes()); v },
        accounts: vec![AccountMeta::new(u.shares, false), AccountMeta::new(d.shares, false), AccountMeta::new_readonly(u.kp.pubkey(), true)] };
    e.ok(ix, &[&u.kp]);
    assert_eq!(md(200, read_u64(&e.svm, &m.receipt, PVR_SHARES), e.supply(&c)), 0, "200 atoms are dust while others hold");
    let ix = ix_claim(&e, &d, &c, &m, 200, 0, None);
    e.err(ix, &[&d.kp], E_DUST, "dust claim");
    // U exits; D is then the final claimant and redeems every remaining receipt share.
    let all_u = e.bal(&u.shares);
    let ix = ix_claim(&e, &u, &c, &m, all_u, 1, None);
    e.ok(ix, &[&u.kp]);
    let held = read_u64(&e.svm, &m.receipt, PVR_SHARES);
    assert!(held > 0);
    let expected = md(held, pfl_total_capital(&e.svm, &m.portfolio), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let ix = ix_claim(&e, &d, &c, &m, 200, expected, None);
    e.ok(ix, &[&d.kp]);
    assert_eq!(e.bal(&d.quote), expected, "the final claimant receives the whole remaining receipt");
    assert!(expected > 0);
    assert_eq!(e.supply(&c), 0);
}

#[test]
fn launch_treasury_with_close_authority_refused() {
    let mut e = Env::new();
    let c = opened(&mut e, [18u8; 32]);
    let u = e.user(100 * POS_SCALE, &c);
    // Classic SPL layout: close_authority COption<Pubkey> at 129..165 (tag 129..133, key 133..165).
    let mut data = make_spl_token_account(&e.quote, &Address::from(TREASURY_OWNER_ID), 0);
    data[129..133].copy_from_slice(&1u32.to_le_bytes());
    data[133..165].copy_from_slice(Keypair::new().pubkey().as_ref());
    let closable = Keypair::new().pubkey();
    e.svm.set_account(closable, Account { lamports: 10_000_000, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let mut ix = ix_buy(&e, &u, &c, POS_SCALE, 1);
    ix.accounts[7].pubkey = closable;
    e.err(ix, &[&u.kp], E_BAD_ACCOUNT, "treasury account with a close authority");
}

#[test]
fn launch_price_boundaries_and_feed_confidence() {
    let mut e = Env::new();
    // Price 1 (E6): derived quantity caps exceed upstream MAX_OI and are clamped to it; Graduate succeeds.
    let (_c, m, _ev, _u) = graduated(&mut e, [19u8; 32], 1, 1);
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MAX_OI), 10_000_000_000_000, "maxOi clamped to upstream MAX_OI");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MARK_PRICE), 1);
    // Upstream MAX_PRICE: Graduate succeeds with positive caps.
    let top = 1_000_000_000_000u64;
    let (_c, m, _ev, _u) = graduated(&mut e, [20u8; 32], top, top);
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MAX_OI), md(MARKET_MAX_OI_NOTIONAL, POS_SCALE, top));
    // Above MAX_PRICE, and a feed whose confidence the adapter or matcher would reject: refused, nothing changes.
    let c = opened(&mut e, [21u8; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(&mut e, &u, &c);
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    // A price above upstream MAX_PRICE never reaches a record: FEED refuses to write it (badPrice 1009).
    e.advance(1, 1);
    let payer = e.payer.insecure_clone();
    let high = Obs { conf: 0, ..Obs::new(e.feed_owner, c.mint, 0, top + 1, e.slot, e.ts) };
    let err = send_ixs_try(&mut e.svm, &observe_ixs(&high, &feed_publisher(), payer.pubkey()), &payer, &[&payer]).unwrap_err();
    assert!(err.contains("Custom(1009)"), "FEED refuses a price above MAX_PRICE: {err}");
    assert!(e.svm.get_account(&record_address(&e.feed_owner, &c.mint, FEED_VENUES[0].0)).is_none(), "no record written");
    // Confidence: FEED's bound (evidence.maxConfBps, at or below the adapter and matcher bounds) means a feed
    // upstream would reject is never written: one atom beyond it is refused by FEED itself (1015); the bound
    // itself graduates.
    let band = md(PRICE_MEAN, FEED_MAX_CONF_BPS, BPS);
    assert!(band <= md(PRICE_MEAN, ADAPTER_MAX_CONF_BPS.min(MATCHER_MAX_CONF_BPS), BPS));
    e.advance(1, 1);
    let err = publish_two_venues(&mut e.svm, e.feed_owner, &payer, c.mint, PRICE_MEAN, PRICE_MEAN, band + 1, e.slot, e.ts).unwrap_err();
    assert!(err.contains(&format!("Custom({E_FEED_WIDE_CONFIDENCE})")), "FEED refuses confidence beyond the bound: {err}");
    let wide = publish(&mut e, &c, PRICE_MEAN, PRICE_MEAN, band, 0);
    assert_eq!(read_u64(&e.svm, &wide.feed, 81), band, "FEED-written feed confidence at the bound");
    assert_eq!(wide.feed, feed_address(&e.feed_owner, &c.mint), "one market feed per mint");
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &wide);
    send_graduate(&mut e, &caller, ix).unwrap_or_else(|err| panic!("graduate at the confidence bound failed: {err}"));
    let _ = E_BAD_AMOUNT;
}

/// Sets bit 0 (accept a zero payout) in a Sell or Claim instruction.
fn accept_zero(mut ix: Instruction) -> Instruction {
    *ix.data.last_mut().unwrap() = 1;
    ix
}

/// Every claim order of three dust holders, after the large holder has left: each of the first two can leave by
/// opting in to a zero payout, and the last sweeps the whole receipt; nobody needs another holder's cooperation.
#[test]
fn launch_three_dust_holders_every_order() {
    let orders: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    for (k, order) in orders.iter().enumerate() {
        let mut e = Env::new();
        let (c, m, _ev, u) = graduated(&mut e, [40 + k as u8; 32], PRICE_A, PRICE_B);
        let dust: Vec<User> = (0..3).map(|_| e.user(0, &c)).collect();
        for (i, d) in dust.iter().enumerate() {
            let amount = 10 * (i as u64 + 1);
            let ix = Instruction { program_id: TOKEN_PROGRAM_ID, data: { let mut v = vec![3u8]; v.extend_from_slice(&amount.to_le_bytes()); v },
                accounts: vec![AccountMeta::new(u.shares, false), AccountMeta::new(d.shares, false), AccountMeta::new_readonly(u.kp.pubkey(), true)] };
            e.ok(ix, &[&u.kp]);
        }
        let all_u = e.bal(&u.shares);
        let ix = ix_claim(&e, &u, &c, &m, all_u, 1, None);
        e.ok(ix, &[&u.kp]);
        for (step, &i) in order.iter().enumerate() {
            let d = &dust[i];
            let amount = e.bal(&d.shares);
            let (supply, held) = (e.supply(&c), read_u64(&e.svm, &m.receipt, PVR_SHARES));
            if step < 2 {
                let share = md(amount, held, supply);
                if step == 0 { assert_eq!(share, 0, "order {order:?}: the first holder holds dust"); }
                if share == 0 {
                    // Dust: refused without the opt-in; with it the holder leaves, the receipt is untouched.
                    let ix = ix_claim(&e, d, &c, &m, amount, 0, None);
                    e.err(ix, &[&d.kp], E_DUST, "dust claim without the opt-in");
                    let ix = accept_zero(ix_claim(&e, d, &c, &m, amount, 0, None));
                    e.ok(ix, &[&d.kp]);
                    assert_eq!((e.bal(&d.shares), e.bal(&d.quote)), (0, 0), "opted-in dust holder left with nothing");
                    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_SHARES), held, "the receipt is untouched");
                } else {
                    // After an earlier exit the holding is no longer dust: an ordinary exact claim.
                    let expected = md(share, pfl_total_capital(&e.svm, &m.portfolio), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
                    let ix = ix_claim(&e, d, &c, &m, amount, expected, None);
                    e.ok(ix, &[&d.kp]);
                    assert_eq!(e.bal(&d.quote), expected);
                }
            } else {
                assert_eq!(amount, supply, "the last holder holds the whole supply");
                let expected = md(held, pfl_total_capital(&e.svm, &m.portfolio), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
                let ix = ix_claim(&e, d, &c, &m, amount, expected, None);
                e.ok(ix, &[&d.kp]);
                assert!(expected > 0);
                assert_eq!(e.bal(&d.quote), expected, "order {order:?}: the last holder sweeps the receipt");
                assert_eq!(e.supply(&c), 0);
            }
        }
    }
}

/// While Open, a sale that pays zero is refused unless the seller opts in; then the shares burn for nothing.
#[test]
fn launch_dust_sale_opt_in() {
    let mut e = Env::new();
    let c = opened(&mut e, [50u8; 32]);
    let u = e.user(100 * POS_SCALE, &c);
    buy_exact(&mut e, &u, &c, 10 * POS_SCALE);
    let (s0, r0, q0) = (e.bal(&u.shares), e.cu64(&c, OFF_RESERVE), e.bal(&u.quote));
    let ix = ix_sell(&e, &u, &c, 1, 0);
    e.err(ix, &[&u.kp], E_DUST, "zero-payout sale without the opt-in");
    let ix = accept_zero(ix_sell(&e, &u, &c, 1, 0));
    e.ok(ix, &[&u.kp]);
    assert_eq!((e.bal(&u.shares), e.cu64(&c, OFF_RESERVE), e.bal(&u.quote)), (s0 - 1, r0, q0));
}

#[test]
fn launch_retired_opcodes_rejected() {
    let mut e = Env::new();
    let c = opened(&mut e, [51u8; 32]);
    let u = e.user(100 * POS_SCALE, &c);
    for op in [2u8, 4u8, 8u8] {
        let mut ix = ix_buy(&e, &u, &c, POS_SCALE, 1);
        ix.data[0] = op;
        let before = snapshot(&e, &[ix.clone()]);
        let r = e.try_send(&[ix], &[&u.kp]).expect_err("retired opcode");
        assert!(r.contains("InvalidInstructionData"), "op {op}: {r}");
        assert_unchanged(&e, &before, &e.payer.pubkey(), "retired opcode");
    }
}

/// A look-alike of an account: same lamports, data and owner at a fresh address; executables are replaced by
/// another loaded program; a signer becomes a non-signing look-alike. An account owned by the Launch can only be
/// created by the Launch, so its look-alike is another genuine curve (`alt_curve`), never a forged copy.
fn look_alike(e: &mut Env, meta: &AccountMeta, alt_curve: Address) -> AccountMeta {
    let key = Keypair::new().pubkey();
    match e.svm.get_account(&meta.pubkey) {
        Some(acc) if acc.owner == e.launch => {
            return AccountMeta { pubkey: alt_curve, is_signer: false, is_writable: meta.is_writable };
        }
        Some(acc) if acc.executable => {
            e.svm.add_program(key, &launch_elf("oracle_amm_matcher.so")).unwrap();
        }
        Some(acc) => { e.svm.set_account(key, acc).unwrap(); }
        None => {}
    }
    AccountMeta { pubkey: key, is_signer: false, is_writable: meta.is_writable }
}

/// For every account index not in `free`: a look-alike and a duplicate of another account must be rejected, with
/// every writable account byte-identical. `free` lists indices where any account of the right kind is the
/// caller's choice (its own token accounts, the treasury's or recipient's other token accounts).
fn probe_accounts(e: &mut Env, base: &[Instruction], at: usize, signers: &[&Keypair], free: &[usize], skip: &[usize], label: &str) {
    let alt_curve = e.alt_curve;
    let n = base[at].accounts.len();
    for i in 0..n {
        if free.contains(&i) || skip.contains(&i) { continue; }
        let substitute = look_alike(e, &base[at].accounts[i], alt_curve);
        let mut cases = vec![("look-alike".to_string(), substitute)];
        // Every other account of the instruction as a duplicate partner.
        for other in (0..n).filter(|&j| j != i) {
            cases.push((format!("duplicate of {other}"),
                AccountMeta { pubkey: base[at].accounts[other].pubkey, is_signer: false, ..base[at].accounts[i].clone() }));
        }
        for (kind, meta) in cases {
            let mut ixs = base.to_vec();
            ixs[at].accounts[i] = meta;
            let before = snapshot(e, &ixs);
            // Only keypairs that still sign in the altered message may sign it.
            let signing: Vec<&Keypair> = signers.iter().copied()
                .filter(|k| ixs.iter().any(|ix| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey()))).collect();
            let r = e.try_send(&ixs, &signing);
            assert!(r.is_err(), "{label}: {kind} at account {i} was accepted");
            assert_unchanged(e, &before, &e.payer.pubkey(), &format!("{label}: {kind} at {i}"));
        }
    }
}

#[test]
fn launch_account_substitution_and_duplicates() {
    let mut e = Env::new();
    // A second genuine curve that moves through the same phases as the probed one: the look-alike for the curve
    // state account is always in the same phase, so a rejection is due to the binding, not to the phase.
    let alt = opened(&mut e, [59u8; 32]);
    let alt_user = e.user(1_000 * POS_SCALE, &alt);
    buy_exact(&mut e, &alt_user, &alt, 10 * POS_SCALE);
    e.alt_curve = alt.curve;
    // Open (fake Rent included: index 7).
    let c = curve_for(&e, [52u8; 32]);
    let opener = Keypair::new();
    e.svm.airdrop(&opener.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_open(&e, opener.pubkey(), &c);
    probe_accounts(&mut e, &[ix.clone()], 0, &[&opener], &[], &[], "Open");
    e.ok(ix, &[&opener]);
    // Buy and Sell: the buyer's own share and quote accounts and the treasury's token account are the caller's
    // choice (indices 3, 6, 7).
    let u = e.user(1_000 * POS_SCALE, &c);
    let ix = ix_buy(&e, &u, &c, 10 * POS_SCALE, 1);
    probe_accounts(&mut e, &[ix.clone()], 0, &[&u.kp], &[3, 6, 7], &[], "Buy");
    e.ok(ix, &[&u.kp]);
    let ix = ix_sell(&e, &u, &c, 1_000_000, 1);
    probe_accounts(&mut e, &[ix], 0, &[&u.kp], &[3, 6, 7], &[], "Sell");
    fill(&mut e, &u, &c);
    fill(&mut e, &alt_user, &alt);
    // Reopen (one account): any frozen curve is the caller's choice, so its only probe is a non-curve account.
    e.advance(10, REOPEN_DELAY_SECONDS as i64);
    let ix = ix_reopen(&e, &c);
    let mut fake = ix.clone();
    fake.accounts[0].pubkey = c.escrow;
    let before = snapshot(&e, &[fake.clone()]);
    assert!(e.try_send(&[fake], &[]).is_err(), "Reopen of a non-curve account");
    assert_unchanged(&e, &before, &e.payer.pubkey(), "Reopen of a non-curve account");
    e.ok(ix, &[]);
    let ix = ix_reopen(&e, &alt);
    e.ok(ix, &[]);
    assert_eq!((e.phase(&c), e.phase(&alt)), (0, 0), "both open at the target");
    // Graduate, sent as a legacy transaction with a compute-unit limit (LiteSVM does not enforce the packet
    // size). Fake Rent is index 25. The evidence accounts (22 to 24) belong to the FEED work and are skipped here.
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    probe_accounts(&mut e, &[compute_limit_ix(GRADUATE_CU_LIMIT), ix.clone()], 1, &[&caller], &[], &[22, 23, 24], "Graduate");
    e.try_send(&[compute_limit_ix(GRADUATE_CU_LIMIT), ix], &[&caller]).unwrap_or_else(|err| panic!("graduate: {err}"));
    let alt_m = migration_for(&e, &alt);
    let alt_ev = fresh_evidence(&mut e, &alt, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, caller.pubkey(), &alt, &alt_m, &alt_ev);
    e.try_send(&[compute_limit_ix(GRADUATE_CU_LIMIT), ix], &[&caller]).unwrap_or_else(|err| panic!("alt graduate: {err}"));
    assert_eq!((e.phase(&c), e.phase(&alt)), (2, 2), "both graduated");
    // Claim from a flat vault: the holder's quote account (4), the splitter escrow (18, any recipient-owned
    // escrow) and the treasury token account (19) are the caller's choice; the holder's share account (3) too.
    let all = e.bal(&u.shares);
    let ix = ix_claim(&e, &u, &c, &m, all / 2, 1, None);
    probe_accounts(&mut e, &[ix.clone()], 0, &[&u.kp], &[3, 4, 18, 19], &[], "Claim");
    e.ok(ix, &[&u.kp]);
}

/// Escrow prefunding: lamports sent in advance to the escrow, share mint and every Graduate PDA (including the
/// splitter escrow) block nothing.
#[test]
fn launch_prefunded_pdas_do_not_block() {
    let mut e = Env::new();
    let c = curve_for(&e, [53u8; 32]);
    let rent0 = e.svm.minimum_balance_for_rent_exemption(0);
    for k in [c.escrow, c.shares] { e.svm.airdrop(&k, rent0).unwrap(); }
    let opener = Keypair::new();
    e.svm.airdrop(&opener.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_open(&e, opener.pubkey(), &c);
    e.ok(ix, &[&opener]);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(&mut e, &u, &c);
    let m = migration_for(&e, &c);
    for k in [m.market, m.adapter, m.vault, m.portfolio, m.ctx, m.receipt, m.vault_fee, m.split_escrow] {
        e.svm.airdrop(&k, rent0).unwrap();
    }
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    send_graduate(&mut e, &caller, ix).unwrap_or_else(|err| panic!("graduate with prefunded PDAs: {err}"));
    assert_eq!(e.phase(&c), 2);
}

/// After fees accrue: a claim whose minimum is not met rolls back the fee settlement too (all writable bytes
/// unchanged); a splitter failure (a treasury account not owned by the treasury) aborts the whole claim; the holder
/// recovers by retrying with the canonical accounts.
#[test]
fn launch_claim_rollback_and_splitter_failure() {
    let mut e = Env::new();
    let (c, m, ev, u) = graduated(&mut e, [54u8; 32], PRICE_A, PRICE_B);
    e.advance(2, 1);
    refresh_feed(&mut e, &c, PRICE_MEAN);
    let crank = Instruction { program_id: e.adapter, data: vec![1], accounts: vec![
        AccountMeta::new_readonly(m.adapter, false), AccountMeta::new(m.market, false), AccountMeta::new_readonly(ev.feed, false),
        AccountMeta::new_readonly(m.oracle, false), AccountMeta::new_readonly(e.core, false)] };
    e.ok(crank.clone(), &[]);
    let trader = Keypair::new();
    e.svm.airdrop(&trader.pubkey(), 1_000_000_000).unwrap();
    let ttok = create_tok_acc(&mut e.svm, &e.quote, &trader.pubkey(), 100 * POS_SCALE);
    let tpfl = create_prog_acc(&mut e.svm, &e.core, PFL_SIZE);
    let ix = ix_init_portfolio(e.core, e.dex, tpfl, trader.pubkey());
    e.ok(ix, &[&trader]);
    let ix = ix_deposit_collateral(e.core, e.dex, tpfl, trader.pubkey(), ttok, e.quote, e.dex_vault, TOKEN_PROGRAM_ID, 50 * POS_SCALE);
    e.ok(ix, &[&trader]);
    let qty = md(POS_SCALE, POS_SCALE, PRICE_MEAN) * 5;
    let ix = ix_trade_with_matcher(e.core, e.dex, m.market, tpfl, trader.pubkey(), m.portfolio, e.matcher, m.ctx, Some(ev.feed),
        4, true, qty, PRICE_MEAN * 102 / 100);
    e.ok(ix, &[&trader]);
    let fees = read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED);
    assert!(fees > 0);
    e.advance(1, 1);
    refresh_feed(&mut e, &c, PRICE_MEAN);
    let refresh = ix_refresh_leg(e.core, e.dex, m.market, m.portfolio, false);
    e.try_send(&[crank, refresh], &[]).unwrap();
    let shares = e.bal(&u.shares) / 2;
    let (supply, held, tot) = (e.supply(&c), read_u64(&e.svm, &m.receipt, PVR_SHARES), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let to_treasury = md(fees, SPLITTER_TREASURY_BPS, BPS);
    let expected = md(md(shares, held, supply), pfl_total_capital(&e.svm, &m.portfolio) + fees - to_treasury, tot);
    // Minimum one atom above the payout: refused after the settlement ran, so the settlement rolls back.
    let ix = ix_claim(&e, &u, &c, &m, shares, expected + 1, Some(&ev));
    e.err(ix, &[&u.kp], 903, "claim below its minimum after fee settlement");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED), fees, "fees still accrued after the rollback");
    // A treasury token account of another owner: the splitter refuses (808) and the whole claim aborts.
    let wrong = create_tok_acc(&mut e.svm, &e.quote, &Keypair::new().pubkey(), 0);
    let mut ix = ix_claim(&e, &u, &c, &m, shares, 1, Some(&ev));
    ix.accounts[19].pubkey = wrong;
    e.err(ix, &[&u.kp], 808, "claim with a treasury account the splitter rejects");
    // Recovery: the same claim with the canonical accounts pays exactly.
    let q0 = e.bal(&u.quote);
    let ix = ix_claim(&e, &u, &c, &m, shares, expected, Some(&ev));
    e.ok(ix, &[&u.kp]);
    assert_eq!(e.bal(&u.quote) - q0, expected);
}

/// The publisher disappears with three portfolios holding legs and non-zero PnL: anyone winds the market down,
/// clears every leg, resolves; ClaimResolved finds nothing left (asserted); PnL moved between the portfolios is
/// zero-sum; the curve holder then claims exactly, with no PerpUp service.
#[test]
fn launch_disappearance_with_pnl_and_three_portfolios() {
    let mut e = Env::new();
    let (c, m, ev, u) = graduated(&mut e, [55u8; 32], PRICE_A, PRICE_B);
    let crank = |e: &Env| Instruction { program_id: e.adapter, data: vec![1], accounts: vec![
        AccountMeta::new_readonly(m.adapter, false), AccountMeta::new(m.market, false), AccountMeta::new_readonly(ev.feed, false),
        AccountMeta::new_readonly(m.oracle, false), AccountMeta::new_readonly(e.core, false)] };
    e.advance(2, 1);
    refresh_feed(&mut e, &c, PRICE_MEAN);
    let ix = crank(&e);
    e.ok(ix, &[]);
    let mut traders = Vec::new();
    for long in [true, true] {
        let t = Keypair::new();
        e.svm.airdrop(&t.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut e.svm, &e.quote, &t.pubkey(), 100 * POS_SCALE);
        let pfl = create_prog_acc(&mut e.svm, &e.core, PFL_SIZE);
        let ix = ix_init_portfolio(e.core, e.dex, pfl, t.pubkey());
        e.ok(ix, &[&t]);
        let ix = ix_deposit_collateral(e.core, e.dex, pfl, t.pubkey(), tok, e.quote, e.dex_vault, TOKEN_PROGRAM_ID, 50 * POS_SCALE);
        e.ok(ix, &[&t]);
        let qty = md(POS_SCALE, POS_SCALE, PRICE_MEAN) * 3;
        let ix = ix_trade_with_matcher(e.core, e.dex, m.market, pfl, t.pubkey(), m.portfolio, e.matcher, m.ctx, Some(ev.feed),
            4, long, qty, PRICE_MEAN * 102 / 100);
        e.ok(ix, &[&t]);
        traders.push(pfl);
    }
    // The price rises 0.5 % before the publisher goes silent: longs gain, the vault (short) loses.
    let up = PRICE_MEAN + md(PRICE_MEAN, 50, BPS);
    e.advance(1, 1);
    refresh_feed(&mut e, &c, up);
    let ix = crank(&e);
    e.ok(ix, &[]);
    assert!(read_u64(&e.svm, &m.market, MKT_MARK_PRICE) > PRICE_MEAN, "mark moved up (clamped by the move limit)");
    let pfls = [traders[0], traders[1], m.portfolio];
    let before: Vec<u64> = pfls.iter().map(|p| pfl_total_capital(&e.svm, p)).collect();
    // Publisher gone: past the staleness limit anyone winds down, clears all three legs and resolves.
    e.advance(MARKET_MAX_STALENESS_SLOTS + 1, 1_000);
    let stranger = Keypair::new();
    e.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_start_wind_down(e.core, m.market, stranger.pubkey());
    e.ok(ix, &[&stranger]);
    for p in pfls {
        let ix = ix_clear_dead_leg(e.core, e.dex, m.market, p);
        e.ok(ix, &[]);
    }
    e.advance(MARKET_EXIT_WINDOW_SLOTS + 1, 10);
    let ix = ix_resolve_market(e.core, e.dex, m.market);
    e.ok(ix, &[]);
    // ClaimResolved per portfolio: recorded and asserted; a second call on the same portfolio finds nothing.
    let outcome = |r: Result<u64, String>| match r { Ok(_) => "ok".to_string(),
        Err(e) => e.split("Custom(").nth(1).map(|t| t.split(')').next().unwrap_or("?").to_string()).unwrap_or(e) };
    let mut first = Vec::new();
    for p in pfls {
        let r = e.try_send(&[ix_claim_resolved(e.core, e.dex, m.market, p)], &[]);
        first.push(outcome(r));
        let again = e.try_send(&[ix_claim_resolved(e.core, e.dex, m.market, p)], &[]).expect_err("second ClaimResolved");
        assert!(again.contains("Custom(125)"), "a second ClaimResolved finds no leg (125), got {again}");
    }
    println!("PERPUP_LAUNCH {{\"instruction\":\"claimResolved\",\"results\":{first:?}}}");
    assert_eq!(first, CLAIM_RESOLVED_OUTCOME, "ClaimResolved outcome per portfolio (trader, trader, vault)");
    let after: Vec<u64> = pfls.iter().map(|p| pfl_total_capital(&e.svm, p)).collect();
    let delta: Vec<i128> = before.iter().zip(&after).map(|(b, a)| *a as i128 - *b as i128).collect();
    println!("PERPUP_LAUNCH {{\"instruction\":\"disappearancePnl\",\"traderDelta\":[{},{}],\"vaultDelta\":{}}}", delta[0], delta[1], delta[2]);
    assert!(delta[0] > 0 && delta[1] > 0 && delta[2] < 0, "longs gained, the vault lost: {delta:?}");
    // Exact deltas (trader, trader, vault), pinned from the measured run: each long gains 11,099 atoms, the vault
    // (short 2 × 29,940 quantity units) loses 22,200; 2 atoms of rounding stay in the market.
    assert_eq!(delta, vec![11_099, 11_099, -22_200], "portfolio deltas after resolution");
    // The curve holder exits completely without any PerpUp service; the claim first settles the trading fees the
    // two opening trades accrued (80 % to the vault's capital).
    let all = e.bal(&u.shares);
    let held = read_u64(&e.svm, &m.receipt, PVR_SHARES);
    let fees = read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED);
    assert!(fees > 0);
    let cap = pfl_total_capital(&e.svm, &m.portfolio) + fees - md(fees, SPLITTER_TREASURY_BPS, BPS);
    let expected = md(held, cap, read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let q0 = e.bal(&u.quote);
    let ix = ix_claim(&e, &u, &c, &m, all, expected, Some(&ev));
    e.ok(ix, &[&u.kp]);
    assert_eq!(e.bal(&u.quote) - q0, expected);
    assert_eq!(e.supply(&c), 0);
}

/// Real SPL Token instructions on a holder-owned account: Approve (delegate) and SetAuthority (close authority).
fn spl_approve(account: Address, owner: Address, delegate: Address) -> Instruction {
    let mut data = vec![4u8];
    data.extend_from_slice(&1u64.to_le_bytes());
    Instruction { program_id: TOKEN_PROGRAM_ID, data, accounts: vec![AccountMeta::new(account, false),
        AccountMeta::new_readonly(delegate, false), AccountMeta::new_readonly(owner, true)] }
}

fn spl_set_close_authority(account: Address, owner: Address, new_authority: Address) -> Instruction {
    let mut data = vec![6u8, 3u8, 1u8];
    data.extend_from_slice(new_authority.as_ref());
    Instruction { program_id: TOKEN_PROGRAM_ID, data, accounts: vec![AccountMeta::new(account, false), AccountMeta::new_readonly(owner, true)] }
}

/// Caller-selected token accounts: wrong mint, wrong authority, delegate or close authority set through the real
/// token program, and aliasing with Launch accounts are rejected with every writable account unchanged.
#[test]
fn launch_caller_token_accounts_negative() {
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [60u8; 32], PRICE_A, PRICE_B);
    let other = e.user(10 * POS_SCALE, &c);
    let shares = e.bal(&u.shares) / 4;
    let try_claim = |e: &mut Env, ix: Instruction, signers: &[&Keypair], label: &str| {
        let before = snapshot(e, &[ix.clone()]);
        let r = e.try_send(&[ix], signers);
        assert!(r.is_err(), "{label}: accepted");
        assert_unchanged(e, &before, &e.payer.pubkey(), label);
        r.err().unwrap()
    };
    // Wrong mint, isolated from aliasing: a separate, holder-owned account of the share mint as quote account.
    let wrong_mint = create_tok_acc(&mut e.svm, &c.shares, &u.kp.pubkey(), 0);
    let mut ix = ix_claim(&e, &u, &c, &m, shares, 1, None);
    ix.accounts[4].pubkey = wrong_mint;
    let r = try_claim(&mut e, ix, &[&u.kp], "holder quote of the wrong mint");
    assert!(r.contains("Custom(901)"), "wrong mint refused by the Launch (901), got {r}");
    // Wrong authority, isolated: another owner's share account that holds enough shares; only the authority is wrong.
    let ix = Instruction { program_id: TOKEN_PROGRAM_ID, data: { let mut v = vec![3u8]; v.extend_from_slice(&shares.to_le_bytes()); v },
        accounts: vec![AccountMeta::new(u.shares, false), AccountMeta::new(other.shares, false), AccountMeta::new_readonly(u.kp.pubkey(), true)] };
    e.ok(ix, &[&u.kp]);
    assert_eq!(e.bal(&other.shares), shares, "the other owner's share account is funded");
    let mut ix = ix_claim(&e, &u, &c, &m, shares, 1, None);
    ix.accounts[3].pubkey = other.shares;
    let r = try_claim(&mut e, ix, &[&u.kp], "funded share account of another owner");
    assert!(r.contains("Custom(4)"), "SPL Token refuses the burn (owner mismatch, 4), got {r}");
    // Aliasing: holder quote = dex vault, holder quote = splitter escrow.
    for alias in [e.dex_vault, m.split_escrow] {
        let mut ix = ix_claim(&e, &u, &c, &m, shares, 1, None);
        ix.accounts[4].pubkey = alias;
        try_claim(&mut e, ix, &[&u.kp], "holder quote aliased with a Launch account");
    }
    // Delegate set by a real Approve: the holder quote account is refused (901).
    let q2 = create_tok_acc(&mut e.svm, &e.quote, &u.kp.pubkey(), 0);
    let ix = spl_approve(q2, u.kp.pubkey(), Keypair::new().pubkey());
    e.ok(ix, &[&u.kp]);
    assert_eq!(read_u32(&e.svm, &q2, 72), 1, "delegate COption set at 72");
    let mut ix = ix_claim(&e, &u, &c, &m, shares, 1, None);
    ix.accounts[4].pubkey = q2;
    let r = try_claim(&mut e, ix, &[&u.kp], "holder quote with a delegate");
    assert!(r.contains("Custom(901)"), "{r}");
    // Close authority set by a real SetAuthority: the COption is at 129 and the account is refused (901).
    let q3 = create_tok_acc(&mut e.svm, &e.quote, &u.kp.pubkey(), 0);
    let ix = spl_set_close_authority(q3, u.kp.pubkey(), Keypair::new().pubkey());
    e.ok(ix, &[&u.kp]);
    let raw = e.svm.get_account(&q3).unwrap().data;
    assert_eq!((raw[128], &raw[129..133]), (0, &[1u8, 0, 0, 0][..]), "close_authority COption tag at 129");
    let mut ix = ix_claim(&e, &u, &c, &m, shares, 1, None);
    ix.accounts[4].pubkey = q3;
    let r = try_claim(&mut e, ix, &[&u.kp], "holder quote with a close authority");
    assert!(r.contains("Custom(901)"), "{r}");
    // The holder's ordinary account still works.
    let ix = ix_claim(&e, &u, &c, &m, shares, 1, None);
    e.ok(ix, &[&u.kp]);

    // Buy side (curve 61): buyer shares of the quote mint, buyer quote of another owner, treasury with a delegate,
    // treasury aliased with the escrow, buyer quote aliased with the escrow.
    let c2 = opened(&mut e, [61u8; 32]);
    let b = e.user(100 * POS_SCALE, &c2);
    let other2 = e.user(100 * POS_SCALE, &c2);
    let mut delegated = make_spl_token_account(&e.quote, &Address::from(TREASURY_OWNER_ID), 0);
    delegated[72..76].copy_from_slice(&1u32.to_le_bytes());
    delegated[76..108].copy_from_slice(Keypair::new().pubkey().as_ref());
    let delegated_key = Keypair::new().pubkey();
    e.svm.set_account(delegated_key, Account { lamports: 10_000_000, data: delegated, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    for (index, replacement, label) in [(3usize, b.quote, "buyer shares of the quote mint"), (6, other2.quote, "buyer quote of another owner"),
        (7, delegated_key, "treasury with a delegate"), (7, c2.escrow, "treasury aliased with the escrow"),
        (6, c2.escrow, "buyer quote aliased with the escrow")] {
        let mut ix = ix_buy(&e, &b, &c2, POS_SCALE, 1);
        ix.accounts[index].pubkey = replacement;
        let before = snapshot(&e, &[ix.clone()]);
        assert!(e.try_send(&[ix], &[&b.kp]).is_err(), "{label}: accepted");
        assert_unchanged(&e, &before, &e.payer.pubkey(), label);
    }
}

/// Market closure: after resolution a drained market can be closed by anyone (Core op 19). Fee settlement then
/// has nothing to settle and no market to read; Claim skips it, bound to the curve's own market address, and
/// every remaining holder still claims exactly from the Vault.
#[test]
fn launch_claims_survive_market_closure() {
    let mut e = Env::new();
    let c = opened(&mut e, [62u8; 32]);
    let holders: Vec<User> = (0..3).map(|_| e.user(1_000 * POS_SCALE, &c)).collect();
    buy_exact(&mut e, &holders[0], &c, 100 * POS_SCALE);
    buy_exact(&mut e, &holders[1], &c, 100 * POS_SCALE);
    fill(&mut e, &holders[2], &c);
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    send_graduate(&mut e, &caller, ix).unwrap();
    // Holder 0 claims half while the market is live (settlement runs, nothing accrued).
    let half = e.bal(&holders[0].shares) / 2;
    let ix = ix_claim(&e, &holders[0], &c, &m, half, 1, None);
    e.ok(ix, &[&holders[0].kp]);
    // Publisher gone: wind down, resolve, then a stranger closes the drained market.
    e.advance(MARKET_MAX_STALENESS_SLOTS + 1, 1_000);
    let stranger = Keypair::new();
    e.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_start_wind_down(e.core, m.market, stranger.pubkey());
    e.ok(ix, &[&stranger]);
    e.advance(MARKET_EXIT_WINDOW_SLOTS + 1, 10);
    let ix = ix_resolve_market(e.core, e.dex, m.market);
    e.ok(ix, &[]);
    assert_eq!(read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED), 0, "nothing left to settle");
    let close = Instruction { program_id: e.core, data: vec![19], accounts: vec![AccountMeta::new(m.market, false),
        AccountMeta::new(stranger.pubkey(), true), AccountMeta::new(stranger.pubkey(), true)] };
    e.ok(close, &[&stranger]);
    let gone = e.svm.get_account(&m.market).map(|a| (a.lamports, a.data.len())).unwrap_or((0, 0));
    assert_eq!(gone.0, 0, "the market account is closed");
    // A claim naming another (closed or absent) market instead of the curve's own is refused: the skip cannot be
    // obtained with a caller-chosen account.
    let mut forged = ix_claim(&e, &holders[1], &c, &m, 1_000, 0, None);
    forged.accounts[15].pubkey = Keypair::new().pubkey();
    e.err(forged, &[&holders[1].kp], E_BAD_ACCOUNT, "claim naming a market other than the curve's own");
    // Every remaining holder claims exactly; the last sweeps the receipt.
    let order = [1usize, 0, 2];
    for (k, &i) in order.iter().enumerate() {
        let h = &holders[i];
        let amount = e.bal(&h.shares);
        let (supply, held, tot) = (e.supply(&c), read_u64(&e.svm, &m.receipt, PVR_SHARES), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
        let burn = if amount == supply { held } else { md(amount, held, supply) };
        let expected = md(burn, pfl_total_capital(&e.svm, &m.portfolio), tot);
        let q0 = e.bal(&h.quote);
        let ix = ix_claim(&e, h, &c, &m, amount, expected, None);
        e.ok(ix, &[&h.kp]);
        assert_eq!(e.bal(&h.quote) - q0, expected, "holder {i} after market closure");
        if k == order.len() - 1 { assert_eq!(e.supply(&c), 0); }
    }
}

// Measured with the fixed Launch address (atomic Aggregate + Graduate; publisher transaction of two observations
// and their aggregate). Wire bytes and keys are exact, compute units within GRADUATE_CU_TOLERANCE.
const ATOMIC_GRADUATE_WIRE: usize = 341;
const ATOMIC_GRADUATE_KEYS: usize = 30;
const PUBLISH_TX_WIRE: usize = 1_162;
const ATOMIC_GRADUATE_CU: u64 = 89_913;

/// Graduation liveness against relayed observations. The publisher's transaction is two signed observations and
/// their aggregate; a separately prepared Graduate is invalidated when anyone relays a newer signed observation in
/// between (905), while Aggregate + Graduate in one transaction graduates on whatever records are current. When the
/// feed already is the aggregate of exactly those records, Aggregate is a no-op, so the same transaction works on a
/// retry; a repeated Graduate is refused (900) with nothing changed; disagreeing newer observations refuse the whole
/// transaction (1013) until agreeing ones arrive.
#[test]
fn launch_graduate_atomic_with_aggregate_and_retries() {
    let mut e = Env::new();
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let payer = e.payer.insecure_clone();
    let publisher = feed_publisher();

    // Curve 1: the publisher's transaction (Ed25519, Observe, Ed25519, Observe, Aggregate) fits one packet.
    let c = opened(&mut e, [60u8; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(&mut e, &u, &c);
    let m = migration_for(&e, &c);
    e.advance(1, 1);
    let ev = Evidence { a: record_address(&e.feed_owner, &c.mint, FEED_VENUES[0].0),
        b: record_address(&e.feed_owner, &c.mint, FEED_VENUES[1].0), feed: feed_address(&e.feed_owner, &c.mint) };
    let mut publish = observe_ixs(&Obs::new(e.feed_owner, c.mint, 0, PRICE_A, e.slot, e.ts), &publisher, payer.pubkey());
    publish.extend(observe_ixs(&Obs::new(e.feed_owner, c.mint, 1, PRICE_B, e.slot, e.ts), &publisher, payer.pubkey()));
    publish.push(ix_aggregate(e.feed_owner, payer.pubkey(), ev.feed, ev.a, ev.b));
    let (cu, wire) = send_ixs_ok_measured(&mut e.svm, &publish, &payer, &[&payer]);
    let keys = Message::new(&publish, Some(&payer.pubkey())).account_keys.len();
    println!("PERPUP_LAUNCH {{\"instruction\":\"publishTwoObservationsAndAggregate\",\"format\":\"legacy\",\"wireBytes\":{wire},\"accountKeys\":{keys},\"signatures\":1,\"precompileSignatures\":2,\"cu\":{cu}}}");
    assert!(wire <= PACKET_BYTES, "publisher transaction exceeds the packet: {wire}");
    // A Graduate prepared now, then a relayer relays newer (agreeing) signed observations: refused (905).
    let prepared = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    observe_only(&mut e, &c, PRICE_A, PRICE_B);
    graduate_refused(&mut e, &caller, prepared.clone(), E_BAD_EVIDENCE, "separately prepared Graduate after a relayed observation");
    // The same Graduate behind Aggregate in one transaction graduates on the current records.
    let meas = send_graduate_atomic(&mut e, &caller, prepared, &ev).unwrap_or_else(|err| panic!("atomic graduate: {err}"));
    println!("PERPUP_LAUNCH {{\"instruction\":\"aggregateAndGraduate\",\"format\":\"v0\",\"wireBytes\":{},\"accountKeys\":{},\"lookedUp\":{},\"signatures\":1,\"cu\":{},\"maxInvokeDepth\":{}}}",
        meas.wire, meas.keys, meas.looked_up, meas.cu, meas.depth);
    assert!(meas.wire <= PACKET_BYTES, "atomic graduate exceeds the packet: {}", meas.wire);
    assert_eq!(meas.depth, 4, "Launch -> Vault -> Core -> Token");
    assert_eq!(e.phase(&c), 2, "graduated");
    let fd = e.svm.get_account(&ev.feed).unwrap().data;
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MARK_PRICE), u64::from_le_bytes(fd[73..81].try_into().unwrap()), "born at the aggregate's price");

    // Curve 2: the feed already is the aggregate of exactly these records (someone aggregated first): Aggregate is a
    // no-op and the same atomic transaction graduates. Sent again, it is refused whole (Graduate: 900).
    let c2 = opened(&mut e, [61u8; 32]);
    let u2 = e.user(1_000 * POS_SCALE, &c2);
    fill(&mut e, &u2, &c2);
    let m2 = migration_for(&e, &c2);
    let ev2 = fresh_evidence(&mut e, &c2, PRICE_A, PRICE_B, 0);
    let feed_before = e.svm.get_account(&ev2.feed).unwrap().data;
    let ix = ix_graduate(&e, caller.pubkey(), &c2, &m2, &ev2);
    send_graduate_atomic(&mut e, &caller, ix.clone(), &ev2).unwrap_or_else(|err| panic!("atomic graduate on an existing aggregate: {err}"));
    assert_eq!(e.phase(&c2), 2);
    assert_eq!(e.svm.get_account(&ev2.feed).unwrap().data, feed_before, "Aggregate was a no-op");
    let before = snapshot(&e, &[ix_aggregate(e.feed_owner, caller.pubkey(), ev2.feed, ev2.a, ev2.b), ix.clone()]);
    let err = send_graduate_atomic(&mut e, &caller, ix, &ev2).err().expect("a repeated atomic graduate must fail");
    assert!(err.contains(&format!("InstructionError(2, Custom({E_BAD_STATE}))")), "repeated attempt: {err}");
    assert_unchanged(&e, &before, &caller.pubkey(), "repeated atomic graduate");

    // Curve 3: newer relayed observations disagree: the whole atomic transaction is refused (FEED 1013) and changes
    // nothing; once agreeing observations are relayed, the same transaction graduates.
    let c3 = opened(&mut e, [62u8; 32]);
    let u3 = e.user(1_000 * POS_SCALE, &c3);
    fill(&mut e, &u3, &c3);
    let m3 = migration_for(&e, &c3);
    let ev3 = fresh_evidence(&mut e, &c3, PRICE_A, PRICE_B, 0);
    observe_only(&mut e, &c3, PRICE_A, PRICE_A + md(PRICE_A, PRICE_AGREEMENT_BPS, BPS) + 1);
    let ix = ix_graduate(&e, caller.pubkey(), &c3, &m3, &ev3);
    let before = snapshot(&e, &[ix_aggregate(e.feed_owner, caller.pubkey(), ev3.feed, ev3.a, ev3.b), ix.clone()]);
    let err = send_graduate_atomic(&mut e, &caller, ix.clone(), &ev3).err().expect("disagreeing records must refuse");
    assert!(err.contains(&format!("InstructionError(1, Custom({E_FEED_DISAGREE}))")), "disagreeing records: {err}");
    assert_unchanged(&e, &before, &caller.pubkey(), "atomic graduate on disagreeing records");
    assert_eq!(e.phase(&c3), 1);
    observe_only(&mut e, &c3, PRICE_A, PRICE_B);
    send_graduate_atomic(&mut e, &caller, ix, &ev3).unwrap_or_else(|err| panic!("atomic graduate after recovery: {err}"));
    assert_eq!(e.phase(&c3), 2, "recovered");
    assert_eq!(wire, PUBLISH_TX_WIRE, "publisher transaction wire bytes");
    assert_eq!((meas.wire, meas.keys), (ATOMIC_GRADUATE_WIRE, ATOMIC_GRADUATE_KEYS), "atomic graduate wire bytes and keys");
    assert!(meas.cu.abs_diff(ATOMIC_GRADUATE_CU) <= GRADUATE_CU_TOLERANCE, "atomic graduate CU {} vs {ATOMIC_GRADUATE_CU}", meas.cu);
}

// Regression tests for the security review findings (audit_repro_tests.rs, copied next to this file by
// sources/feed/test.sh): a child module, so that it shares this harness.
#[path = "perpup_audit_repro_tests.rs"]
mod audit_repro;
