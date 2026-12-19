// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// LiteSVM tests of the curve-first-1 trading-fee splitter against the real upstream ELFs (Core, PercolatorVault,
// OracleAmmMatcher, OracleAdapter at the pinned percolator-lean commit) and the splitter ELF that build.sh
// compiled. Copied into percolator-lean's svm-runner by ../../build.sh --test (or ./test.sh) and run there; it
// uses the upstream harness helpers (BoringEnv, ix_* builders). Every amount below is asserted; lines starting
// with PERPUP_FEE_SPLITTER are observations printed in addition.
// The keys compiled into the ELF are passed by the caller: PERPUP_FEE_SPLITTER_TREASURY_OWNER and
// PERPUP_FEE_SPLITTER_VAULT_PROGRAM (the PercolatorVault ELF is loaded at that address).
// Some tests write account bytes directly ("injected"): fee amounts Core cannot produce from one trade (1, 4, 5
// atoms, the largest fee the mint supply admits) and hostile token-account states. Each injection keeps Core's
// dex conservation (assert_dex_invariants) unless the test is about a failing CPI.
use super::*;
use std::str::FromStr;

const SPLITTER_TREASURY_BPS: u128 = 2_000;
const SPLITTER_BPS_DEN: u128 = 10_000;
// Error codes of FeeSplitter.lean (SErr).
const E_BAD_TOKEN_PROGRAM: u32 = 802;
const E_BAD_CORE_PROGRAM: u32 = 803;
const E_BAD_MARKET: u32 = 804;
const E_BAD_VAULT: u32 = 805;
const E_BAD_RECIPIENT: u32 = 806;
const E_BAD_ESCROW: u32 = 807;
const E_BAD_TREASURY: u32 = 808;
// Trade size of the fixture: chosen so the accrued fee is not a multiple of 5 and the rounding rule is exercised.
const TRADE_QTY: u64 = 8 * POS_SCALE + 3;
const DEAD_SHARES: u64 = 1_000;
const PFL_FREE_CAPITAL: usize = 88;
const TOK_AMOUNT: usize = 64;
const MINT_SUPPLY: usize = 36;

fn splitter_elf(name: &str) -> Vec<u8> {
    std::fs::read(crate::repo_root().join("build").join(name)).unwrap_or_else(|e| panic!("build/{name} missing ({e})"))
}

fn env_key(name: &str) -> Address {
    let text = std::env::var(name).unwrap_or_else(|_| panic!("{name} must name the key compiled into the splitter"));
    Address::from_str(&text).unwrap_or_else(|_| panic!("{name} is not a base58 address"))
}

fn treasury_owner() -> Address {
    env_key("PERPUP_FEE_SPLITTER_TREASURY_OWNER")
}

fn vault_program() -> Address {
    env_key("PERPUP_FEE_SPLITTER_VAULT_PROGRAM")
}

fn feed_data(fid: [u8; 32], price_e6: u64, ts: i64, slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    d[40] = 1;
    d[41..73].copy_from_slice(&fid);
    d[73..81].copy_from_slice(&(price_e6 as i64).to_le_bytes());
    d[81..89].copy_from_slice(&50_000u64.to_le_bytes());
    d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    d[93..101].copy_from_slice(&ts.to_le_bytes());
    d[125..133].copy_from_slice(&slot.to_le_bytes());
    d
}

#[derive(Clone, Copy)]
struct Opts {
    /// First LP deposit into the vault, in atoms; 0 leaves the vault without shares (and without matcher).
    lp_deposit: u64,
    /// PercolatorVault `withdrawDelaySlots` (0 = instant withdrawals, > 0 = queued and capped at request time).
    withdraw_delay: u64,
}

const DEFAULT: Opts = Opts { lp_deposit: 900 * POS_SCALE, withdraw_delay: 0 };

struct Fx {
    e: BoringEnv,
    splitter: Address,
    pv_prog: Address,
    amm_prog: Address,
    adp_prog: Address,
    noop_prog: Address,
    pyth_prog: Address,
    fid: [u8; 32],
    feed: Address,
    adp: Address,
    orac: Address,
    mkt: Address,
    vault: Address,
    auth: Address,
    pfl: Address,
    amm: Option<Address>,
    recipient: Address,
    bump: u8,
    escrow: Address,
    treasury: Address,
    lp: Keypair,
    lp_tok: Address,
    lp_rec: Address,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Snap {
    accrued: u64,
    dex_rewards: u64,
    dex_capital: u64,
    dex_balance: u64,
    dex_vault_tok: u64,
    escrow_tok: u64,
    treasury_tok: u64,
    pfl_capital: u64,
    pfl_locked: u64,
    pv_shares: u64,
    lp_shares: u64,
}

impl Fx {
    fn new() -> Self {
        Self::with(DEFAULT)
    }

    fn with(opts: Opts) -> Self {
        let mut e = BoringEnv::new(&splitter_elf("percolator.so"));
        let adp_prog = Address::new_unique();
        let pv_prog = vault_program();
        let amm_prog = Address::new_unique();
        let splitter = Address::new_unique();
        let noop_prog = Address::new_unique();
        e.svm.add_program(adp_prog, &splitter_elf("oracle_adapter.so")).unwrap();
        e.svm.add_program(pv_prog, &splitter_elf("percolator_vault.so")).unwrap();
        e.svm.add_program(amm_prog, &splitter_elf("oracle_amm_matcher.so")).unwrap();
        e.svm.add_program(splitter, &splitter_elf("perpup_fee_splitter.so")).unwrap();
        e.svm.add_program(noop_prog, &splitter_elf("noop.so")).unwrap();

        let pyth_prog = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
        let fid = [0x5au8; 32];
        let mut clock: Clock = e.svm.get_sysvar();
        if clock.unix_timestamp < 1_760_000_000 {
            clock.unix_timestamp = 1_760_000_000;
            e.svm.set_sysvar(&clock);
        }
        let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
        let adp = adp_kp.pubkey();
        let (orac, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let feed = create_prog_acc(&mut e.svm, &pyth_prog, 133);
        e.svm.set_account(feed, Account { lamports: 10_000_000, data: feed_data(fid, 100 * POS_SCALE, clock.unix_timestamp, e.slot), owner: pyth_prog, executable: false, rent_epoch: 0 }).unwrap();

        // The market and vault keys exist before CreateMarket, so the recipient PDA can be its reward recipient.
        let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        let vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
        let vault = vault_kp.pubkey();
        let (recipient, bump) = Address::find_program_address(&[b"fees", mkt.as_ref(), vault.as_ref()], &splitter);
        send_ok(&mut e.svm, ix_create_market_with_reward(e.prog_id, e.dex, mkt, e.mint, orac, e.admin.pubkey(),
            100 * POS_SCALE, 10, 500, 0, 1000, 500, 50, 30, 75, 1_000_000 * POS_SCALE, 1, recipient),
            &e.payer, &[&e.payer, &e.admin]);
        e.markets.push(mkt);
        assert_eq!(read_u64(&e.svm, &mkt, MKT_TRADE_FEE_BPS), 30);
        assert_eq!(e.svm.get_account(&mkt).unwrap().data[MKT_REWARD_RECIPIENT..MKT_REWARD_RECIPIENT + 32], recipient.as_ref()[..]);
        let m_id = read_u64(&e.svm, &mkt, MKT_MARKET_ID);
        let mut ia = vec![0u8; 60];
        ia[1] = orac_bump;
        ia[2] = 1;
        ia[4..12].copy_from_slice(&60u64.to_le_bytes());
        ia[12..20].copy_from_slice(&100u64.to_le_bytes());
        ia[28..60].copy_from_slice(&fid);
        send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
            AccountMeta::new(adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(feed, false),
        ], data: ia }, &e.payer, &[&e.payer, &adp_kp]);

        let lp = Keypair::new();
        e.svm.airdrop(&lp.pubkey(), 1_000_000_000).unwrap();
        let (auth, auth_bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv_prog);
        let pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
        e.portfolios.push(pfl);
        let fee_tok = create_tok_acc(&mut e.svm, &e.mint, &auth, 0);
        let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp.pubkey(), 10_000 * POS_SCALE);
        let lp_rec_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_REC_SIZE);
        let lp_rec = lp_rec_kp.pubkey();
        let mut init = ix_init_pv_vault(pv_prog, vault, e.payer.pubkey(), e.dex, pfl, auth, fee_tok, e.prog_id, amm_prog,
            auth_bump, 0, 10_000 * POS_SCALE, POS_SCALE, &[m_id]);
        if opts.withdraw_delay > 0 {
            init.data.extend_from_slice(&opts.withdraw_delay.to_le_bytes());
        }
        send_ok(&mut e.svm, init, &e.payer, &[&e.payer, &vault_kp]);
        assert_eq!(read_u64(&e.svm, &vault, PV_WITHDRAW_DELAY_SLOTS), opts.withdraw_delay);
        let mut amm = None;
        if opts.lp_deposit > 0 {
            send_ok(&mut e.svm, with_fresh_pv_receipt(ix_deposit_pv(pv_prog, vault, lp_rec, lp.pubkey(), lp_tok, e.dex, pfl, e.mint,
                e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, opts.lp_deposit)), &e.payer, &[&e.payer, &lp, &lp_rec_kp]);
            let amm_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
            send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, amm_kp.pubkey(), pfl, e.prog_id, feed, mkt, adp, 0, 1, m_id, 5, 2, 7, 5, 10_000,
                20 * POS_SCALE, 20 * POS_SCALE, 20_000, 60, 100, Some(fid)), &e.payer, &[&e.payer, &amm_kp]);
            send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, vault, e.payer.pubkey(), pfl, auth, e.prog_id, Some(amm_kp.pubkey()), None),
                &e.payer, &[&e.payer, &vault_kp]);
            amm = Some(amm_kp.pubkey());
        }

        let escrow = create_tok_acc(&mut e.svm, &e.mint, &recipient, 0);
        let treasury = create_tok_acc(&mut e.svm, &e.mint, &treasury_owner(), 0);
        Fx { e, splitter, pv_prog, amm_prog, adp_prog, noop_prog, pyth_prog, fid, feed, adp, orac, mkt, vault, auth, pfl, amm,
            recipient, bump, escrow, treasury, lp, lp_tok, lp_rec }
    }

    /// A taker opens a short of `qty` against the vault through the matcher; Core charges both opening sides.
    fn trade(&mut self, qty: u64) {
        let taker = self.e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
        let amm = self.amm.expect("fixture has no matcher");
        let e = &mut self.e;
        send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, self.mkt, taker.pfl, taker.kp.pubkey(), self.pfl,
            self.amm_prog, amm, Some(self.feed), 0, false, qty, 99 * POS_SCALE), &e.payer, &[&e.payer, &taker.kp]);
    }

    /// Two traders open opposite positions of `qty` on `mkt` without the vault; Core charges both opening sides.
    fn trade_bilateral(&mut self, mkt: Address, qty: u64) -> (Trader, Trader) {
        let long = self.e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
        let short = self.e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
        self.e.trade(mkt, &long, &short, 0, qty);
        (long, short)
    }

    /// Next slot, same price: republish the feed, crank the adapter and refresh every leg on the fixture market.
    fn refresh_all(&mut self) {
        self.e.advance_slot(1);
        let clock: Clock = self.e.svm.get_sysvar();
        self.e.svm.set_account(self.feed, Account { lamports: 10_000_000, data: feed_data(self.fid, 100 * POS_SCALE, clock.unix_timestamp, self.e.slot), owner: self.pyth_prog, executable: false, rent_epoch: 0 }).unwrap();
        send_ok(&mut self.e.svm, Instruction { program_id: self.adp_prog, accounts: vec![
            AccountMeta::new_readonly(self.adp, false), AccountMeta::new(self.mkt, false),
            AccountMeta::new_readonly(self.feed, false), AccountMeta::new_readonly(self.orac, false),
            AccountMeta::new_readonly(self.e.prog_id, false),
        ], data: vec![1] }, &self.e.payer, &[&self.e.payer]);
        for pfl in self.e.portfolios.clone() {
            if find_leg(&self.e, pfl, self.mkt).0 != 0 {
                send_ok(&mut self.e.svm, ix_refresh_leg(self.e.prog_id, self.e.dex, self.mkt, pfl, false), &self.e.payer, &[&self.e.payer]);
            }
        }
    }

    fn crank_ix(&self) -> Instruction {
        let e = &self.e;
        Instruction {
            program_id: self.splitter,
            accounts: vec![
                AccountMeta::new(self.mkt, false),
                AccountMeta::new_readonly(self.vault, false),
                AccountMeta::new_readonly(self.recipient, false),
                AccountMeta::new(self.escrow, false),
                AccountMeta::new(self.treasury, false),
                AccountMeta::new(e.dex, false),
                AccountMeta::new(self.pfl, false),
                AccountMeta::new_readonly(e.mint, false),
                AccountMeta::new(e.dex_vault, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(e.prog_id, false),
            ],
            data: vec![0, self.bump],
        }
    }

    fn crank(&mut self) -> u64 {
        let caller = self.outsider();
        let ix = self.crank_ix();
        send_ok(&mut self.e.svm, ix, &caller, &[&caller])
    }

    fn snap(&self) -> Snap {
        let s = &self.e.svm;
        Snap {
            accrued: read_u64(s, &self.mkt, MKT_REWARD_ACCRUED),
            dex_rewards: read_u64(s, &self.e.dex, DEX_TOTAL_REWARDS),
            dex_capital: read_u64(s, &self.e.dex, DEX_TOTAL_CAPITAL),
            dex_balance: read_u64(s, &self.e.dex, DEX_VAULT_BALANCE),
            dex_vault_tok: token_amount(s, &self.e.dex_vault),
            escrow_tok: token_amount(s, &self.escrow),
            treasury_tok: token_amount(s, &self.treasury),
            pfl_capital: pfl_free_capital(s, &self.pfl),
            pfl_locked: pfl_locked_mm(s, &self.pfl),
            pv_shares: read_u64(s, &self.vault, PV_TOTAL_SHARES),
            // The receipt closes itself when its last share is withdrawn.
            lp_shares: s.get_account(&self.lp_rec).filter(|a| a.data.len() >= PVR_SHARES + 8)
                .map(|a| u64::from_le_bytes(a.data[PVR_SHARES..PVR_SHARES + 8].try_into().unwrap())).unwrap_or(0),
        }
    }

    /// Complete stored state (lamports, owner, data, flags) of every writable account of `ix` and of the genuine
    /// crank, so a substituted account list cannot hide a change to an account it left out.
    /// LiteSVM rewrites `rent_epoch` of every account a transaction loads, so it is not part of the comparison.
    fn writable_state(&self, ix: &Instruction) -> Vec<(Address, Option<(u64, Address, bool, Vec<u8>)>)> {
        let mut keys: Vec<Address> = Vec::new();
        for m in ix.accounts.iter().chain(self.crank_ix().accounts.iter()) {
            if m.is_writable && !keys.contains(&m.pubkey) {
                keys.push(m.pubkey);
            }
        }
        keys.into_iter()
            .map(|k| (k, self.e.svm.get_account(&k).map(|a| (a.lamports, a.owner, a.executable, a.data))))
            .collect()
    }

    fn outsider(&mut self) -> Keypair {
        let kp = Keypair::new();
        self.e.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        kp
    }

    fn reject(&mut self, ix: Instruction, code: u32, label: &str) {
        let before = self.writable_state(&ix);
        let caller = self.outsider();
        send_err_custom(&mut self.e.svm, ix.clone(), &caller, &[&caller], code, label);
        assert_eq!(self.writable_state(&ix), before, "{label}: a rejected crank changed account bytes");
    }

    fn patch(&mut self, key: Address, f: impl FnOnce(&mut Vec<u8>)) {
        let mut acc = self.e.svm.get_account(&key).unwrap();
        f(&mut acc.data);
        self.e.svm.set_account(key, acc).unwrap();
    }

    fn add_u64(&mut self, key: Address, off: usize, delta: u64) {
        self.patch(key, |d| {
            let v = u64::from_le_bytes(d[off..off + 8].try_into().unwrap()).checked_add(delta).expect("injection overflow");
            d[off..off + 8].copy_from_slice(&v.to_le_bytes());
        });
    }

    /// Injects `fee` atoms of accrued trading fee consistently: the market's `rewardAccrued`, the dex counters
    /// `totalRewards` and `vaultBalance`, the dex vault's token amount and the mint supply all grow by `fee`.
    fn inject_fee(&mut self, fee: u64) {
        let (mkt, dex, dex_vault, mint) = (self.mkt, self.e.dex, self.e.dex_vault, self.e.mint);
        self.add_u64(mkt, MKT_REWARD_ACCRUED, fee);
        self.add_u64(dex, DEX_TOTAL_REWARDS, fee);
        self.add_u64(dex, DEX_VAULT_BALANCE, fee);
        self.add_u64(dex_vault, TOK_AMOUNT, fee);
        self.add_u64(mint, MINT_SUPPLY, fee);
    }

    /// A fresh quote token account of `owner` with a hostile field written byte-exact into the SPL Token
    /// `Account` layout (mint 0, owner 32, amount 64, delegate COption 72, state 108, is_native COption 109,
    /// delegated_amount 121, close_authority COption 129): `"frozen"`, `"delegate"`, `"close"` or `"native"`.
    /// `"native"` cannot be produced by SPL Token for a non-native mint; it exercises the program's own check.
    fn hostile_token_account(&mut self, owner: Address, kind: &str) -> Address {
        let key = create_tok_acc(&mut self.e.svm, &self.e.mint, &owner, 0);
        let other = Keypair::new().pubkey();
        self.patch(key, |d| match kind {
            "frozen" => d[108] = 2,
            "delegate" => { d[72..76].copy_from_slice(&1u32.to_le_bytes()); d[76..108].copy_from_slice(other.as_ref()); }
            "close" => { d[129..133].copy_from_slice(&1u32.to_le_bytes()); d[133..165].copy_from_slice(other.as_ref()); }
            "native" => { d[109..113].copy_from_slice(&1u32.to_le_bytes()); d[113..121].copy_from_slice(&2_039_280u64.to_le_bytes()); }
            _ => panic!("unknown hostile state {kind}"),
        });
        key
    }

    /// A quote token account of `owner` whose close authority was set by the SPL Token program itself:
    /// created for a temporary key, `SetAuthority(CloseAccount -> other)`, then `SetAuthority(AccountOwner -> owner)`
    /// (SPL keeps the close authority of a non-native account across an owner change). Asserts the resulting bytes.
    fn spl_close_authority_account(&mut self, owner: Address) -> Address {
        let temp = Keypair::new();
        let other = Keypair::new().pubkey();
        let key = create_tok_acc(&mut self.e.svm, &self.e.mint, &temp.pubkey(), 0);
        let payer = self.e.payer.insecure_clone();
        send_ok(&mut self.e.svm, spl_set_authority_ix(key, temp.pubkey(), SPL_AUTHORITY_CLOSE_ACCOUNT, other), &payer, &[&payer, &temp]);
        send_ok(&mut self.e.svm, spl_set_authority_ix(key, temp.pubkey(), SPL_AUTHORITY_ACCOUNT_OWNER, owner), &payer, &[&payer, &temp]);
        let d = self.e.svm.get_account(&key).unwrap().data;
        assert_eq!(&d[32..64], owner.as_ref(), "owner moved to {owner}");
        assert_eq!(&d[121..129], &[0u8; 8], "delegated_amount is zero");
        assert_eq!(&d[129..133], &1u32.to_le_bytes(), "close_authority COption tag at 129");
        assert_eq!(&d[133..165], other.as_ref(), "close_authority key at 133");
        key
    }
}

/// Redemption value of `shares` against the vault's realized capital, as PercolatorVault WithdrawVault prices it:
/// floor(shares * (freeCapital + lockedMm) / totalShares).
fn share_value(s: &Snap, shares: u64) -> u128 {
    shares as u128 * (s.pfl_capital as u128 + s.pfl_locked as u128) / s.pv_shares as u128
}

fn expected_split(fee: u64) -> (u64, u64) {
    let to_treasury = (fee as u128 * SPLITTER_TREASURY_BPS / SPLITTER_BPS_DEN) as u64;
    (to_treasury, fee - to_treasury)
}

/// Asserts one crank's exact effect on the snapshot fields from `before` to `after` for a fee `fee` and an escrow
/// that held `donation` before the crank.
fn assert_paid(before: &Snap, after: &Snap, fee: u64, donation: u64, label: &str) {
    let (to_treasury, to_lp) = expected_split(fee);
    assert_eq!(after.treasury_tok, before.treasury_tok + to_treasury, "{label}: treasury");
    assert_eq!(after.pfl_capital, before.pfl_capital + to_lp + donation, "{label}: LP capital");
    assert_eq!(after.escrow_tok, 0, "{label}: escrow");
    assert_eq!(after.accrued, 0, "{label}: accrued");
    assert_eq!(after.dex_vault_tok, before.dex_vault_tok + donation - to_treasury, "{label}: dex vault tokens");
    assert_eq!(after.dex_rewards, before.dex_rewards - fee, "{label}: dex rewards");
    assert_eq!(after.dex_capital, before.dex_capital + to_lp + donation, "{label}: dex capital");
    assert_eq!(after.dex_vault_tok + after.treasury_tok + after.escrow_tok,
        before.dex_vault_tok + before.treasury_tok + before.escrow_tok, "{label}: token total");
    assert_eq!(after.pv_shares, before.pv_shares, "{label}: vault shares");
    assert_eq!(after.lp_shares, before.lp_shares, "{label}: LP shares");
}

#[test]
fn perpup_fee_splitter_crank_splits_80_20_exactly() {
    let mut fx = Fx::new();
    let start = fx.snap();
    assert_eq!(start.accrued, 0, "no fee before trading");
    fx.trade(TRADE_QTY);
    let before = fx.snap();
    let fee = before.accrued;
    assert!(fee > 0, "trading accrued no fee");
    // The fixture exercises the rounding rule: 2,000 bps of the fee is not a whole number of atoms.
    assert_ne!(fee as u128 * SPLITTER_TREASURY_BPS % SPLITTER_BPS_DEN, 0, "fee {fee} does not exercise rounding");
    let (to_treasury, to_lp) = expected_split(fee);
    // Golden values for TRADE_QTY at mark 100 and 30 bps on both opening sides (2 x 2,400,001 atoms).
    assert_eq!((fee, to_treasury, to_lp), (4_800_002, 960_000, 3_840_002), "fixture fee or split moved");
    assert!(to_treasury as u128 * SPLITTER_BPS_DEN < fee as u128 * SPLITTER_TREASURY_BPS, "treasury share is rounded down");
    assert!((to_treasury as u128 + 1) * SPLITTER_BPS_DEN > fee as u128 * SPLITTER_TREASURY_BPS, "treasury share is the floor");
    assert_eq!(before.escrow_tok, 0);
    assert_eq!(before.treasury_tok, 0);
    let value_before = share_value(&before, before.lp_shares);

    // An unrelated wallet with no relation to the market, vault or treasury cranks.
    let cu = fx.crank();
    let after = fx.snap();
    assert_paid(&before, &after, fee, 0, "first crank");
    assert_eq!(after.dex_balance, before.dex_balance - to_treasury);
    fx.e.check("fee-splitter-after-crank");
    assert_eq!(after.pfl_locked, before.pfl_locked);
    // Uncapped NAV per share rises; no share is minted.
    let value_after = share_value(&after, after.lp_shares);
    assert!(value_after > value_before, "uncapped redemption value did not rise");
    assert!(cu <= 15_000, "crank used {cu} CU, budget 15,000");
    println!("PERPUP_FEE_SPLITTER {{\"fee\":{fee},\"treasury\":{to_treasury},\"lp\":{to_lp},\"cu\":{cu}}}");

    // A second crank right away succeeds and moves nothing.
    let ix = fx.crank_ix();
    let state = fx.writable_state(&ix);
    fx.crank();
    assert_eq!(fx.writable_state(&ix), state, "a second crank changed account bytes");

    // The LP redeems at the higher value: the payout is exactly floor(burn * totalCapital / totalShares) after the
    // crank, and more than the same shares were worth before it.
    let burn = after.lp_shares / 4;
    fx.refresh_all();
    let pre_withdraw = fx.snap();
    assert_eq!(pre_withdraw.accrued, 0, "refreshing accrued a fee");
    let expected_payout = share_value(&pre_withdraw, burn) as u64;
    let lp_before = token_amount(&fx.e.svm, &fx.lp_tok);
    send_ok(&mut fx.e.svm, ix_withdraw_pv_open(fx.pv_prog, fx.vault, fx.lp_rec, fx.lp.pubkey(), fx.lp_tok, fx.e.dex, fx.pfl,
        fx.auth, fx.e.mint, fx.e.dex_vault, TOKEN_PROGRAM_ID, fx.e.prog_id, burn, &[fx.mkt], fx.amm.unwrap(), &[fx.feed]),
        &fx.e.payer, &[&fx.e.payer, &fx.lp]);
    let payout = token_amount(&fx.e.svm, &fx.lp_tok) - lp_before;
    assert_eq!(payout, expected_payout, "redemption payout");
    assert!(payout as u128 > share_value(&before, burn), "the same shares redeem for more than before the crank");
}

#[test]
fn perpup_fee_splitter_rejects_substituted_accounts() {
    let mut fx = Fx::new();
    fx.trade(TRADE_QTY);
    assert!(fx.snap().accrued > 0);

    // Treasury: a quote account of the right mint owned by anyone but the compiled treasury owner.
    let stranger = Keypair::new().pubkey();
    let fake_treasury = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &stranger, 0);
    let mut ix = fx.crank_ix();
    ix.accounts[4].pubkey = fake_treasury;
    fx.reject(ix, E_BAD_TREASURY, "treasury account owned by another wallet");

    // Market: a second market of the same dex whose reward recipient is not this splitter's PDA, with the PDA
    // derived for that market and this vault.
    let mkt2 = create_prog_acc(&mut fx.e.svm, &fx.e.prog_id, MKT_SIZE);
    let admin = fx.e.admin.pubkey();
    send_ok(&mut fx.e.svm, ix_create_market_with_reward(fx.e.prog_id, fx.e.dex, mkt2, fx.e.mint, fx.orac, admin,
        100 * POS_SCALE, 10, 500, 0, 1000, 500, 50, 30, 75, 1_000_000 * POS_SCALE, 1, admin), &fx.e.payer, &[&fx.e.payer, &fx.e.admin]);
    fx.e.markets.push(mkt2);
    let (pda2, bump2) = Address::find_program_address(&[b"fees", mkt2.as_ref(), fx.vault.as_ref()], &fx.splitter);
    let mut ix = fx.crank_ix();
    ix.accounts[0].pubkey = mkt2;
    fx.reject(ix.clone(), E_BAD_RECIPIENT, "other market, original recipient");
    ix.accounts[2].pubkey = pda2;
    ix.data[1] = bump2;
    fx.reject(ix, E_BAD_RECIPIENT, "other market, recipient derived for it");

    // Vault: a second genuine PercolatorVault on the same dex with its own portfolio.
    let vault2_kp = create_prog_acc_kp(&mut fx.e.svm, &fx.pv_prog, PV_SIZE);
    let vault2 = vault2_kp.pubkey();
    let (auth2, auth2_bump) = Address::find_program_address(&[b"pvlt", vault2.as_ref()], &fx.pv_prog);
    let pfl2 = create_prog_acc(&mut fx.e.svm, &fx.e.prog_id, PFL_SIZE);
    let fee_tok2 = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &auth2, 0);
    let m_id = read_u64(&fx.e.svm, &fx.mkt, MKT_MARKET_ID);
    send_ok(&mut fx.e.svm, ix_init_pv_vault(fx.pv_prog, vault2, fx.e.payer.pubkey(), fx.e.dex, pfl2, auth2, fee_tok2, fx.e.prog_id,
        fx.amm_prog, auth2_bump, 0, 10_000 * POS_SCALE, POS_SCALE, &[m_id]), &fx.e.payer, &[&fx.e.payer, &vault2_kp]);
    fx.e.portfolios.push(pfl2);
    let mut ix = fx.crank_ix();
    ix.accounts[1].pubkey = vault2;
    ix.accounts[6].pubkey = pfl2;
    fx.reject(ix.clone(), E_BAD_RECIPIENT, "other vault, original recipient and bump");
    let (pda_v2, bump_v2) = Address::find_program_address(&[b"fees", fx.mkt.as_ref(), vault2.as_ref()], &fx.splitter);
    ix.accounts[2].pubkey = pda_v2;
    ix.data[1] = bump_v2;
    fx.reject(ix, E_BAD_RECIPIENT, "other vault, recipient derived for it");
    let mut ix = fx.crank_ix();
    ix.accounts[6].pubkey = pfl2;
    fx.reject(ix, E_BAD_VAULT, "right vault, other portfolio");

    // Vault look-alike: a byte-for-byte copy of the genuine vault (pointing at an attacker's portfolio) owned by
    // another program, committed as the recipient seed of a market created for it. Only the owner differs.
    let lookalike = Keypair::new().pubkey();
    let attacker_pfl = create_prog_acc(&mut fx.e.svm, &fx.e.prog_id, PFL_SIZE);
    let mut copy = fx.e.svm.get_account(&fx.vault).unwrap();
    copy.owner = fx.noop_prog;
    copy.data[PV_VAULT_PORTFOLIO..PV_VAULT_PORTFOLIO + 32].copy_from_slice(attacker_pfl.as_ref());
    fx.e.svm.set_account(lookalike, copy).unwrap();
    let mkt3 = create_prog_acc(&mut fx.e.svm, &fx.e.prog_id, MKT_SIZE);
    let (pda3, bump3) = Address::find_program_address(&[b"fees", mkt3.as_ref(), lookalike.as_ref()], &fx.splitter);
    send_ok(&mut fx.e.svm, ix_create_market_with_reward(fx.e.prog_id, fx.e.dex, mkt3, fx.e.mint, fx.orac, admin,
        100 * POS_SCALE, 10, 500, 0, 1000, 500, 50, 30, 75, 1_000_000 * POS_SCALE, 1, pda3), &fx.e.payer, &[&fx.e.payer, &fx.e.admin]);
    fx.e.markets.push(mkt3);
    let escrow3 = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &pda3, 0);
    let mut ix = fx.crank_ix();
    ix.accounts[0].pubkey = mkt3;
    ix.accounts[1].pubkey = lookalike;
    ix.accounts[2].pubkey = pda3;
    ix.accounts[3].pubkey = escrow3;
    ix.accounts[6].pubkey = attacker_pfl;
    ix.data[1] = bump3;
    fx.reject(ix.clone(), E_BAD_VAULT, "vault look-alike owned by another program");
    // With only the owner set to the Vault program, the same account list passes every splitter check (mkt3 has
    // no fee, so the crank is a no-op): the owner check is what rejects the look-alike.
    let mut genuine_owner = fx.e.svm.get_account(&lookalike).unwrap();
    genuine_owner.owner = fx.pv_prog;
    fx.e.svm.set_account(lookalike, genuine_owner).unwrap();
    let caller = fx.outsider();
    send_ok(&mut fx.e.svm, ix, &caller, &[&caller]);

    // Token program: an executable stand-in at another address.
    let mut ix = fx.crank_ix();
    ix.accounts[9].pubkey = fx.noop_prog;
    fx.reject(ix, E_BAD_TOKEN_PROGRAM, "token program substituted");

    // Core program: an executable stand-in that does not own the market.
    let mut ix = fx.crank_ix();
    ix.accounts[10].pubkey = fx.noop_prog;
    fx.reject(ix, E_BAD_CORE_PROGRAM, "core program substituted");

    // Escrow: a quote account not owned by the recipient PDA.
    let other_escrow = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &stranger, 0);
    let mut ix = fx.crank_ix();
    ix.accounts[3].pubkey = other_escrow;
    fx.reject(ix, E_BAD_ESCROW, "escrow owned by another wallet");

    // A wrong bump yields another address than the recipient.
    let mut ix = fx.crank_ix();
    ix.data[1] = fx.bump.wrapping_sub(1);
    fx.reject(ix, E_BAD_RECIPIENT, "wrong bump");

    // Unknown market magic: the dex account in the market slot.
    let mut ix = fx.crank_ix();
    ix.accounts[0].pubkey = fx.e.dex;
    ix.accounts[5].pubkey = fx.mkt;
    fx.reject(ix, E_BAD_MARKET, "dex passed as market");

    // After all rejections the genuine crank still pays exactly.
    let before = fx.snap();
    let fee = before.accrued;
    fx.crank();
    assert_paid(&before, &fx.snap(), fee, 0, "after rejections");
}

#[test]
fn perpup_fee_splitter_no_fee_is_a_no_op_and_donations_go_to_lp_capital() {
    let mut fx = Fx::new();
    // No trade yet: the crank succeeds and changes no account byte.
    let ix = fx.crank_ix();
    let state = fx.writable_state(&ix);
    fx.crank();
    assert_eq!(fx.writable_state(&ix), state, "a crank without fees changed account bytes");

    // A donation to the escrow waits for the next fee and then joins LP capital, never the treasury.
    let donor = fx.outsider();
    let donor_tok = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &donor.pubkey(), 7);
    send_ok(&mut fx.e.svm, spl_transfer_ix(donor_tok, fx.escrow, donor.pubkey(), 7), &donor, &[&donor]);
    fx.crank();
    assert_eq!(fx.snap().escrow_tok, 7, "a crank without fees moved the donation");

    fx.trade(TRADE_QTY);
    let before = fx.snap();
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 7, "donation");
    fx.e.check("fee-splitter-donation");
}

#[test]
fn perpup_fee_splitter_cranks_after_wind_down() {
    let mut fx = Fx::new();
    fx.trade(TRADE_QTY);
    // The mark goes stale beyond maxStaleness (500 slots); anyone starts the wind-down.
    fx.e.advance_slot(600);
    let starter = fx.outsider();
    send_ok(&mut fx.e.svm, ix_start_wind_down(fx.e.prog_id, fx.mkt, starter.pubkey()), &starter, &[&starter]);
    assert_eq!(read_u8(&fx.e.svm, &fx.mkt, MKT_STATUS), 1, "market is not in wind-down");
    let before = fx.snap();
    assert!(before.accrued > 0);
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 0, "wind-down");
    fx.e.check("fee-splitter-wind-down");
}

/// Fees Core cannot produce from one trade, injected: 1 and 4 atoms give the treasury nothing (no treasury claim
/// at all), 5 atoms give it 1; and a 1-atom credit leaves the payout of a small share count unchanged, because the
/// payout is an integer floor.
#[test]
fn perpup_fee_splitter_tiny_fees() {
    for (fee, to_treasury) in [(1u64, 0u64), (4, 0), (5, 1)] {
        let mut fx = Fx::new();
        fx.inject_fee(fee);
        fx.e.check("fee-splitter-tiny-injected");
        let before = fx.snap();
        let probe = 1_000u64;
        let probe_before = share_value(&before, probe);
        fx.crank();
        let after = fx.snap();
        assert_eq!(expected_split(fee).0, to_treasury);
        assert_paid(&before, &after, fee, 0, &format!("fee {fee}"));
        fx.e.check("fee-splitter-tiny");
        if fee == 1 {
            assert_eq!(share_value(&after, probe), probe_before, "a 1-atom credit changed the payout of {probe} shares");
            assert!(share_value(&after, after.lp_shares) >= share_value(&before, before.lp_shares));
        }
    }
}

/// The largest fee the quote mint's supply admits (supply + fee = 2^64 - 1), injected: the split is exact on chain.
/// The arithmetic for every u64 fee, 2^64 - 1 included, is proved in FeeSplitterProofs.lean.
#[test]
fn perpup_fee_splitter_largest_fee() {
    let mut fx = Fx::new();
    let fee = u64::MAX - read_u64(&fx.e.svm, &fx.e.mint, MINT_SUPPLY);
    fx.inject_fee(fee);
    assert_eq!(read_u64(&fx.e.svm, &fx.e.mint, MINT_SUPPLY), u64::MAX);
    let before = fx.snap();
    fx.crank();
    let after = fx.snap();
    assert_paid(&before, &after, fee, 0, "largest fee");
    fx.e.check("fee-splitter-largest");
    println!("PERPUP_FEE_SPLITTER_LARGEST {{\"fee\":{fee},\"treasury\":{},\"lp\":{}}}", expected_split(fee).0, expected_split(fee).1);
}

/// A queued withdrawal requested before a crank is capped at its request-time snapshot: neither a partial nor the
/// final withdrawal of the queued shares receives the crank's credit, although the uncapped value rose.
#[test]
fn perpup_fee_splitter_queued_exit_is_capped_at_request_time() {
    let delay = 20;
    let mut fx = Fx::with(Opts { withdraw_delay: delay, ..DEFAULT });
    fx.trade(TRADE_QTY);
    fx.refresh_all();
    let requested = fx.snap().lp_shares / 2;
    send_ok(&mut fx.e.svm, ix_request_withdraw_pv(fx.pv_prog, fx.vault, fx.lp_rec, fx.lp.pubkey(), fx.pfl, fx.e.prog_id, requested, &[fx.mkt]),
        &fx.e.payer, &[&fx.e.payer, &fx.lp]);
    let cap = read_u64(&fx.e.svm, &fx.lp_rec, PVR_EXIT_CAP_PAYOUT);
    assert_eq!(cap as u128, share_value(&fx.snap(), requested), "request-time snapshot");
    let before = fx.snap();
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 0, "queued");
    fx.e.advance_slot(delay);
    fx.refresh_all();
    let live = fx.snap();
    let part = requested / 3;
    assert!(share_value(&live, part) > (part as u128 * cap as u128 / requested as u128), "the crank did not raise the uncapped value");
    for (burn, pending) in [(part, requested), (requested - part, requested - part)] {
        let cap_now = read_u64(&fx.e.svm, &fx.lp_rec, PVR_EXIT_CAP_PAYOUT);
        let expected = (burn as u128 * cap_now as u128 / pending as u128) as u64;
        let before_tok = token_amount(&fx.e.svm, &fx.lp_tok);
        send_ok(&mut fx.e.svm, ix_withdraw_pv_open(fx.pv_prog, fx.vault, fx.lp_rec, fx.lp.pubkey(), fx.lp_tok, fx.e.dex, fx.pfl,
            fx.auth, fx.e.mint, fx.e.dex_vault, TOKEN_PROGRAM_ID, fx.e.prog_id, burn, &[fx.mkt], fx.amm.unwrap(), &[fx.feed]),
            &fx.e.payer, &[&fx.e.payer, &fx.lp]);
        let payout = token_amount(&fx.e.svm, &fx.lp_tok) - before_tok;
        assert_eq!(payout, expected, "queued payout of {burn} shares is the request-time cap");
        assert!((payout as u128) < share_value(&live, burn), "queued payout {payout} received the crank's credit");
    }
    println!("PERPUP_FEE_SPLITTER_QUEUED {{\"requested\":{requested},\"cap\":{cap}}}");
}

/// The crank works while the vault's AMM exit is under way (opened because the LP queued a withdrawal of all its
/// shares); the credit still goes to the vault portfolio, and the queued LP stays capped at request time.
#[test]
fn perpup_fee_splitter_cranks_during_amm_exit() {
    let mut fx = Fx::with(Opts { withdraw_delay: 20, ..DEFAULT });
    fx.trade(TRADE_QTY);
    fx.refresh_all();
    let all = fx.snap().lp_shares;
    send_ok(&mut fx.e.svm, ix_request_withdraw_pv(fx.pv_prog, fx.vault, fx.lp_rec, fx.lp.pubkey(), fx.pfl, fx.e.prog_id, all, &[fx.mkt]),
        &fx.e.payer, &[&fx.e.payer, &fx.lp]);
    let amm = fx.amm.unwrap();
    send_ok(&mut fx.e.svm, ix_request_vault_amm_exit(fx.pv_prog, fx.vault, fx.pfl, fx.auth, fx.amm_prog, amm), &fx.e.payer, &[&fx.e.payer]);
    assert_ne!(read_u64(&fx.e.svm, &amm, AMM_EXIT_REQUEST_SLOT), 0, "AMM exit not requested");
    let before = fx.snap();
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 0, "AMM exit");
    assert_ne!(read_u64(&fx.e.svm, &amm, AMM_EXIT_REQUEST_SLOT), 0, "the crank cleared the AMM exit");
    fx.e.check("fee-splitter-amm-exit");
}

/// A vault without shares: the crank credits the LP part to a portfolio nobody owns a share of. The first
/// depositor's shares are worth exactly their deposit minus the dead shares, so the credit stays with the dead
/// shares for good (PercolatorVault first-deposit rule).
#[test]
fn perpup_fee_splitter_zero_share_pool_locks_the_credit() {
    let mut fx = Fx::with(Opts { lp_deposit: 0, ..DEFAULT });
    let mkt = fx.mkt;
    fx.trade_bilateral(mkt, TRADE_QTY);
    let before = fx.snap();
    assert_eq!(before.pv_shares, 0);
    let fee = before.accrued;
    fx.crank();
    let after = fx.snap();
    assert_paid(&before, &after, fee, 0, "zero shares");
    let (_, to_lp) = expected_split(fee);
    assert_eq!(after.pfl_capital, to_lp, "the credit sits in a portfolio without shares");
    let deposit = 10 * POS_SCALE;
    let lp_rec_kp = Keypair::new();
    create_prog_acc_at(&mut fx.e.svm, lp_rec_kp.pubkey(), &fx.pv_prog, PV_REC_SIZE);
    let rec = lp_rec_kp.pubkey();
    send_ok(&mut fx.e.svm, with_fresh_pv_receipt(ix_deposit_pv(fx.pv_prog, fx.vault, rec, fx.lp.pubkey(), fx.lp_tok, fx.e.dex, fx.pfl,
        fx.e.mint, fx.e.dex_vault, TOKEN_PROGRAM_ID, fx.e.prog_id, deposit)), &fx.e.payer, &[&fx.e.payer, &fx.lp, &lp_rec_kp]);
    let minted = read_u64(&fx.e.svm, &rec, PVR_SHARES);
    let total = read_u64(&fx.e.svm, &fx.vault, PV_TOTAL_SHARES);
    assert_eq!(minted, deposit - DEAD_SHARES);
    assert_eq!(total, to_lp + deposit, "dead shares absorb the pre-existing credit");
    let worth = minted as u128 * pfl_total_capital(&fx.e.svm, &fx.pfl) as u128 / total as u128;
    assert_eq!(worth, (deposit - DEAD_SHARES) as u128, "the first depositor gains nothing from the credit");
    println!("PERPUP_FEE_SPLITTER_ZERO_SHARES {{\"lpCredit\":{to_lp},\"firstDeposit\":{deposit},\"firstDepositWorth\":{worth}}}");
}

/// A vault with only its 1,000 dead shares left: the credit raises the value of dead shares only; a later
/// depositor buys in at that value and cannot redeem more than they paid.
#[test]
fn perpup_fee_splitter_dead_share_only_pool_locks_the_credit() {
    let mut fx = Fx::new();
    let shares = fx.snap().lp_shares;
    send_ok(&mut fx.e.svm, ix_withdraw_pv(fx.pv_prog, fx.vault, fx.lp_rec, fx.lp.pubkey(), fx.lp_tok, fx.e.dex, fx.pfl, fx.auth,
        fx.e.mint, fx.e.dex_vault, TOKEN_PROGRAM_ID, fx.e.prog_id, shares), &fx.e.payer, &[&fx.e.payer, &fx.lp]);
    assert_eq!(read_u64(&fx.e.svm, &fx.vault, PV_TOTAL_SHARES), DEAD_SHARES);
    let mkt = fx.mkt;
    fx.trade_bilateral(mkt, TRADE_QTY);
    let before = fx.snap();
    let fee = before.accrued;
    fx.crank();
    let after = fx.snap();
    assert_paid(&before, &after, fee, 0, "dead shares");
    let (_, to_lp) = expected_split(fee);
    let deposit = 10 * POS_SCALE;
    let rec_kp = Keypair::new();
    create_prog_acc_at(&mut fx.e.svm, rec_kp.pubkey(), &fx.pv_prog, PV_REC_SIZE);
    send_ok(&mut fx.e.svm, with_fresh_pv_receipt(ix_deposit_pv(fx.pv_prog, fx.vault, rec_kp.pubkey(), fx.lp.pubkey(), fx.lp_tok, fx.e.dex,
        fx.pfl, fx.e.mint, fx.e.dex_vault, TOKEN_PROGRAM_ID, fx.e.prog_id, deposit)), &fx.e.payer, &[&fx.e.payer, &fx.lp, &rec_kp]);
    let minted = read_u64(&fx.e.svm, &rec_kp.pubkey(), PVR_SHARES);
    let total = read_u64(&fx.e.svm, &fx.vault, PV_TOTAL_SHARES);
    let capital = pfl_total_capital(&fx.e.svm, &fx.pfl) as u128;
    let worth = minted as u128 * capital / total as u128;
    let dead_worth = DEAD_SHARES as u128 * capital / total as u128;
    assert!(worth <= deposit as u128, "the newcomer captured the credit");
    assert!(dead_worth >= to_lp as u128, "the credit left the dead shares");
    println!("PERPUP_FEE_SPLITTER_DEAD_SHARES {{\"lpCredit\":{to_lp},\"newcomerDeposit\":{deposit},\"newcomerWorth\":{worth},\"deadSharesWorth\":{dead_worth}}}");
}

/// Hostile token-account states. The escrow must be a plain custody account: frozen, delegated or closable
/// escrows are rejected, and a fresh replacement escrow works. A frozen treasury account is rejected; a treasury
/// account whose owner set a delegate or close authority is accepted (the owner controls it either way).
#[test]
fn perpup_fee_splitter_hostile_token_states() {
    let mut fx = Fx::new();
    fx.trade(TRADE_QTY);
    let recipient = fx.recipient;
    for kind in ["frozen", "delegate", "close", "native"] {
        let bad = fx.hostile_token_account(recipient, kind);
        let mut ix = fx.crank_ix();
        ix.accounts[3].pubkey = bad;
        fx.reject(ix, E_BAD_ESCROW, &format!("{kind} escrow"));
    }
    let spl_close = fx.spl_close_authority_account(recipient);
    let mut ix = fx.crank_ix();
    ix.accounts[3].pubkey = spl_close;
    fx.reject(ix, E_BAD_ESCROW, "escrow with an SPL-set close authority");
    let frozen_treasury = fx.hostile_token_account(treasury_owner(), "frozen");
    let mut ix = fx.crank_ix();
    ix.accounts[4].pubkey = frozen_treasury;
    fx.reject(ix, E_BAD_TREASURY, "frozen treasury");

    // Replacements: a fresh escrow of the recipient and a treasury account with a delegate set by its owner.
    fx.escrow = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &recipient, 0);
    fx.treasury = fx.hostile_token_account(treasury_owner(), "delegate");
    let before = fx.snap();
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 0, "replacement escrow, delegated treasury");

    // A second trade would exceed the vault's 10 % entry cap; the second fee is injected instead.
    fx.inject_fee(4_800_002);
    fx.treasury = fx.hostile_token_account(treasury_owner(), "close");
    let before = fx.snap();
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 0, "treasury with close authority");
    fx.e.check("fee-splitter-hostile");
}

/// The escrow's close-authority check reads the COption tag at byte 129 (SPL Token `Account` layout), not 128.
/// On states SPL Token can produce the two offsets agree: a set close authority puts 1 at byte 129, inside both
/// windows, and byte 128 (the top byte of delegated_amount) is 0 whenever no delegate is set. This escrow has no
/// close authority and no delegate but a nonzero byte 128, written directly: a check at 129 accepts it and pays,
/// a check at 128 would reject it with 807.
#[test]
fn perpup_fee_splitter_close_authority_offset_is_129() {
    let mut fx = Fx::new();
    fx.trade(TRADE_QTY);
    let recipient = fx.recipient;
    let escrow = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &recipient, 0);
    fx.patch(escrow, |d| d[128] = 1);
    fx.escrow = escrow;
    let before = fx.snap();
    fx.crank();
    assert_paid(&before, &fx.snap(), before.accrued, 0, "escrow with byte 128 set and no close authority");
    fx.e.check("fee-splitter-close-offset");
}

/// When the deposit CPI fails after both claims succeeded inside the crank, the whole transaction rolls back:
/// every writable account is byte-for-byte unchanged and the fee stays claimable.
#[test]
fn perpup_fee_splitter_rolls_back_when_the_deposit_fails() {
    let mut fx = Fx::new();
    fx.trade(TRADE_QTY);
    // Portfolio free capital one atom below overflow: Core's DepositCollateral fails on its checked add.
    let pfl = fx.pfl;
    fx.patch(pfl, |d| d[PFL_FREE_CAPITAL..PFL_FREE_CAPITAL + 8].copy_from_slice(&(u64::MAX - 1).to_le_bytes()));
    let ix = fx.crank_ix();
    let before = fx.writable_state(&ix);
    let caller = fx.outsider();
    fx.e.svm.expire_blockhash();
    let tx = Transaction::new(&[&caller], Message::new(&[ix.clone()], Some(&caller.pubkey())), fx.e.svm.latest_blockhash());
    let failure = fx.e.svm.send_transaction(tx).expect_err("the crank succeeded although the deposit must overflow");
    let logs = failure.meta.logs.join("\n");
    let core = fx.e.prog_id.to_string();
    assert_eq!(logs.matches(&format!("Program {core} success")).count(), 2, "both claims ran before the failure:\n{logs}");
    assert!(logs.contains(&format!("Program {core} failed")), "the deposit CPI did not fail:\n{logs}");
    assert_eq!(fx.writable_state(&ix), before, "a failed crank changed account bytes");
    assert!(fx.snap().accrued > 0, "the fee is no longer claimable");
}

/// Resolution: Core moves the realized-pool dust and, with no insurance or buffer authority, the orphan insurance
/// fund and buffer into `rewardAccrued` (Core/Kernels.lean:120-157). The crank then splits all of it 80/20; this
/// test states the amounts, it does not judge them.
#[test]
fn perpup_fee_splitter_resolved_market_sweep() {
    let mut fx = Fx::new();
    // A plain market on the same dex, recipient PDA(market, vault), no insurance or buffer authority.
    let mkt = create_prog_acc(&mut fx.e.svm, &fx.e.prog_id, MKT_SIZE);
    let (recipient, bump) = Address::find_program_address(&[b"fees", mkt.as_ref(), fx.vault.as_ref()], &fx.splitter);
    let oracle = fx.e.oracle.pubkey();
    let admin = fx.e.admin.pubkey();
    send_ok(&mut fx.e.svm, ix_create_market_with_reward(fx.e.prog_id, fx.e.dex, mkt, fx.e.mint, oracle, admin,
        100 * POS_SCALE, 10, 50, 0, 1000, 500, 50, 30, 75, 1_000_000 * POS_SCALE, 1, recipient), &fx.e.payer, &[&fx.e.payer, &fx.e.admin]);
    fx.e.markets.push(mkt);
    let insurance = 7_000_001u64;
    let buffer = 3_000_003u64;
    let depositor = fx.outsider();
    let src = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &depositor.pubkey(), insurance);
    send_ok(&mut fx.e.svm, ix_deposit_insurance(fx.e.prog_id, fx.e.dex, mkt, depositor.pubkey(), src, fx.e.mint, fx.e.dex_vault,
        TOKEN_PROGRAM_ID, insurance), &depositor, &[&depositor]);
    fx.e.deposit_buffer(mkt, buffer);
    // Open and close one position pair: the opening fee accrues, the bilateral close is free.
    let (long, short) = fx.trade_bilateral(mkt, TRADE_QTY);
    fx.e.trade(mkt, &long, &short, 1, TRADE_QTY);
    assert_eq!(read_u64(&fx.e.svm, &mkt, MKT_OI_LONG), 0);
    for pfl in [long.pfl, short.pfl] {
        let _ = send_ixs_try(&mut fx.e.svm, &[ix_refresh_leg(fx.e.prog_id, fx.e.dex, mkt, pfl, false)], &fx.e.payer, &[&fx.e.payer]);
    }
    let fee = read_u64(&fx.e.svm, &mkt, MKT_REWARD_ACCRUED);
    let ins0 = read_u64(&fx.e.svm, &mkt, MKT_INSURANCE);
    let buf0 = read_u64(&fx.e.svm, &mkt, MKT_BUFFER);
    let dust0 = read_u64(&fx.e.svm, &mkt, MKT_REALIZED_POOL);
    fx.e.advance_slot(60);
    let caller = fx.outsider();
    send_ok(&mut fx.e.svm, ix_start_wind_down(fx.e.prog_id, mkt, caller.pubkey()), &caller, &[&caller]);
    send_ok(&mut fx.e.svm, ix_resolve_market(fx.e.prog_id, fx.e.dex, mkt), &caller, &[&caller]);
    assert_eq!(read_u8(&fx.e.svm, &mkt, MKT_STATUS), 2, "market not resolved");
    let swept = read_u64(&fx.e.svm, &mkt, MKT_REWARD_ACCRUED);
    assert_eq!(swept, fee + dust0 + ins0 + buf0, "Core swept fee, dust, insurance and buffer into rewardAccrued");
    assert_eq!(swept, 14_800_006, "resolved sweep total of this fixture");
    assert_eq!(read_u64(&fx.e.svm, &mkt, MKT_INSURANCE), 0);
    assert_eq!(read_u64(&fx.e.svm, &mkt, MKT_BUFFER), 0);

    fx.mkt = mkt;
    fx.recipient = recipient;
    fx.bump = bump;
    fx.escrow = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &recipient, 0);
    let before = fx.snap();
    fx.crank();
    let after = fx.snap();
    assert_paid(&before, &after, swept, 0, "resolved sweep");
    fx.e.check("fee-splitter-resolved");
    let (t_all, l_all) = expected_split(swept);
    let (t_fee, _) = expected_split(fee);
    assert_eq!((t_all, l_all), (2_960_001, 11_840_005), "80/20 split of the resolved sweep");
    println!("PERPUP_FEE_SPLITTER_RESOLVED {{\"tradeFee\":{fee},\"insurance\":{ins0},\"buffer\":{buf0},\"realizedDust\":{dust0},\"swept\":{swept},\"treasury\":{t_all},\"lp\":{l_all},\"treasuryFromNonFees\":{}}}", t_all - t_fee);
}

/// Baseline for the pending fee-capture decision: fees are outside Vault NAV until a crank, so capital deposited
/// just before a crank receives a pro-rata part of earlier fees. Measured for deposits of k times the pool and
/// asserted against the formula: captured = floor(m * (C + L) / S) - floor(m * C / S), where m are the newcomer's
/// shares, C the pool capital after the deposit, S the total shares and L the LP part of the fee.
#[test]
fn perpup_fee_splitter_capture_baseline() {
    for k in [1u64, 4] {
        let mut fx = Fx::new();
        fx.trade(TRADE_QTY);
        fx.refresh_all();
        let pool = { let s = fx.snap(); s.pfl_capital + s.pfl_locked };
        let deposit = k * pool;
        let newcomer = fx.outsider();
        let tok = create_tok_acc(&mut fx.e.svm, &fx.e.mint, &newcomer.pubkey(), deposit);
        let rec_kp = Keypair::new();
        create_prog_acc_at(&mut fx.e.svm, rec_kp.pubkey(), &fx.pv_prog, PV_REC_SIZE);
        send_ok(&mut fx.e.svm, with_fresh_pv_receipt(ix_deposit_pv_open(fx.pv_prog, fx.vault, rec_kp.pubkey(), newcomer.pubkey(), tok,
            fx.e.dex, fx.pfl, fx.e.mint, fx.e.dex_vault, TOKEN_PROGRAM_ID, fx.e.prog_id, deposit, &[fx.mkt], fx.amm.unwrap(), &[fx.feed])),
            &fx.e.payer, &[&fx.e.payer, &newcomer, &rec_kp]);
        let minted = read_u64(&fx.e.svm, &rec_kp.pubkey(), PVR_SHARES);
        let before = fx.snap();
        let fee = before.accrued;
        let (_, to_lp) = expected_split(fee);
        let value_before = share_value(&before, minted);
        fx.crank();
        let after = fx.snap();
        assert_paid(&before, &after, fee, 0, &format!("capture k={k}"));
        let value_after = share_value(&after, minted);
        let captured = value_after - value_before;
        let c = before.pfl_capital as u128 + before.pfl_locked as u128;
        let s = before.pv_shares as u128;
        let formula = minted as u128 * (c + to_lp as u128) / s - minted as u128 * c / s;
        assert_eq!(captured, formula, "k={k}: captured value");
        let pro_rata = to_lp as u128 * minted as u128 / s;
        assert!(captured.abs_diff(pro_rata) <= 1, "k={k}: captured {captured} is not the pro-rata share {pro_rata}");
        assert!(captured > 0, "k={k}: nothing captured");
        println!("PERPUP_FEE_SPLITTER_CAPTURE {{\"k\":{k},\"poolBefore\":{pool},\"deposit\":{deposit},\"lpFee\":{to_lp},\"newcomerShares\":{minted},\"totalShares\":{s},\"captured\":{captured},\"capturedBpsOfLpFee\":{}}}",
            captured * 10_000 / to_lp as u128);
    }
}

fn spl_transfer_ix(src: Address, dst: Address, owner: Address, amount: u64) -> Instruction {
    let mut data = vec![3u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: TOKEN_PROGRAM_ID,
        accounts: vec![AccountMeta::new(src, false), AccountMeta::new(dst, false), AccountMeta::new_readonly(owner, true)],
        data,
    }
}

const SPL_AUTHORITY_ACCOUNT_OWNER: u8 = 2;
const SPL_AUTHORITY_CLOSE_ACCOUNT: u8 = 3;

/// SPL Token `SetAuthority` (instruction 6): `[6, authority_type, 1, new_authority(32)]`.
fn spl_set_authority_ix(account: Address, current: Address, authority_type: u8, new_authority: Address) -> Instruction {
    let mut data = vec![6u8, authority_type, 1u8];
    data.extend_from_slice(new_authority.as_ref());
    Instruction {
        program_id: TOKEN_PROGRAM_ID,
        accounts: vec![AccountMeta::new(account, false), AccountMeta::new_readonly(current, true)],
        data,
    }
}
