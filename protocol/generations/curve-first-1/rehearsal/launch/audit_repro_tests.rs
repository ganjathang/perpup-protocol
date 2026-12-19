// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Regression tests for the findings of the two security reviews of curve-first-1, run against the same pinned
// executables as launch_tests.rs (Core, Oracle Adapter, Vault and Matcher at percolator-lean f8be70ef, and the
// draft-profile Launch, FEED and fee splitter). It is a child module of launch_tests.rs and uses its harness.
//
// Every test asserts the CURRENT behaviour of this generation, defect included, with exact amounts and error
// codes. Each carries an `Intended:` note with the behaviour the next generation has to show instead: when a fix
// lands, the test fails and is rewritten to that note. Where a finding did not reproduce as reported, the test
// keeps the observed behaviour and its comment states the correction.
// Measured figures are printed as `PERPUP_LAUNCH {"finding":...}` lines.
use super::*;

const STATUS_ACTIVE: u8 = 0;
const STATUS_WINDDOWN: u8 = 1;
const PFL_TOTAL_IM: usize = 104;
const LEG_SIDE: usize = 1;
const LEG_MARKET_ID: usize = 8;
const LEG_RAW_BASIS: usize = 48;
const LEG_POS_PNL: usize = 64;
const LEG_LOCKED_MM: usize = 96;
const SIDE_LONG: u8 = 1;
const SIDE_SHORT: u8 = 2;
/// Upstream Core (Layout.lean PErr).
const CORE_INVALID_STATUS: u32 = 101;
const CORE_ORACLE_NOT_STALE: u32 = 105;
const CORE_INSUFFICIENT_FUNDS: u32 = 108;
/// Upstream Vault (PercolatorVault.lean VErr).
const VAULT_SPOT_DIVERGED: u32 = 509;
const VAULT_IM_CAP_EXCEEDED: u32 = 510;
/// Upstream Matcher (OracleAmmMatcher.lean AErr).
const MATCHER_INV_CAP_EXCEEDED: u32 = 602;
const MATCHER_ORACLE_DIVERGED: u32 = 604;
/// The Launch (Launch.lean): badState, badAmount.
const LAUNCH_BAD_STATE: u32 = 900;
const LAUNCH_BAD_AMOUNT: u32 = 902;
/// Dead shares the Vault keeps at its first deposit (PercolatorVault.lean DEAD_PV_SHARES).
const DEAD_VAULT_SHARES: u64 = 1_000;

fn status(e: &Env, m: &Migration) -> u8 { read_u8(&e.svm, &m.market, MKT_STATUS) }
fn mark(e: &Env, m: &Migration) -> u64 { read_u64(&e.svm, &m.market, MKT_MARK_PRICE) }
fn vault_im(e: &Env, m: &Migration) -> u64 { read_u64(&e.svm, &m.portfolio, PFL_TOTAL_IM) }
fn vault_capital(e: &Env, m: &Migration) -> u64 { pfl_total_capital(&e.svm, &m.portfolio) }
fn accrued(e: &Env, m: &Migration) -> u64 { read_u64(&e.svm, &m.market, MKT_REWARD_ACCRUED) }
fn feed_of(e: &Env, c: &Curve) -> Address { feed_address(&e.feed_owner, &c.mint) }

fn evidence_of(e: &Env, c: &Curve) -> Evidence {
    Evidence { a: record_address(&e.feed_owner, &c.mint, FEED_VENUES[0].0), b: record_address(&e.feed_owner, &c.mint, FEED_VENUES[1].0),
        feed: feed_of(e, c) }
}

/// (side, raw basis, pending positive PnL, locked maintenance margin) of the portfolio's leg in the market.
fn leg(e: &Env, pfl: &Address, m: &Migration) -> Option<(u8, u64, u64, u64)> {
    let id = read_u64(&e.svm, &m.market, MKT_MARKET_ID);
    (0..8).map(|i| LEG_HEADER + i * LEG_STRIDE)
        .find(|&b| read_u8(&e.svm, pfl, b) != 0 && read_u64(&e.svm, pfl, b + LEG_MARKET_ID) == id)
        .map(|b| (read_u8(&e.svm, pfl, b + LEG_SIDE), read_u64(&e.svm, pfl, b + LEG_RAW_BASIS),
            read_u64(&e.svm, pfl, b + LEG_POS_PNL), read_u64(&e.svm, pfl, b + LEG_LOCKED_MM)))
}

/// "ok" or the custom error code of a refused transaction.
fn outcome(r: &Result<u64, String>) -> String {
    match r {
        Ok(_) => "ok".to_string(),
        Err(e) => e.split("Custom(").nth(1).and_then(|t| t.split(')').next()).map(str::to_string).unwrap_or_else(|| e.clone()),
    }
}

fn crank_ix(e: &Env, m: &Migration, feed: Address) -> Instruction {
    Instruction { program_id: e.adapter, data: vec![1], accounts: vec![
        AccountMeta::new_readonly(m.adapter, false), AccountMeta::new(m.market, false), AccountMeta::new_readonly(feed, false),
        AccountMeta::new_readonly(m.oracle, false), AccountMeta::new_readonly(e.core, false)] }
}

/// Both venues at `price` (venue A with confidence `conf`) and their aggregate, at the current slot and time.
fn publish_at(e: &mut Env, c: &Curve, price: u64, conf: u64) -> Address {
    let payer = e.payer.insecure_clone();
    publish_two_venues(&mut e.svm, e.feed_owner, &payer, c.mint, price, price, conf, e.slot, e.ts)
        .unwrap_or_else(|err| panic!("FEED publication at {price} failed: {err}")).2
}

/// One publisher round and one Adapter crank `slots` slots and one second later. Returns the market's mark.
fn oracle_step(e: &mut Env, c: &Curve, m: &Migration, price: u64, conf: u64, slots: u64) -> u64 {
    e.advance(slots, 1);
    let feed = publish_at(e, c, price, conf);
    let ix = crank_ix(e, m, feed);
    e.ok(ix, &[]);
    mark(e, m)
}

/// What a claim needs first while the vault holds a position: in the claim's own slot a crank on a fresh feed
/// and a refresh of the vault portfolio's leg.
fn align_vault(e: &mut Env, c: &Curve, m: &Migration, price: u64, conf: u64) -> u64 {
    let mark = oracle_step(e, c, m, price, conf, 2);
    let ix = ix_refresh_leg(e.core, e.dex, m.market, m.portfolio, false);
    e.ok(ix, &[]);
    mark
}

struct Taker { kp: Keypair, tok: Address, pfl: Address }

fn portfolio(e: &mut Env, owner: &Keypair, tok: Address, deposit: u64) -> Address {
    let pfl = create_prog_acc(&mut e.svm, &e.core, PFL_SIZE);
    let ix = ix_init_portfolio(e.core, e.dex, pfl, owner.pubkey());
    e.ok(ix, &[owner]);
    let ix = ix_deposit_collateral(e.core, e.dex, pfl, owner.pubkey(), tok, e.quote, e.dex_vault, TOKEN_PROGRAM_ID, deposit);
    e.ok(ix, &[owner]);
    pfl
}

fn taker(e: &mut Env, deposit: u64) -> Taker {
    let kp = Keypair::new();
    e.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut e.svm, &e.quote, &kp.pubkey(), deposit);
    let pfl = portfolio(e, &kp, tok, deposit);
    Taker { kp, tok, pfl }
}

/// The taker buys (`long`) or sells `qty` against the vault through the Matcher, netted (mode 4), no limit price.
fn vault_trade(e: &Env, c: &Curve, m: &Migration, t: &Taker, long: bool, qty: u64) -> Instruction {
    ix_trade_with_matcher(e.core, e.dex, m.market, t.pfl, t.kp.pubkey(), m.portfolio, e.matcher, m.ctx, Some(feed_of(e, c)),
        4, long, qty, 0)
}

fn splitter_crank_ix(e: &Env, m: &Migration) -> Instruction {
    let bump = Address::find_program_address(&[SPLITTER_SEED_TAG, m.market.as_ref(), m.vault.as_ref()], &e.splitter).1;
    let w = |a: Address| AccountMeta::new(a, false);
    let r = |a: Address| AccountMeta::new_readonly(a, false);
    Instruction { program_id: e.splitter, data: vec![0, bump], accounts: vec![w(m.market), r(m.vault), r(m.recipient), w(m.split_escrow),
        w(e.treasury), w(e.dex), w(m.portfolio), r(e.quote), w(e.dex_vault), r(TOKEN_PROGRAM_ID), r(e.core)] }
}

fn spl_transfer(from: Address, to: Address, owner: Address, amount: u64) -> Instruction {
    let mut data = vec![3u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_PROGRAM_ID, data, accounts: vec![AccountMeta::new(from, false), AccountMeta::new(to, false),
        AccountMeta::new_readonly(owner, true)] }
}

fn spl_burn(account: Address, mint: Address, owner: Address, amount: u64) -> Instruction {
    let mut data = vec![8u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_PROGRAM_ID, data, accounts: vec![AccountMeta::new(account, false), AccountMeta::new(mint, false),
        AccountMeta::new_readonly(owner, true)] }
}

/// The payout of a claim of `shares` curve shares from a flat vault, after the claim has settled accrued fees.
fn flat_claim_expected(e: &Env, c: &Curve, m: &Migration, shares: u64) -> u64 {
    let (supply, held, tot) = (e.supply(c), read_u64(&e.svm, &m.receipt, PVR_SHARES), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let fees = if e.svm.get_account(&m.market).map(|a| a.lamports).unwrap_or(0) == 0 { 0 } else { accrued(e, m) };
    let cap = vault_capital(e, m) + fees - md(fees, SPLITTER_TREASURY_BPS, BPS);
    let burn = if shares == supply { held } else { md(shares, held, supply) };
    md(burn, cap, tot)
}

/// N-1 (High). Graduate creates every market with an empty bad-debt buffer and a minimum maintenance margin of
/// one atom, and upstream moves a market to wind-down inside the instruction that books bad debt against an empty
/// buffer (Kernels.lean settleAndRefreshLeg). Anyone holding two portfolios opens a one-unit long against a
/// one-unit short between them (Core op 11, no Matcher, no vault involved): one atom of fee and one atom of margin
/// per side. Losses are rounded up to whole atoms, so the first adverse tick of the mark consumes the long's whole
/// margin on a refresh and the second leaves one atom of bad debt for a permissionless Liquidate (mode 0).
///
/// Reproduced. The market leaves Active for good at a cost of 4 atoms (0.000004 USDC) plus refundable rent, two
/// mark moves of 0.1 % after the positions exist. No LP capital is lost: the only remaining exit is the wind-down
/// path, and the mint's one curve of the generation has already graduated.
///
/// Intended: a market leaves Active through bad debt only after losses that exceed a funded buffer; a position
/// cannot be opened with margin that one rounding step consumes. With the next generation the Liquidate below
/// leaves the market Active (or the dust trade is refused).
#[test]
fn launch_audit_n1_dust_bad_debt_winds_down_a_graduated_market() {
    const P: u64 = 1_000_000;
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [0xA1; 32], P, P);
    assert_eq!(read_u64(&e.svm, &m.market, MKT_BUFFER), 0, "the market is created with an empty bad-debt buffer");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_MIN_MM), 1, "minimum maintenance margin of one atom");
    oracle_step(&mut e, &c, &m, P, P / 1_000, 2);

    let attacker = Keypair::new();
    e.svm.airdrop(&attacker.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut e.svm, &e.quote, &attacker.pubkey(), 4);
    let long = portfolio(&mut e, &attacker, tok, 2);
    let short = portfolio(&mut e, &attacker, tok, 2);
    let ix = ix_trade(e.core, e.dex, m.market, long, attacker.pubkey(), short, attacker.pubkey(), 0, 1);
    e.ok(ix, &[&attacker]);
    assert_eq!(e.bal(&tok), 0, "the attacker's whole outlay is 4 atoms");
    assert_eq!(leg(&e, &long, &m), Some((SIDE_LONG, 1, 0, 1)), "long of one unit with one atom of locked margin");
    assert_eq!(leg(&e, &short, &m), Some((SIDE_SHORT, 1, 0, 1)));
    assert_eq!((pfl_total_capital(&e.svm, &long), accrued(&e, &m)), (1, 2), "one atom of fee per side");
    assert_eq!(vault_im(&e, &m), 0, "the vault is not involved");

    // First adverse tick: the loss of 0.001 atoms is rounded up to one atom and consumes the whole margin.
    assert_eq!(oracle_step(&mut e, &c, &m, P - 1_000, P / 1_000, 2), P - 1_000);
    let ix = ix_refresh_leg(e.core, e.dex, m.market, long, false);
    e.ok(ix, &[]);
    assert_eq!((pfl_total_capital(&e.svm, &long), status(&e, &m)), (0, STATUS_ACTIVE));

    // Second adverse tick: one atom of loss against nothing. Liquidate (mode 0) is permissionless.
    assert_eq!(oracle_step(&mut e, &c, &m, P - 2_000, P / 1_000, 2), P - 2_000);
    let ix = ix_liquidate(e.core, e.dex, m.market, long, tok, e.quote, e.dex_vault, TOKEN_PROGRAM_ID);
    e.ok(ix, &[]);
    assert_eq!(status(&e, &m), STATUS_WINDDOWN, "one atom of bad debt moved the market to wind-down");
    assert_eq!(read_u64(&e.svm, &m.market, MKT_CUM_BAD_DEBT_PAID), 0, "no buffer existed to absorb it");
    println!("PERPUP_LAUNCH {{\"finding\":\"N-1\",\"price\":{P},\"attackerOutlayAtoms\":4,\"markMovesAfterEntry\":2,\"moveBpsEach\":10,\"badDebtAtoms\":1,\"status\":\"windDown\"}}");

    // Irreversible: the oracle can no longer be cranked and the vault opens nothing.
    e.advance(2, 1);
    let feed = publish_at(&mut e, &c, P - 2_000, P / 1_000);
    let ix = crank_ix(&e, &m, feed);
    e.err(ix, &[], CORE_INVALID_STATUS, "crank of a market in wind-down");
    let t = taker(&mut e, POS_SCALE);
    let ix = vault_trade(&e, &c, &m, &t, true, 1_000);
    e.err(ix, &[&t.kp], CORE_INVALID_STATUS, "opening against the vault after wind-down");

    // No LP funds are lost: the remaining short is cleared, the market resolved, and the holder claims all.
    assert_eq!(vault_capital(&e, &m), TARGET_NET);
    let ix = ix_clear_dead_leg(e.core, e.dex, m.market, short);
    e.ok(ix, &[]);
    e.advance(MARKET_EXIT_WINDOW_SLOTS + 1, 10);
    let ix = ix_resolve_market(e.core, e.dex, m.market);
    e.ok(ix, &[]);
    let all = e.bal(&u.shares);
    let expected = flat_claim_expected(&e, &c, &m, all);
    let q0 = e.bal(&u.quote);
    let ix = ix_claim(&e, &u, &c, &m, all, expected, None);
    e.ok(ix, &[&u.kp]);
    println!("PERPUP_LAUNCH {{\"finding\":\"N-1\",\"holderPayoutAfterResolution\":{}}}", e.bal(&u.quote) - q0);
    assert_eq!(e.bal(&u.quote) - q0, expected);
    assert_eq!(expected, 499_999_002, "the holder recovers the reserve less the value of the dead shares, plus the dust fees");
}

/// Opens a market at E6 price `p`, lets a taker buy about one USDC of notional from the vault, then publishes
/// `p + 1` and cranks `slots` slots after the previous crank. Returns the environment and the new mark.
fn mark_after_feed_plus_one(mint: u8, p: u64, slots: u64) -> (Env, Curve, Migration, User, u64) {
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [mint; 32], p, p);
    oracle_step(&mut e, &c, &m, p, 1, 2);
    let t = taker(&mut e, 10 * POS_SCALE);
    let ix = vault_trade(&e, &c, &m, &t, true, md(POS_SCALE, POS_SCALE, p));
    e.try_send(&[ix], &[&t.kp]).unwrap_or_else(|err| panic!("opening at price {p}: {err}"));
    assert!(vault_im(&e, &m) > 0, "the vault holds a position");
    let after = oracle_step(&mut e, &c, &m, p + 1, 1, slots);
    assert_eq!(read_u64(&e.svm, &m.market, MKT_LAST_ORACLE_SLOT), e.slot, "the crank succeeded and renewed the oracle slot");
    (e, c, m, u, after)
}

/// H-1 (High). For a market with open interest the Adapter moves the mark by at most floor(mark x 75 / 10,000)
/// per crank, or floor(mark x 37 / 10,000) when the previous crank was one slot earlier. That is zero for E6
/// prices up to 133, and up to 270 at a one-slot cadence. The crank still succeeds and renews the oracle slot.
///
/// Reproduced, with the lower bound of the hardening report corrected: the Matcher opens positions down to E6
/// price 20 at the publisher's minimum confidence of one unit (not "roughly 25 to 30"); 20 is also the lowest
/// price the publisher's confidence rule admits. The frozen-mark range is therefore 20 to 133 at every cadence
/// and 134 to 270 at a one-slot cadence. At price 50 with a vault position and the feed at 51: every claim fails
/// with Vault 509 (mark and feed must be equal), and after 4,000 slots of regular cranks the market is still not
/// stale (StartWindDown: Core 105). The claim works again only when the feed returns to exactly 50.
///
/// Intended: no price is accepted (by FEED and at Graduate) at which a market's mark cannot follow the feed, and
/// a market whose mark cannot follow a differing feed becomes stale. With the next generation, a market at these
/// prices does not graduate or the mark reaches the feed in a bounded number of cranks.
#[test]
fn launch_audit_h1_low_price_mark_frozen_claims_blocked_never_stale() {
    let (mut e, c, m, u, after) = mark_after_feed_plus_one(0xB1, 50, 2);
    assert_eq!(after, 50, "the feed is 51, the crank succeeded, the mark did not move");
    let ev = evidence_of(&e, &c);
    let ix = ix_refresh_leg(e.core, e.dex, m.market, m.portfolio, false);
    e.ok(ix, &[]);
    let half = e.bal(&u.shares) / 2;
    let ix = ix_claim(&e, &u, &c, &m, half, 1, Some(&ev));
    e.err(ix, &[&u.kp], VAULT_SPOT_DIVERGED, "claim with the mark frozen below the feed");

    // 4,000 slots of live publisher and cranks: the mark stays, the oracle slot is renewed, no wind-down.
    let stranger = Keypair::new();
    e.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    for _ in 0..4 {
        assert_eq!(oracle_step(&mut e, &c, &m, 51, 1, 1_000), 50);
    }
    let ix = ix_start_wind_down(e.core, m.market, stranger.pubkey());
    e.err(ix, &[&stranger], CORE_ORACLE_NOT_STALE, "wind-down while cranks renew the oracle slot");
    assert_eq!(align_vault(&mut e, &c, &m, 51, 1), 50);
    let ix = ix_claim(&e, &u, &c, &m, half, 1, Some(&ev));
    e.err(ix, &[&u.kp], VAULT_SPOT_DIVERGED, "claim 4,000 slots later");
    // The lock ends only when the feed is the frozen integer again.
    assert_eq!(align_vault(&mut e, &c, &m, 50, 1), 50);
    let ix = ix_claim(&e, &u, &c, &m, half, 1, Some(&ev));
    e.ok(ix, &[&u.kp]);

    // Range boundaries, feed one unit above the mark. (price, slots since the previous crank, mark afterwards).
    let cases: [(u64, u64, u64); 7] = [(20, 2, 20), (133, 2, 133), (134, 2, 135), (134, 1, 134), (270, 1, 270), (270, 2, 271), (271, 1, 272)];
    for (i, (p, slots, expected)) in cases.into_iter().enumerate() {
        let (_e, _c, _m, _u, after) = mark_after_feed_plus_one(0xB2 + i as u8, p, slots);
        println!("PERPUP_LAUNCH {{\"finding\":\"H-1\",\"price\":{p},\"slotsSincePreviousCrank\":{slots},\"feed\":{},\"markAfterCrank\":{after}}}", p + 1);
        assert_eq!(after, expected, "price {p}, cadence {slots}");
    }
}

/// One capture at a deposit of `multiple` times the vault's capital. Returns (fees accrued, LP part of them,
/// depositor's profit, incumbents' gain).
fn m1_capture(mint: u8, multiple: u64, crank_first: bool) -> (u64, u64, i128, u64) {
    let mut e = Env::new();
    let (c, m, _ev, _u) = graduated(&mut e, [mint; 32], PRICE_A, PRICE_B);
    oracle_step(&mut e, &c, &m, PRICE_MEAN, PRICE_MEAN / 1_000, 2);
    // A taker opens 5 USDC of notional against the vault and closes it again: fees accrue, the vault is flat.
    let t = taker(&mut e, 50 * POS_SCALE);
    let qty = md(POS_SCALE, POS_SCALE, PRICE_MEAN) * 5;
    for long in [true, false] {
        let ix = vault_trade(&e, &c, &m, &t, long, qty);
        e.ok(ix, &[&t.kp]);
    }
    assert_eq!(vault_im(&e, &m), 0, "the vault is flat again");
    let fees = accrued(&e, &m);
    let lp_part = fees - md(fees, SPLITTER_TREASURY_BPS, BPS);
    let pool = vault_capital(&e, &m);
    let total_shares = read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES);

    let x = pool * multiple;
    let bot = Keypair::new();
    e.svm.airdrop(&bot.pubkey(), 1_000_000_000).unwrap();
    let bot_tok = create_tok_acc(&mut e.svm, &e.quote, &bot.pubkey(), x);
    let receipt = Keypair::new();
    create_prog_acc_at(&mut e.svm, receipt.pubkey(), &e.vault_prog, PV_REC_SIZE);
    let minted = md(x, total_shares, pool + if crank_first { lp_part } else { 0 });
    let deposit = with_fresh_pv_receipt(ix_deposit_pv(e.vault_prog, m.vault, receipt.pubkey(), bot.pubkey(), bot_tok, e.dex, m.portfolio,
        e.quote, e.dex_vault, TOKEN_PROGRAM_ID, e.core, x));
    let withdraw = ix_withdraw_pv(e.vault_prog, m.vault, receipt.pubkey(), bot.pubkey(), bot_tok, e.dex, m.portfolio, m.vault_auth,
        e.quote, e.dex_vault, TOKEN_PROGRAM_ID, e.core, minted);
    let crank = splitter_crank_ix(&e, &m);
    // ONE transaction, capital needed only inside it.
    let ixs = if crank_first { vec![crank, deposit, withdraw] } else { vec![deposit, crank, withdraw] };
    e.try_send(&ixs, &[&bot, &receipt]).unwrap_or_else(|err| panic!("deposit, crank, withdraw in one transaction: {err}"));
    assert_eq!(accrued(&e, &m), 0, "the crank settled the fees");
    let profit = e.bal(&bot_tok) as i128 - x as i128;
    let expected = md(minted, pool + x + lp_part, total_shares + minted) as i128 - x as i128;
    assert_eq!(profit, expected, "profit follows the share arithmetic");
    (fees, lp_part, profit, vault_capital(&e, &m) - pool)
}

/// M-1 (Medium). Trading fees wait in the market's reward account until the splitter is cranked; the crank adds
/// 80 % of them to the vault portfolio's capital. The Vault has no lockup and prices shares on that capital, so
/// one transaction of DepositVault, splitter Crank, WithdrawVault on a flat vault takes the depositor's pro-rata
/// share of fees that accrued before it arrived.
///
/// Reproduced. Of 30,000 atoms of fees (one 5 USDC round trip) 24,000 are the LP part. A deposit of 1, 10 and 100
/// times the vault captures 12,000, 21,818 and 23,762 of them: 50.0 %, 90.9 % and 99.0 % (X / (pool + X)). The
/// same three instructions with the crank first lose one atom to rounding.
///
/// Intended: nothing owed to LPs sits outside the vault's share value across an ownership change, so deposit,
/// any permissionless instruction, withdraw returns at most the deposit. With the next generation `profit` is at
/// most zero for every multiple.
#[test]
fn launch_audit_m1_atomic_deposit_crank_withdraw_captures_lp_fees() {
    let mut measured = Vec::new();
    for (i, multiple) in [1u64, 10, 100].into_iter().enumerate() {
        let (fees, lp_part, profit, incumbents) = m1_capture(0xC1 + i as u8, multiple, false);
        let captured_bps = profit as u64 * BPS / lp_part;
        println!("PERPUP_LAUNCH {{\"finding\":\"M-1\",\"depositMultipleOfVault\":{multiple},\"feesAccrued\":{fees},\"lpPart\":{lp_part},\"depositorProfit\":{profit},\"incumbentsReceived\":{incumbents},\"capturedBpsOfLpPart\":{captured_bps}}}");
        assert_eq!(profit as u64 + incumbents, lp_part, "the LP part is split between the depositor and the incumbents");
        measured.push((fees, lp_part, profit, captured_bps));
    }
    assert_eq!(measured, vec![(30_000, 24_000, 12_000, 5_000), (30_000, 24_000, 21_818, 9_090), (30_000, 24_000, 23_762, 9_900)],
        "(fees, LP part, depositor's profit, captured bps of the LP part) at 1, 10 and 100 times the vault");
    // Control: the crank placed before the deposit leaves nothing to capture.
    let (_, _, profit, _) = m1_capture(0xC4, 100, true);
    println!("PERPUP_LAUNCH {{\"finding\":\"M-1\",\"control\":\"crankFirst\",\"depositorProfit\":{profit}}}");
    assert_eq!(profit, -1, "crank first: nothing to capture, one atom of rounding lost");
}

/// H-2 (High), the part about price drift after entry. Graduate turns the notional caps into quantities at the
/// migration price (inventory 33.33 USDC -> 332,667 units at 100.2). The Matcher checks the quantity cap and the
/// 10 % initial-margin entry cap only when a fill adds inventory; nothing re-checks them as the price moves.
///
/// Reproduced. A taker fills the vault's inventory to the cap (the next unit is refused: Matcher 602), then the
/// price triples at the oracle's 0.75 % per crank (148 cranks). The vault loses 66.67 USDC: 2.0 times the
/// published inventory cap of 33.33 USDC and 13.3 % of the reserve, to one position that was inside every cap at
/// entry; the taker's portfolio gains the same. During the ramp a claim fails with Vault 509 while the mark is
/// behind the feed. Afterwards the capital that must stay behind (five times initial margin) has grown from
/// 55.57 to 166.70 USDC while equity fell from 500.16 to 433.49 USDC, and the sole holder's claim of everything
/// fails in Core with 108. The position is still inside the 10 % entry cap at this multiple (IM 7.7 % of equity).
///
/// Intended: an LP's loss from one market's inventory is bounded by a stated function of the published caps for
/// any price path the oracle can deliver (a price band that halts the market, or caps evaluated in quote terms).
/// With the next generation the ramp below stops before `loss` exceeds that bound.
#[test]
fn launch_audit_h2_price_drift_after_entry_exceeds_notional_caps() {
    const MULTIPLE: u64 = 3;
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [0xD1; 32], PRICE_A, PRICE_B);
    let conf = |p: u64| p / 1_000;
    oracle_step(&mut e, &c, &m, PRICE_MEAN, conf(PRICE_MEAN), 2);
    let max_inventory = md(MATCHER_MAX_INVENTORY_NOTIONAL, POS_SCALE, PRICE_MEAN);
    let max_fill = md(MATCHER_MAX_FILL_NOTIONAL, POS_SCALE, PRICE_MEAN);
    let t = taker(&mut e, 20 * POS_SCALE);
    let mut filled = 0;
    while filled < max_inventory {
        let qty = max_fill.min(max_inventory - filled);
        let ix = vault_trade(&e, &c, &m, &t, true, qty);
        e.ok(ix, &[&t.kp]);
        filled += qty;
    }
    assert_eq!(leg(&e, &m.portfolio, &m).map(|l| (l.0, l.1)), Some((SIDE_SHORT, max_inventory)), "the vault is short the whole inventory cap");
    let ix = vault_trade(&e, &c, &m, &t, true, 1);
    e.err(ix, &[&t.kp], MATCHER_INV_CAP_EXCEEDED, "one unit beyond the inventory cap");
    let (cap0, im0, taker0) = (vault_capital(&e, &m), vault_im(&e, &m), pfl_total_capital(&e.svm, &t.pfl));
    assert!(im0 <= cap0 / 10, "inside the Matcher's entry cap: IM {im0}, equity {cap0}");

    // The price triples. The mark follows at 0.75 % per crank (cranks two slots apart).
    let target = PRICE_MEAN * MULTIPLE;
    let ev = evidence_of(&e, &c);
    let mut cranks = 0;
    while mark(&e, &m) < target {
        oracle_step(&mut e, &c, &m, target, conf(target), 2);
        cranks += 1;
        if cranks == 10 {
            // Mid-ramp, vault leg refreshed in the claim's slot: mark below feed, the claim is refused.
            let ix = ix_refresh_leg(e.core, e.dex, m.market, m.portfolio, false);
            e.ok(ix, &[]);
            let ix = ix_claim(&e, &u, &c, &m, e.bal(&u.shares) / 2, 1, Some(&ev));
            e.err(ix, &[&u.kp], VAULT_SPOT_DIVERGED, "claim during the ramp");
        }
    }
    assert_eq!(mark(&e, &m), target);
    for pfl in [m.portfolio, t.pfl] {
        let ix = ix_refresh_leg(e.core, e.dex, m.market, pfl, false);
        e.ok(ix, &[]);
    }
    let (cap1, im1, taker1) = (vault_capital(&e, &m), vault_im(&e, &m), pfl_total_capital(&e.svm, &t.pfl));
    let loss = cap0 - cap1;
    println!("PERPUP_LAUNCH {{\"finding\":\"H-2\",\"priceMultiple\":{MULTIPLE},\"cranks\":{cranks},\"inventoryUnits\":{max_inventory},\"inventoryCapNotional\":{MATCHER_MAX_INVENTORY_NOTIONAL},\"vaultEquityAtEntry\":{cap0},\"vaultImAtEntry\":{im0},\"vaultEquityAfter\":{cap1},\"vaultImAfter\":{im1},\"vaultLoss\":{loss},\"takerGain\":{},\"lossBpsOfReserve\":{},\"lossBpsOfInventoryCap\":{},\"mustStayAtEntry\":{},\"mustStayAfter\":{}}}",
        taker1 - taker0, loss * BPS / TARGET_NET, loss * BPS / MATCHER_MAX_INVENTORY_NOTIONAL, 5 * im0, 5 * im1);
    let exact = md_ceil(max_inventory, target - PRICE_MEAN, POS_SCALE);
    assert!(loss >= exact && loss <= exact + 2, "loss {loss} vs quantity x price change {exact}");
    assert_eq!((cranks, cap0, im0, cap1, im1), (148, 500_156_489, 11_113_301, 433_490_021, 33_339_901), "cranks, equity and IM at entry and after");
    assert_eq!((loss, taker1 - taker0), (66_666_468, 66_666_466), "the vault's loss and the taker's gain (2 atoms of rounding stay in the market)");
    assert_eq!(loss * BPS / MATCHER_MAX_INVENTORY_NOTIONAL, 19_999, "the loss is (multiple - 1) x the published inventory cap");
    // With mark and feed equal again the sole holder still cannot leave: five times IM has to stay.
    assert_eq!(align_vault(&mut e, &c, &m, target, conf(target)), target);
    let all = e.bal(&u.shares);
    let ix = ix_claim(&e, &u, &c, &m, all, 1, Some(&ev));
    e.err(ix, &[&u.kp], CORE_INSUFFICIENT_FUNDS, "claim of everything after the ramp");
}

/// The sole holder's claim of everything while a taker holds a long of `qty` units against the vault.
/// Returns (vault IM, equity that the claim would leave, outcome, outcome of a claim of 99.9 %).
fn m4_last_claim(mint: u8, qty: u64) -> (u64, u64, String, String) {
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [mint; 32], PRICE_A, PRICE_B);
    let conf = PRICE_MEAN / 1_000;
    oracle_step(&mut e, &c, &m, PRICE_MEAN, conf, 2);
    let t = taker(&mut e, 10 * POS_SCALE);
    let ix = vault_trade(&e, &c, &m, &t, true, qty);
    e.ok(ix, &[&t.kp]);
    assert_eq!(align_vault(&mut e, &c, &m, PRICE_MEAN, conf), PRICE_MEAN, "mark equals feed: the 509 gate is satisfied");
    let ev = evidence_of(&e, &c);
    let all = e.bal(&u.shares);
    assert_eq!(all, e.supply(&c), "the last holder");
    let im = vault_im(&e, &m);
    let fees = accrued(&e, &m);
    let cap = vault_capital(&e, &m) + fees - md(fees, SPLITTER_TREASURY_BPS, BPS);
    let left = cap - md(read_u64(&e.svm, &m.receipt, PVR_SHARES), cap, read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    let ix = ix_claim(&e, &u, &c, &m, all, 1, Some(&ev));
    let before = snapshot(&e, &[ix.clone()]);
    let full = e.try_send(&[ix], &[&u.kp]);
    let mut partial = "not tried".to_string();
    if full.is_err() {
        assert_unchanged(&e, &before, &e.payer.pubkey(), "refused last claim");
        let r = e.try_send(&[ix_claim(&e, &u, &c, &m, all - all / 1_000, 1, Some(&ev))], &[&u.kp]);
        partial = outcome(&r);
    }
    (im, left, outcome(&full), partial)
}

/// M-4 (Medium). A paying WithdrawVault must leave the vault portfolio with initial margin of at most a fifth
/// of its remaining equity (Vault 510, imCapExceeded). The last holder's claim pays out everything except the
/// value of the Vault's 1,000 dead shares, so a tiny counter-position is enough to refuse it.
///
/// Partially reproduced; the finding is corrected in two points.
/// 1. Not "any open leg, even one atom of initial margin". The dead shares leave about 1,000 atoms of equity, so
///    the claim is refused once vault IM exceeds 200 atoms. At price 100.2 a long of 5 units (IM 168 atoms) does
///    not block the last holder; 6 units (IM 201 atoms, notional 0.0006 USDC, held with 0.0002 USDC of margin)
///    does, for as long as it stays open.
/// 2. The error is Vault 510 only for such dust. From about 0.1 USDC of notional on (1,000 units and more) the
///    same claim fails earlier, in Core, with 108: the payout exceeds the free capital. That is the code the exit
///    guide names.
/// A claim of 99.9 % of the shares succeeds against the 6-unit and 1,000-unit positions; against 5 USDC of
/// notional it still fails with 108, because 0.1 % of the vault is less than five times that position's margin.
///
/// Intended: the last holder can always redeem down to what the open position requires, with one stated error,
/// or can start a bounded exit when a counter-position never closes. With the next generation the 6-unit case
/// either pays (largest claimable amount) or is covered by an exit notice.
#[test]
fn launch_audit_m4_last_lp_blocked_by_dust_counter_position() {
    let five_usdc = md(POS_SCALE, POS_SCALE, PRICE_MEAN) * 5;
    let mut seen = Vec::new();
    for (i, qty) in [1u64, 5, 6, 1_000, five_usdc].into_iter().enumerate() {
        let (im, left, full, partial) = m4_last_claim(0xE1 + i as u8, qty);
        println!("PERPUP_LAUNCH {{\"finding\":\"M-4\",\"takerLongUnits\":{qty},\"notionalAtoms\":{},\"vaultIm\":{im},\"equityLeftByLastClaim\":{left},\"gate\":{},\"claimAll\":\"{full}\",\"claim999Permille\":\"{partial}\"}}",
            md_ceil(qty, PRICE_MEAN, POS_SCALE), left / 5);
        seen.push((qty, im, left, full, partial));
    }
    let row = |qty: u64, im: u64, full: &str, partial: &str| (qty, im, 1_001u64, full.to_string(), partial.to_string());
    let (gate, funds) = (VAULT_IM_CAP_EXCEEDED.to_string(), CORE_INSUFFICIENT_FUNDS.to_string());
    // (units, vault IM, equity the last claim would leave, claim of everything, claim of 99.9 %)
    assert_eq!(seen, vec![row(1, 34, "ok", "not tried"), row(5, 168, "ok", "not tried"), row(6, 201, &gate, "ok"),
        row(1_000, 33_407, &funds, "ok"), row(five_usdc, 1_666_994, &funds, &funds)]);
}

/// A market in wind-down whose vault portfolio holds a flat leg with pending profit: a taker bought 5 USDC of
/// notional from the vault, the mark fell 7 %, the publisher stopped, anyone started the wind-down and cleared
/// both legs. Returns the pending profit (Core defers a winner's PnL to ClaimResolved once a market is not Active).
fn wound_down_with_vault_profit(e: &mut Env, mint: u8) -> (Curve, Migration, User, u64) {
    let (c, m, _ev, u) = graduated(e, [mint; 32], PRICE_A, PRICE_B);
    oracle_step(e, &c, &m, PRICE_MEAN, PRICE_MEAN / 1_000, 2);
    let t = taker(e, 50 * POS_SCALE);
    let ix = vault_trade(e, &c, &m, &t, true, md(POS_SCALE, POS_SCALE, PRICE_MEAN) * 5);
    e.ok(ix, &[&t.kp]);
    let low = PRICE_MEAN * 90 / 100;
    for _ in 0..10 { oracle_step(e, &c, &m, low, low / 1_000, 2); }
    e.advance(MARKET_MAX_STALENESS_SLOTS + 1, 1_000);
    let stranger = Keypair::new();
    e.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    let ix = ix_start_wind_down(e.core, m.market, stranger.pubkey());
    e.ok(ix, &[&stranger]);
    for pfl in [t.pfl, m.portfolio] {
        let ix = ix_clear_dead_leg(e.core, e.dex, m.market, pfl);
        e.ok(ix, &[]);
    }
    let pending = leg(e, &m.portfolio, &m).expect("the vault's flat leg").2;
    assert!(pending > 0 && vault_im(e, &m) == 0, "flat vault leg with pending profit");
    (c, m, u, pending)
}

fn resolve_and_settle_vault(e: &mut Env, m: &Migration) -> u64 {
    e.advance(MARKET_EXIT_WINDOW_SLOTS + 1, 10);
    let ix = ix_resolve_market(e.core, e.dex, m.market);
    e.ok(ix, &[]);
    let before = vault_capital(e, m);
    let ix = ix_claim_resolved(e.core, e.dex, m.market, m.portfolio);
    e.ok(ix, &[]);
    vault_capital(e, m) - before
}

/// Second review, H1 (High). Between StartWindDown and ClaimResolved the vault portfolio's profit of a cleared
/// leg is pending PnL, not capital. WithdrawVault prices shares on capital alone, and the Launch's Claim burns
/// the holder's shares for that payout. Once ClaimResolved turns the profit into capital it belongs to the
/// shares that are left.
///
/// Reproduced. Pending profit 362,591 atoms. Two holders with equal shares: the one who claims before
/// ClaimResolved is paid 250,020,522, its half of the capital and nothing of the profit; the one who claims
/// afterwards is paid 250,383,114, the whole profit on top. The early claimer forfeits 181,296 atoms to the
/// other holder. With a single holder who claims early, the whole profit ends up behind the Vault's 1,000 dead
/// shares (363,592 atoms of vault capital, no receipt left to redeem them).
///
/// Intended: a claim never transfers a backed entitlement between holders: the Launch settles the vault
/// portfolio's resolved PnL before pricing a burn, or refuses the burn while such PnL is pending. With the next
/// generation the early claim is refused (state unchanged) or both holders receive the same amount.
#[test]
fn launch_audit_r2_h1_claim_during_wind_down_forfeits_backed_profit() {
    // Two holders, equal shares.
    let mut e = Env::new();
    let (c, m, early, pending) = wound_down_with_vault_profit(&mut e, 0xF1);
    let late = e.user(0, &c);
    let half = e.bal(&early.shares) / 2;
    let ix = spl_transfer(early.shares, late.shares, early.kp.pubkey(), half);
    e.ok(ix, &[&early.kp]);
    assert_eq!(e.bal(&early.shares), e.bal(&late.shares), "equal holdings");
    let (q_early, q_late) = (e.bal(&early.quote), e.bal(&late.quote));
    let expected = flat_claim_expected(&e, &c, &m, half);
    let ix = ix_claim(&e, &early, &c, &m, half, expected, None);
    e.ok(ix, &[&early.kp]);
    let paid_early = e.bal(&early.quote) - q_early;
    assert_eq!(paid_early, expected, "the early claim pays its share of capital, exactly the simulated minimum");
    let settled = resolve_and_settle_vault(&mut e, &m);
    assert_eq!(settled, pending, "ClaimResolved turns the whole pending profit into vault capital");
    let expected = flat_claim_expected(&e, &c, &m, half);
    let ix = ix_claim(&e, &late, &c, &m, half, expected, None);
    e.ok(ix, &[&late.kp]);
    let paid_late = e.bal(&late.quote) - q_late;
    println!("PERPUP_LAUNCH {{\"finding\":\"R2-H1\",\"pendingProfit\":{pending},\"earlyClaimerPaid\":{paid_early},\"lateClaimerPaid\":{paid_late},\"difference\":{},\"earlyClaimerForfeited\":{}}}",
        paid_late - paid_early, (paid_late - paid_early) / 2);
    assert_eq!((pending, paid_early, paid_late), (362_591, 250_020_522, 250_383_114));
    assert!((paid_late - paid_early).abs_diff(pending) <= 1, "the late claimer received the early claimer's half as well");

    // One holder who claims everything early: the profit is stranded behind the dead shares.
    let mut e = Env::new();
    let (c, m, sole, pending) = wound_down_with_vault_profit(&mut e, 0xF2);
    let all = e.bal(&sole.shares);
    let expected = flat_claim_expected(&e, &c, &m, all);
    let ix = ix_claim(&e, &sole, &c, &m, all, expected, None);
    e.ok(ix, &[&sole.kp]);
    let settled = resolve_and_settle_vault(&mut e, &m);
    let (stranded, shares_left, receipt_shares) = (vault_capital(&e, &m), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES),
        e.svm.get_account(&m.receipt).map(|a| if a.data.len() >= PVR_SHARES + 8 { u64::from_le_bytes(a.data[PVR_SHARES..PVR_SHARES + 8].try_into().unwrap()) } else { 0 }).unwrap_or(0));
    println!("PERPUP_LAUNCH {{\"finding\":\"R2-H1\",\"case\":\"soleHolderClaimsEarly\",\"pendingProfit\":{pending},\"settledAfterwards\":{settled},\"strandedVaultCapital\":{stranded},\"vaultSharesLeft\":{shares_left},\"curveReceiptShares\":{receipt_shares},\"curveSupply\":{}}}", e.supply(&c));
    assert_eq!((settled, shares_left, receipt_shares, e.supply(&c)), (pending, DEAD_VAULT_SHARES, 0, 0));
    assert_eq!(stranded, 363_592, "the profit is vault capital that only the dead shares stand for");
}

/// Graduates a market at E6 price `p` with aggregate confidence `conf` and tries one opening fill of `qty` units
/// in the given direction against the flat vault.
fn first_opening(mint: u8, p: u64, conf: u64, long: bool, qty: u64) -> String {
    let mut e = Env::new();
    let c = opened(&mut e, [mint; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(&mut e, &u, &c);
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = publish(&mut e, &c, p, p, conf, 0);
    assert_eq!(read_u64(&e.svm, &ev.feed, 81), conf.max(p / 1_000), "aggregate confidence");
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    send_graduate(&mut e, &caller, ix).unwrap_or_else(|err| panic!("graduate at {p} with confidence {conf}: {err}"));
    assert_eq!(e.phase(&c), 2, "graduated: the reserve has left the curve");
    oracle_step(&mut e, &c, &m, p, conf, 2);
    let t = taker(&mut e, 100 * POS_SCALE);
    let r = e.try_send(&[vault_trade(&e, &c, &m, &t, long, qty)], &[&t.kp]);
    outcome(&r)
}

/// Second review, M1 (Medium): "Graduate can create a market whose Matcher refuses both opening directions",
/// reported for a mark of 1,000,000 with aggregate confidence 10,000, on the premise that the Matcher adds twice
/// the confidence to its quote and then enforces a 75 bps execution band.
///
/// Not reproduced as reported; reproduced under a different condition. The band Core hands the Matcher is
/// imBps - mmBps = 1,667 bps, not the 75 bps oracle step. At the reported parameters, and at the widest
/// confidence FEED accepts (5 %, a 10 % quote adjustment), both opening directions fill. Both are refused
/// (Matcher 604, oracleDiverged) only where that band rounds to zero units: E6 prices 1 to 5, at any confidence.
/// Graduate accepts those prices (launch_tests.rs graduates at price 1), so the statement holds for them.
///
/// Intended: Graduate refuses a price and confidence at which the Matcher's first opening quote fails in either
/// direction. With the next generation the price-5 market does not graduate.
#[test]
fn launch_audit_r2_m1_matcher_refuses_both_opening_directions() {
    let mut seen = Vec::new();
    // (price, aggregate confidence, quantity): the reported example, the widest confidence, and the low prices.
    let cases: [(u64, u64, u64); 6] = [(1_000_000, 10_000, 1_000_000), (1_000_000, 50_000, 1_000_000), (1, 0, 1_000_000_000),
        (5, 0, 1_000_000_000), (6, 0, 1_000_000_000), (20, 1, 1_000_000_000)];
    for (i, (p, conf, qty)) in cases.into_iter().enumerate() {
        let buy = first_opening(0x10 + 2 * i as u8, p, conf, true, qty);
        let sell = first_opening(0x11 + 2 * i as u8, p, conf, false, qty);
        println!("PERPUP_LAUNCH {{\"finding\":\"R2-M1\",\"price\":{p},\"aggregateConfidence\":{conf},\"openLong\":\"{buy}\",\"openShort\":\"{sell}\"}}");
        seen.push((p, conf, buy, sell));
    }
    let refused = MATCHER_ORACLE_DIVERGED.to_string();
    let both = |p: u64, conf: u64, r: &str| (p, conf, r.to_string(), r.to_string());
    assert_eq!(seen, vec![both(1_000_000, 10_000, "ok"), both(1_000_000, 50_000, "ok"), both(1, 0, &refused), both(5, 0, &refused),
        both(6, 0, "ok"), both(20, 1, "ok")], "(price, aggregate confidence, first long, first short)");
}

/// Second review, M3 (Medium). The Launch counts entitlement in share tokens, and anyone can burn their own
/// tokens with the Token program. Graduate checks the reserve, not the supply.
///
/// Reproduced. (a) The only holder of a full curve burns every share; the curve still graduates and moves the
/// whole reserve into a vault receipt that no share can claim. (b) After graduation the last holder burns its
/// shares: the receipt keeps its value with zero supply. In both cases 499.999 USDC of vault shares are orphaned
/// and the mint's only curve of the generation is used up. Only the holders themselves can cause this.
///
/// Intended: the program defines who is entitled once the circulating supply is zero (before and after
/// graduation) and never migrates a reserve that nobody can claim. With the next generation Graduate at zero
/// supply is refused or the reserve remains recoverable.
#[test]
fn launch_audit_r2_m3_external_burn_orphans_the_vault_receipt() {
    // (a) Burn of the whole supply at the target, then Graduate.
    let mut e = Env::new();
    let c = opened(&mut e, [0x31; 32]);
    let u = e.user(1_000 * POS_SCALE, &c);
    fill(&mut e, &u, &c);
    let all = e.bal(&u.shares);
    let ix = spl_burn(u.shares, c.shares, u.kp.pubkey(), all);
    e.ok(ix, &[&u.kp]);
    assert_eq!((e.supply(&c), e.cu64(&c, OFF_RESERVE), e.bal(&c.escrow)), (0, TARGET_NET, TARGET_NET), "full reserve, no shares");
    let frozen_buy = outcome(&e.try_send(&[ix_buy(&e, &u, &c, POS_SCALE, 1)], &[&u.kp]));
    e.advance(10, REOPEN_DELAY_SECONDS as i64);
    let ix = ix_reopen(&e, &c);
    e.ok(ix, &[]);
    let open_buy = outcome(&e.try_send(&[ix_buy(&e, &u, &c, POS_SCALE, 1)], &[&u.kp]));
    let open_sell = outcome(&e.try_send(&[ix_sell(&e, &u, &c, 1, 0)], &[&u.kp]));
    let m = migration_for(&e, &c);
    let caller = Keypair::new();
    e.svm.airdrop(&caller.pubkey(), 10_000_000_000).unwrap();
    let ev = fresh_evidence(&mut e, &c, PRICE_A, PRICE_B, 0);
    let ix = ix_graduate(&e, caller.pubkey(), &c, &m, &ev);
    send_graduate(&mut e, &caller, ix).unwrap_or_else(|err| panic!("graduate at zero supply: {err}"));
    let claim = outcome(&e.try_send(&[ix_claim(&e, &u, &c, &m, 1, 0, None)], &[&u.kp]));
    let claim_zero = outcome(&e.try_send(&[accept_zero(ix_claim(&e, &u, &c, &m, 0, 0, None))], &[&u.kp]));
    let orphaned = md(read_u64(&e.svm, &m.receipt, PVR_SHARES), vault_capital(&e, &m), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    println!("PERPUP_LAUNCH {{\"finding\":\"R2-M3\",\"case\":\"burnBeforeGraduate\",\"buyWhileFrozen\":\"{frozen_buy}\",\"buyAfterReopen\":\"{open_buy}\",\"sellAfterReopen\":\"{open_sell}\",\"graduate\":\"ok\",\"claimOneShare\":\"{claim}\",\"claimZero\":\"{claim_zero}\",\"orphanedValue\":{orphaned}}}");
    assert_eq!((e.phase(&c), e.supply(&c), e.bal(&c.escrow)), (2, 0, 0), "graduated with zero supply");
    assert_eq!(read_u64(&e.svm, &m.receipt, PVR_SHARES), TARGET_NET - DEAD_VAULT_SHARES, "the curve's receipt holds the whole reserve");
    assert_eq!(orphaned, TARGET_NET - DEAD_VAULT_SHARES);
    let (state, amount) = (LAUNCH_BAD_STATE.to_string(), LAUNCH_BAD_AMOUNT.to_string());
    assert_eq!((frozen_buy, open_buy, open_sell, claim, claim_zero), (state.clone(), state, amount.clone(), amount.clone(), amount.clone()),
        "no buy at the target, no sale or claim without shares");

    // (b) Burn of the whole supply after graduation.
    let mut e = Env::new();
    let (c, m, _ev, u) = graduated(&mut e, [0x32; 32], PRICE_A, PRICE_B);
    let ix = spl_burn(u.shares, c.shares, u.kp.pubkey(), e.bal(&u.shares));
    e.ok(ix, &[&u.kp]);
    let claim = outcome(&e.try_send(&[ix_claim(&e, &u, &c, &m, 1, 0, None)], &[&u.kp]));
    let orphaned = md(read_u64(&e.svm, &m.receipt, PVR_SHARES), vault_capital(&e, &m), read_u64(&e.svm, &m.vault, PV_TOTAL_SHARES));
    println!("PERPUP_LAUNCH {{\"finding\":\"R2-M3\",\"case\":\"burnAfterGraduate\",\"claimOneShare\":\"{claim}\",\"orphanedValue\":{orphaned}}}");
    assert_eq!((e.supply(&c), orphaned), (0, TARGET_NET - DEAD_VAULT_SHARES));
    assert_eq!(claim, LAUNCH_BAD_AMOUNT.to_string());
}
