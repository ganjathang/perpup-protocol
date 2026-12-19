// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Included by the existing Graduate LiteSVM fixture. No live RPC or real balances.

const RUNTIME_TREASURY: Address = Address::from_str_const("11111111111111111111111111111117");
const RUNTIME_HOLDER_SHARES: Address = Address::new_from_array([0x61; 32]);
const RUNTIME_QUOTE: Address = Address::new_from_array([0x62; 32]);
const RUNTIME_TREASURY_QUOTE: Address = Address::new_from_array([0x63; 32]);
const RUNTIME_TRADER: Address = Address::new_from_array([0x64; 32]);

fn rt_readonly(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}

fn rt_writable(key: Address) -> AccountMeta {
    AccountMeta::new(key, false)
}

fn rt_fixture() -> Fixture {
    let mut f = Fixture::new();
    f.run(f.instruction()).unwrap();
    put(
        &mut f.svm,
        RUNTIME_HOLDER_SHARES,
        TOKEN_PROGRAM_ID,
        make_spl_token_account(&f.shares, &PAYER, TARGET * 200),
    );
    spl_account(&mut f.svm, RUNTIME_QUOTE, PAYER, 100_000_000);
    spl_account(&mut f.svm, RUNTIME_TREASURY_QUOTE, RUNTIME_TREASURY, 0);
    let supply = u64_at(&f.data(QUOTE), 36);
    f.replace(QUOTE, 36, supply + 100_000_000);
    f
}

fn rt_instruction(opcode: u8, accounts: Vec<AccountMeta>, data: &[u8]) -> Instruction {
    let mut encoded = vec![opcode];
    encoded.extend(data);
    Instruction {
        program_id: LAUNCH,
        data: encoded,
        accounts,
    }
}

fn rt_pool(f: &Fixture) -> Vec<AccountMeta> {
    vec![
        rt_writable(f.curve),
        rt_writable(f.shares),
        rt_writable(f.market),
        rt_writable(f.portfolio),
        rt_readonly(MARKET_FEED),
        rt_readonly(f.reward),
        rt_writable(f.fee),
        rt_writable(DEX),
        rt_writable(f.vault),
        rt_readonly(QUOTE),
        rt_readonly(TOKEN_PROGRAM_ID),
        rt_readonly(CORE),
    ]
}

fn rt_deposit(f: &Fixture, amount: u64, min: u64) -> Instruction {
    let mut accounts = vec![AccountMeta::new_readonly(PAYER, true)];
    accounts.extend(rt_pool(f));
    accounts.extend([
        rt_writable(RUNTIME_QUOTE),
        rt_writable(RUNTIME_HOLDER_SHARES),
    ]);
    rt_instruction(
        12,
        accounts,
        &[amount.to_le_bytes(), min.to_le_bytes()].concat(),
    )
}

fn rt_lot(f: &Fixture, epoch: u64, lot: u32) -> Address {
    Address::find_program_address(
        &[
            b"lot_",
            f.curve.as_ref(),
            PAYER.as_ref(),
            &epoch.to_le_bytes(),
            &lot.to_le_bytes(),
        ],
        &LAUNCH,
    )
    .0
}

fn rt_epoch_end(f: &Fixture, epoch: u64) -> Address {
    Address::find_program_address(&[b"lend", f.curve.as_ref(), &epoch.to_le_bytes()], &LAUNCH).0
}

fn rt_redeem(f: &Fixture, shares: u64, min: u64, flags: u8, lot: u32) -> Instruction {
    let epoch = u64_at(&f.data(f.curve), 400);
    let mut accounts = vec![AccountMeta::new(PAYER, true)];
    accounts.extend(rt_pool(f));
    accounts.extend([
        rt_writable(RUNTIME_HOLDER_SHARES),
        rt_writable(rt_lot(f, epoch, lot)),
        rt_writable(RUNTIME_QUOTE),
        rt_readonly(SYSTEM_PROGRAM_ID),
    ]);
    let mut payload = [shares.to_le_bytes(), min.to_le_bytes()].concat();
    payload.push(flags);
    payload.extend(lot.to_le_bytes());
    rt_instruction(7, accounts, &payload)
}

fn rt_settle(f: &Fixture) -> Instruction {
    let epoch = u64_at(&f.data(f.curve), 400);
    let mut accounts = vec![AccountMeta::new(PAYER, true)];
    accounts.extend(rt_pool(f));
    accounts.extend([
        rt_writable(f.release),
        rt_writable(rt_epoch_end(f, epoch)),
        rt_readonly(SYSTEM_PROGRAM_ID),
    ]);
    rt_instruction(13, accounts, &[])
}

fn rt_collect(f: &Fixture, epoch: u64, lot: u32) -> Instruction {
    rt_instruction(
        14,
        vec![
            AccountMeta::new_readonly(PAYER, true),
            rt_readonly(f.curve),
            rt_writable(rt_lot(f, epoch, lot)),
            rt_readonly(rt_epoch_end(f, epoch)),
            rt_writable(f.release),
            rt_writable(RUNTIME_QUOTE),
            rt_readonly(QUOTE),
            rt_readonly(TOKEN_PROGRAM_ID),
        ],
        &[],
    )
}

fn rt_settle_fees(f: &Fixture) -> Instruction {
    let pool = rt_pool(f);
    let mut accounts = vec![pool[0].clone(), pool[2].clone(), pool[3].clone()];
    accounts.extend_from_slice(&pool[5..]);
    rt_instruction(9, accounts, &[])
}

fn rt_recover(f: &Fixture) -> Instruction {
    let mut accounts = rt_pool(f);
    accounts.push(rt_writable(RUNTIME_TREASURY_QUOTE));
    rt_instruction(15, accounts, &[])
}

fn rt_refuse(f: &mut Fixture, ix: Instruction, code: u64) {
    let before: Vec<_> = ix
        .accounts
        .iter()
        .filter(|a| a.pubkey != PAYER)
        .map(|a| (a.pubkey, f.svm.get_account(&a.pubkey)))
        .collect();
    let err = f.run(ix).unwrap_err();
    assert!(err.contains(&format!("Custom({code})")), "{err}");
    for (key, old) in before {
        assert_eq!(f.svm.get_account(&key), old, "refusal changed {key}");
    }
}

fn rt_burn(f: &mut Fixture, amount: u64) {
    let mut data = vec![8];
    data.extend(amount.to_le_bytes());
    f.run(Instruction {
        program_id: TOKEN_PROGRAM_ID,
        data,
        accounts: vec![
            rt_writable(RUNTIME_HOLDER_SHARES),
            rt_writable(f.shares),
            AccountMeta::new_readonly(PAYER, true),
        ],
    })
    .unwrap();
}

fn rt_trade(f: &mut Fixture, mode: u8, buy: bool, qty: u64, limit: u64) {
    f.run(ix_trade_with_matcher(
        CORE,
        DEX,
        f.market,
        RUNTIME_TRADER,
        PAYER,
        f.portfolio,
        MATCHER,
        f.matcher,
        Some(MARKET_FEED),
        mode,
        buy,
        qty,
        limit,
    ))
    .unwrap();
}

fn rt_position(f: &mut Fixture) -> u64 {
    put(&mut f.svm, RUNTIME_TRADER, CORE, vec![0; 976]);
    f.run(ix_init_portfolio(CORE, DEX, RUNTIME_TRADER, PAYER))
        .unwrap();
    f.run(ix_deposit_collateral(
        CORE,
        DEX,
        RUNTIME_TRADER,
        PAYER,
        RUNTIME_QUOTE,
        QUOTE,
        f.vault,
        TOKEN_PROGRAM_ID,
        20_000_000,
    ))
    .unwrap();
    rt_trade(f, 0, true, 250_000, PRICE * 2);
    let raw = u64_at(&f.data(RUNTIME_TRADER), 144 + 48);
    assert_eq!(raw, 250_000);
    assert_eq!(f.data(f.portfolio)[144 + 1], 2, "pool is short");
    raw
}

fn rt_fee_split(f: &mut Fixture) -> u64 {
    let accrued = u64_at(&f.data(f.market), 304);
    let carry = u64_at(&f.data(f.curve), 384);
    let capital = u64_at(&f.data(f.portfolio), 88);
    let fees = token_amount(&f.svm, &f.fee);
    let vault_before = token_amount(&f.svm, &f.vault);
    let lp = (accrued * 8_000 + carry) / 10_000;
    f.run(rt_settle_fees(f)).unwrap();
    assert_eq!(u64_at(&f.data(f.market), 304), 0);
    assert_eq!(
        u64_at(&f.data(f.curve), 384),
        (accrued * 8_000 + carry) % 10_000
    );
    assert_eq!(u64_at(&f.data(f.portfolio), 88), capital + lp);
    assert_eq!(token_amount(&f.svm, &f.fee), fees + accrued - lp);
    assert_eq!(
        token_amount(&f.svm, &f.vault),
        vault_before - (accrued - lp)
    );
    let accounting = [
        f.data(f.curve),
        f.data(f.fee),
        f.data(f.portfolio),
        f.data(f.vault),
    ];
    f.run(rt_settle_fees(f)).unwrap();
    assert_eq!(
        [
            f.data(f.curve),
            f.data(f.fee),
            f.data(f.portfolio),
            f.data(f.vault)
        ],
        accounting
    );
    accrued
}

#[test]
fn g0001_pool_runtime_flat_deposit_redeem_and_orphan_recovery_use_real_token_cpis() {
    let mut f = rt_fixture();
    let a = mint_supply(&f.svm, &f.shares);
    let e = TARGET + DONATION;
    let amount = 12_345_678;
    let minted = (u128::from(amount) * u128::from(a) / u128::from(e)) as u64;
    let cost = (u128::from(minted) * u128::from(e)).div_ceil(u128::from(a)) as u64;
    let wrong_min = rt_deposit(&f, amount, minted + 1);
    rt_refuse(&mut f, wrong_min, 903);
    f.run(rt_deposit(&f, amount, minted)).unwrap();
    assert_eq!(u64_at(&f.data(f.portfolio), 88), e + cost);
    assert_eq!(mint_supply(&f.svm, &f.shares), a + minted);
    assert_eq!(token_amount(&f.svm, &RUNTIME_HOLDER_SHARES), a + minted);
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE), 100_000_000 - cost);

    let burn = 876_543_210;
    let pay = (u128::from(burn) * u128::from(e + cost) / u128::from(a + minted)) as u64;
    let wrong_min = rt_redeem(&f, burn, pay + 1, 0, 0);
    rt_refuse(&mut f, wrong_min, 903);
    f.run(rt_redeem(&f, burn, pay, 0, 0)).unwrap();
    assert_eq!(
        token_amount(&f.svm, &RUNTIME_QUOTE),
        100_000_000 - cost + pay
    );
    assert_eq!(u64_at(&f.data(f.portfolio), 88), e + cost - pay);
    assert_eq!(u64_at(&f.data(f.curve), 392), 0);
    assert!(f.svm.get_account(&rt_lot(&f, 0, 0)).is_none());

    let orphan = rt_recover(&f);
    rt_refuse(&mut f, orphan, 919);
    rt_burn(&mut f, a + minted - burn);
    f.run(rt_recover(&f)).unwrap();
    assert_eq!(
        token_amount(&f.svm, &RUNTIME_TREASURY_QUOTE),
        e + cost - pay
    );
    assert_eq!(u64_at(&f.data(f.portfolio), 88), 0);
    assert_eq!(
        token_amount(&f.svm, &f.vault),
        BUFFER,
        "market buffer is preserved"
    );
    assert_eq!(token_amount(&f.svm, &f.fee), 17);
    let retry = rt_recover(&f);
    rt_refuse(&mut f, retry, 911);
}

#[test]
fn g0001_pool_runtime_trade_reward_and_reserve_lock_then_settlement() {
    let mut f = rt_fixture();
    let raw = rt_position(&mut f);
    assert!(
        rt_fee_split(&mut f) > 0,
        "the Core opening trade accrued a reward"
    );

    let dust = rt_redeem(&f, 1, 0, 0, 0);
    rt_refuse(&mut f, dust, 911);
    let cash = token_amount(&f.svm, &RUNTIME_QUOTE);
    f.run(rt_redeem(&f, 1, 0, 1, 0)).unwrap();
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE), cash);
    let lot0 = f.data(rt_lot(&f, 0, 0));
    assert_eq!(u64_at(&lot0, 88), 0);
    assert_eq!(u64_at(&lot0, 96), 1);

    let ordinary = mint_supply(&f.svm, &f.shares);
    let portfolio = f.data(f.portfolio);
    let free = u64_at(&portfolio, 88);
    let equity = free + u64_at(&portfolio, 16);
    let im = u64_at(&portfolio, 104);
    assert!(im > 0);
    let available = free.min(equity - 5 * im);
    let total = ordinary + 1;
    let paid = (u128::from(available) * u128::from(total) / u128::from(equity)) as u64;
    let expected = (u128::from(paid) * u128::from(equity) / u128::from(total)) as u64;
    let locked = ordinary - paid;
    assert!(locked > 0 && expected > 0);
    f.run(rt_redeem(&f, ordinary, expected, 0, 1)).unwrap();
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE), cash + expected);
    assert_eq!(u64_at(&f.data(f.portfolio), 88), free - expected);
    assert_eq!(u64_at(&f.data(f.curve), 392), locked + 1);
    let lot1 = f.data(rt_lot(&f, 0, 1));
    assert_eq!(u64_at(&lot1, 88), 1);
    assert_eq!(u64_at(&lot1, 96), locked);
    let early = rt_settle(&f);
    rt_refuse(&mut f, early, 929);
    let unearned = rt_collect(&f, 0, 1);
    rt_refuse(&mut f, unearned, 929);
    let orphan = rt_recover(&f);
    rt_refuse(&mut f, orphan, 919);

    // Mode 1 closes the trader's long against the pool's short.
    rt_trade(&mut f, 1, true, raw, 1);
    assert_eq!(f.data(f.portfolio)[144 + 1], 0);
    rt_fee_split(&mut f);
    let settlement = u64_at(&f.data(f.portfolio), 88);
    f.run(rt_settle(&f)).unwrap();
    let end = f.data(rt_epoch_end(&f, 0));
    assert_eq!(&end[0..8], b"PULEND01");
    assert_eq!(u64_at(&end, 8), 0);
    assert_eq!(u64_at(&end, 16), locked + 1);
    assert_eq!(u64_at(&end, 24), settlement);
    assert_eq!(token_amount(&f.svm, &f.release), settlement);
    assert_eq!(u64_at(&f.data(f.curve), 392), 0);
    assert_eq!(u64_at(&f.data(f.curve), 400), 1);

    // Collect in reverse creation order after the actual epoch payout. The two
    // adjacent intervals telescope to the exact SPL amount in the release escrow.
    let first = settlement / (locked + 1);
    let second = settlement - first;
    let before = token_amount(&f.svm, &RUNTIME_QUOTE);
    f.run(rt_collect(&f, 0, 1)).unwrap();
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE), before + second);
    assert_eq!(token_amount(&f.svm, &f.release), first);
    f.run(rt_collect(&f, 0, 0)).unwrap();
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE), before + settlement);
    assert_eq!(token_amount(&f.svm, &f.release), 0);
    for lot in [0, 1] {
        assert_eq!(f.data(rt_lot(&f, 0, lot))[9], 1);
        let retry = rt_collect(&f, 0, lot);
        rt_refuse(&mut f, retry, 930);
    }
}

#[test]
fn g0001_pool_runtime_pending_profit_requires_separate_consent() {
    let mut f = rt_fixture();
    rt_position(&mut f);
    rt_fee_split(&mut f);
    // Isolate the explicit pending-profit branch on the real Core-owned positioned
    // portfolio. A synthetic residual is recorded on its existing leg, with no
    // change to quote balances, capital, margin, position, or market binding.
    f.replace(f.portfolio, 144 + 64, 10_000_000);
    let refused_deposit = rt_deposit(&f, 1_000_000, 0);
    rt_refuse(&mut f, refused_deposit, 912);
    let request = 1_000_000_000;
    let zero_only = rt_redeem(&f, request, 0, 1, 0);
    rt_refuse(&mut f, zero_only, 912);
    let before = token_amount(&f.svm, &RUNTIME_QUOTE);
    f.run(rt_redeem(&f, request, 1, 2, 0)).unwrap();
    assert!(token_amount(&f.svm, &RUNTIME_QUOTE) > before);
    assert_eq!(mint_supply(&f.svm, &f.shares), TARGET * 200 - request);
}

#[test]
fn g0001_pool_runtime_settle_before_resolve_is_atomic_and_never_required_for_exit() {
    for reject_settlement in [false, true] {
        let mut f = rt_fixture();
        let raw = rt_position(&mut f);
        rt_trade(&mut f, 1, true, raw, 1);
        let accrued = u64_at(&f.data(f.market), 304);
        assert!(accrued > 0, "real opening trades must accrue Core reward");
        let capital = u64_at(&f.data(f.portfolio), 88);
        let fees = token_amount(&f.svm, &f.fee);
        let carry = u64_at(&f.data(f.curve), 384);
        let lp = (accrued * 8_000 + carry) / 10_000;
        let mut clock: Clock = f.svm.get_sysvar();
        clock.slot += 2_668;
        f.svm.set_sysvar(&clock);
        f.run(ix_start_wind_down(CORE, f.market, PAYER)).unwrap();
        assert_eq!(f.data(f.market)[4], 1);
        let mut settle = rt_settle_fees(&f);
        if reject_settlement {
            // Incorrect reward authority is confined to this proposed packet;
            // Core's permissionless resolution requires no Launch accounts.
            settle.accounts[3] = rt_readonly(MARKET_FEED);
        }
        f.svm.expire_blockhash();
        let mut msg = Message::new(&[settle, ix_resolve_market(CORE, DEX, f.market)], Some(&f.payer));
        msg.recent_blockhash = f.svm.latest_blockhash();
        let outcome = f.svm.send_transaction(Transaction::new_unsigned(msg));
        if reject_settlement {
            let rejection = outcome.unwrap_err();
            assert!(format!("{rejection:?}").contains("InstructionError(0,"), "settlement instruction must be the rejecting instruction: {rejection:?}");
            assert_eq!(f.data(f.market)[4], 1, "resolution rolled back");
            assert_eq!(u64_at(&f.data(f.market), 304), accrued);
            assert_eq!(u64_at(&f.data(f.portfolio), 88), capital);
            assert_eq!(token_amount(&f.svm, &f.fee), fees);
            f.run(ix_resolve_market(CORE, DEX, f.market)).unwrap();
            assert_eq!(u64_at(&f.data(f.portfolio), 88), capital, "direct resolution does not allocate trading fees to LPs");
        } else {
            let meta = outcome.unwrap();
            println!("A5 combined SettleFees→ResolveMarket: accrued={accrued}, LP={lp}, treasury={}, CU={}", accrued - lp, meta.compute_units_consumed);
            assert_eq!(u64_at(&f.data(f.portfolio), 88), capital + lp);
            assert_eq!(token_amount(&f.svm, &f.fee), fees + accrued - lp);
            assert_eq!(u64_at(&f.data(f.curve), 384), (accrued * 8_000 + carry) % 10_000);
        }
        assert_eq!(f.data(f.market)[4], 2, "real Core resolution committed");
        let supply = mint_supply(&f.svm, &f.shares);
        let available = u64_at(&f.data(f.portfolio), 88);
        let cash = token_amount(&f.svm, &RUNTIME_QUOTE);
        f.run(rt_redeem(&f, supply, available, 0, 0)).unwrap();
        assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE), cash + available);
        assert_eq!(mint_supply(&f.svm, &f.shares), 0);
        assert_eq!(u64_at(&f.data(f.portfolio), 88), 0, "LP exit remains executable in both paths");
    }
}
