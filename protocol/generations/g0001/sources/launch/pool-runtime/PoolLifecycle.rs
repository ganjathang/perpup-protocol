// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Functional regression cases from eeb4306. Synthetic accounts only.

const FB_DONOR: Address = Address::new_from_array([0x71; 32]);

fn fb_pool_values(f: &Fixture) -> (u128, u128, u128, u128, u128) {
    let p = f.data(f.portfolio);
    let free = u128::from(u64_at(&p, 88));
    let equity = free + u128::from(u64_at(&p, 16));
    let im = u128::from(u64_at(&p, 104));
    let q = if im > equity / 5 { 0 } else { free.min(equity - 5 * im) };
    let a = u128::from(mint_supply(&f.svm, &f.shares));
    let l = u128::from(u64_at(&f.data(f.curve), 392));
    (a, l, free, equity, q)
}

/// Donates `amount` to the pool portfolio through the real Core DepositCollateral.
fn fb_donate(f: &mut Fixture, amount: u64) {
    spl_account(&mut f.svm, FB_DONOR, PAYER, amount);
    let supply = u64_at(&f.data(QUOTE), 36);
    f.replace(QUOTE, 36, supply.checked_add(amount).unwrap());
    f.run(ix_deposit_collateral(
        CORE, DEX, f.portfolio, PAYER, FB_DONOR, QUOTE, f.vault, TOKEN_PROGRAM_ID, amount,
    ))
    .unwrap();
}

#[test]
fn g0001_pool_runtime_fable_smoke_graduate_runs() {
    let mut f = rt_fixture();
    assert_eq!(f.data(f.curve)[8], 2);
    let cu = f.run(rt_settle_fees(&f)).unwrap();
    println!("SettleFees with nothing accrued: {cu} CU");
}

/// A-1: the three-word quotient search of redeemShares on the shipped ELF against exact integers,
/// at the equity of a fresh pool and at an equity near 2^63 (a direct Core donation), and the
/// compute units of the worst path: fee claim and split, lot creation, positioned withdrawal.
#[test]
fn g0001_pool_runtime_fable_wide_redeem_matches_exact_integers_and_fits_compute() {
    for donation in [0u64, 9_000_000_000_000_000_000] {
        let mut f = rt_fixture();
        rt_position(&mut f);
        if donation > 0 {
            fb_donate(&mut f, donation);
        }
        let mut lot = 0u32;
        for shares in [1u128, 3, 999_999_937, 40_000_000_001, 50_000_000_000] {
            // A fill before every redemption accrues a reward that Redeem claims and splits first.
            rt_trade(&mut f, 0, true, 1_000, PRICE * 2);
            let accrued = u128::from(u64_at(&f.data(f.market), 304));
            assert!(accrued > 0);
            let carry = u128::from(u64_at(&f.data(f.curve), 384));
            let lp = (accrued * 8_000 + carry) / 10_000;
            let (a, l, free0, equity0, _) = fb_pool_values(&f);
            let im = u128::from(u64_at(&f.data(f.portfolio), 104));
            let (free, equity) = (free0 + lp, equity0 + lp);
            let q = if im > equity / 5 { 0 } else { free.min(equity - 5 * im) };
            let wide = a * equity > u128::from(u64::MAX);
            let t = a + l;
            let paid = fb_mul_div_192(shares, q, t, a, equity);
            let pay = paid * equity / t;
            let lock = shares - paid;
            let cash = token_amount(&f.svm, &RUNTIME_QUOTE);
            let locked_before = u64_at(&f.data(f.curve), 392);
            let cu = f.run(rt_redeem(&f, shares as u64, 0, 1, lot)).unwrap();
            println!("donation={donation} shares={shares} paid={paid} lock={lock} pay={pay} L={l} wide={wide} CU={cu}");
            assert_eq!(u128::from(token_amount(&f.svm, &RUNTIME_QUOTE) - cash), pay);
            assert_eq!(u128::from(u64_at(&f.data(f.curve), 392) - locked_before), lock);
            assert!(cu <= 300_000, "Redeem used {cu} CU, envelope is 300,000");
            if lock > 0 { lot += 1 }
        }
    }
}

/// floor(s * q * t / (a * e)) for 64-bit inputs, exact, by long division on base-2^64 limbs.
fn fb_mul_div_192(s: u128, q: u128, t: u128, a: u128, e: u128) -> u128 {
    let ratio = q * t; // < 2^128
    let den = a * e; // < 2^128
    if ratio >= den {
        return s;
    }
    // Binary search the quotient in [0, s]: den * x <= s * ratio, compared in 256 bits.
    let (mut lo, mut hi) = (0u128, s);
    let le = |x: u128| -> bool {
        // (den * x) <= (s * ratio) with 128x64 products split into (hi, lo) of base 2^64.
        let mul = |m: u128, k: u128| -> (u128, u128) {
            let (m1, m0) = (m >> 64, m & u128::from(u64::MAX));
            let p0 = m0 * k;
            let p1 = m1 * k + (p0 >> 64);
            (p1, p0 & u128::from(u64::MAX))
        };
        mul(den, x) <= mul(ratio, s)
    };
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if le(mid) { lo = mid } else { hi = mid - 1 }
    }
    lo
}

// ---------------------------------------------------------------------------------------------
// Live-price flows: real Adapter crank, real Core refresh, Launch pricing on the result.
// ---------------------------------------------------------------------------------------------

fn fb_crank(f: &Fixture) -> Instruction {
    Instruction {
        program_id: ADAPTER,
        data: vec![1],
        accounts: vec![
            rt_writable(f.adapter),
            rt_writable(f.market),
            rt_readonly(MARKET_FEED),
            rt_readonly(f.oracle),
            rt_readonly(CORE),
        ],
    }
}

/// Advances the clock by `slots` and republishes the synthetic market feed at `price`.
fn fb_publish(f: &mut Fixture, slots: u64, price: u64) {
    let mut clock: Clock = f.svm.get_sysvar();
    clock.slot += slots;
    clock.unix_timestamp += 1;
    f.svm.set_sysvar(&clock);
    let mut a = f.svm.get_account(&MARKET_FEED).unwrap();
    put_u64(&mut a.data, 73, price);
    put_u64(&mut a.data, 81, price / 100);
    put_u64(&mut a.data, 93, clock.unix_timestamp as u64);
    put_u64(&mut a.data, 125, clock.slot);
    put_u64(&mut a.data, 208, clock.slot);
    f.svm.set_account(MARKET_FEED, a).unwrap();
}

fn fb_refresh(f: &mut Fixture, pool: bool) -> Result<u64, String> {
    let pfl = if pool { f.portfolio } else { RUNTIME_TRADER };
    f.run(ix_refresh_leg(CORE, DEX, f.market, pfl, false))
}

fn fb_run_all(f: &mut Fixture, ixs: &[Instruction]) -> Result<u64, String> {
    f.svm.expire_blockhash();
    let mut msg = Message::new(ixs, Some(&f.payer));
    msg.recent_blockhash = f.svm.latest_blockhash();
    f.svm
        .send_transaction(Transaction::new_unsigned(msg))
        .map(|m| m.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn fb_equity(f: &Fixture) -> u64 {
    let p = f.data(f.portfolio);
    u64_at(&p, 88) + u64_at(&p, 16)
}

/// B-1: the pool is short and the price rises one step. Redeem and Deposit price the loss only
/// after crank and refresh; every stale combination is refused; a redeemer who acts on the old
/// feed while it is still fresh is paid the old value (the disclosed stale-price limit, measured).
#[test]
fn g0001_pool_runtime_fable_price_step_against_the_pool_prices_the_loss() {
    let mut f = rt_fixture();
    rt_position(&mut f);
    f.run(rt_settle_fees(&f)).unwrap();
    let e0 = fb_equity(&f);
    // Next slot, feed 50 bps higher. Nothing cranked yet: the mark is the old price.
    fb_publish(&mut f, 1, PRICE + PRICE / 200);
    // Without a refresh in this slot the leg is stale.
    let stale = rt_redeem(&f, 1_000_000_000, 0, 1, 0);
    rt_refuse(&mut f, stale, 922);
    // Refreshed but not cranked: the mark differs from the feed.
    fb_refresh(&mut f, true).unwrap();
    let unaligned = rt_redeem(&f, 1_000_000_000, 0, 1, 0);
    rt_refuse(&mut f, unaligned, 927);
    // Crank (first oracle step of the slot; dt = 1 halves the step to 37 bps, so one crank is not enough).
    f.run(fb_crank(&f)).unwrap();
    let mark = u64_at(&f.data(f.market), 80);
    println!("mark after one consecutive-slot crank: {mark}");
    assert!(mark < PRICE + PRICE / 200);
    fb_refresh(&mut f, true).unwrap();
    let lagging = rt_redeem(&f, 1_000_000_000, 0, 1, 0);
    rt_refuse(&mut f, lagging, 927);
    // Two slots later a full step is allowed and the mark reaches the feed.
    fb_publish(&mut f, 2, PRICE + PRICE / 200);
    let ixs = [fb_crank(&f), ix_refresh_leg(CORE, DEX, f.market, f.portfolio, false),
        rt_redeem(&f, 1_000_000_000, 0, 1, 0)];
    let cu = fb_run_all(&mut f, &ixs).unwrap();
    println!("crank + refresh + positioned Redeem with lot: {cu} CU");
    assert_eq!(u64_at(&f.data(f.market), 80), PRICE + PRICE / 200);
    let e1 = fb_equity(&f);
    println!("equity before {e0}, after loss and redemption {e1}");
    assert!(e1 < e0);
    // Deposit in the same slot after the crank is accepted (strict mode satisfied).
    f.run(rt_deposit(&f, 1_000_000, 0)).unwrap();
    // Next slot without a crank: Redeem with a refresh is accepted (mark still at the feed), Deposit is not.
    fb_publish(&mut f, 1, PRICE + PRICE / 200);
    fb_refresh(&mut f, true).unwrap();
    let no_crank = rt_deposit(&f, 1_000_000, 0);
    rt_refuse(&mut f, no_crank, 927);
    f.run(rt_redeem(&f, 1_000_000, 0, 1, 1)).unwrap();
}

/// B-2: the pool is short and the price falls. The pool's gain is pending until the losing trader
/// leg is refreshed; Deposit and SettleLocked wait (912); after the permissionless refresh of the
/// loser the gain is capital and both proceed.
#[test]
fn g0001_pool_runtime_fable_pool_gain_is_pending_until_the_loser_is_refreshed() {
    let mut f = rt_fixture();
    rt_position(&mut f);
    f.run(rt_settle_fees(&f)).unwrap();
    fb_publish(&mut f, 2, PRICE - PRICE / 200);
    f.run(fb_crank(&f)).unwrap();
    fb_refresh(&mut f, true).unwrap();
    let residual = u64_at(&f.data(f.portfolio), 144 + 64);
    println!("pool pending profit after its own refresh: {residual}");
    assert!(residual > 0);
    let blocked = rt_deposit(&f, 1_000_000, 0);
    rt_refuse(&mut f, blocked, 912);
    let no_consent = rt_redeem(&f, 50_000_000_000, 0, 1, 0);
    rt_refuse(&mut f, no_consent, 912);
    // Anyone refreshes the loser, then the pool again.
    fb_refresh(&mut f, false).unwrap();
    fb_refresh(&mut f, true).unwrap();
    assert_eq!(u64_at(&f.data(f.portfolio), 144 + 64), 0);
    f.run(rt_deposit(&f, 1_000_000, 0)).unwrap();
}

const FB_MINT2: Address = Address::new_from_array([0x81; 32]);
const FB_FEED2: Address = Address::new_from_array([0x82; 32]);
const FB_SHARES2: Address = Address::new_from_array([0x83; 32]);
const FB_QUOTE2: Address = Address::new_from_array([0x84; 32]);

#[derive(Clone)]
struct FbView {
    mint: Address,
    state: Address,
    curve: Address,
    shares: Address,
    escrow: Address,
    fee: Address,
    market: Address,
    oracle: Address,
    adapter: Address,
    portfolio: Address,
    matcher: Address,
    release: Address,
    reward: Address,
    feed: Address,
    holder_shares: Address,
    holder_quote: Address,
}

impl FbView {
    fn derive(mint: Address, epoch: u16, feed: Address, holder_shares: Address, holder_quote: Address) -> Self {
        let (curve, _) = Address::find_program_address(&[b"curv", mint.as_ref(), &epoch.to_le_bytes()], &LAUNCH);
        let pda = |tag: &[u8]| Address::find_program_address(&[tag, curve.as_ref()], &LAUNCH).0;
        let adapter = pda(b"adpt");
        Self {
            mint,
            state: Address::find_program_address(&[b"mnts", mint.as_ref()], &LAUNCH).0,
            curve,
            shares: pda(b"shar"),
            escrow: pda(b"escr"),
            fee: pda(b"fesc"),
            market: pda(b"mrkt"),
            oracle: Address::find_program_address(&[b"orac", adapter.as_ref()], &ADAPTER).0,
            adapter,
            portfolio: pda(b"pfl_"),
            matcher: pda(b"mctx"),
            release: pda(b"resc"),
            reward: pda(b"rwrd"),
            feed,
            holder_shares,
            holder_quote,
        }
    }

    fn pool(&self, vault: Address) -> Vec<AccountMeta> {
        vec![
            rt_writable(self.curve),
            rt_writable(self.shares),
            rt_writable(self.market),
            rt_writable(self.portfolio),
            rt_readonly(self.feed),
            rt_readonly(self.reward),
            rt_writable(self.fee),
            rt_writable(DEX),
            rt_writable(vault),
            rt_readonly(QUOTE),
            rt_readonly(TOKEN_PROGRAM_ID),
            rt_readonly(CORE),
        ]
    }

    fn open(&self, vault: Address, opcode: u8, tier: u8) -> Instruction {
        let mut data = vec![opcode];
        data.extend_from_slice(self.mint.as_ref());
        data.push(tier);
        rt_instruction(
            data[0],
            vec![
                AccountMeta::new(PAYER, true),
                rt_writable(self.state),
                rt_writable(self.curve),
                rt_writable(self.shares),
                rt_writable(self.escrow),
                rt_writable(self.fee),
                rt_readonly(QUOTE),
                rt_readonly(TOKEN_PROGRAM_ID),
                rt_readonly(SYSTEM_PROGRAM_ID),
                rt_readonly(DEX),
                rt_readonly(vault),
            ],
            &data[1..],
        )
    }

    fn trade(&self, opcode: u8, amount: u64, min: u64) -> Instruction {
        let mut data = [amount.to_le_bytes(), min.to_le_bytes()].concat();
        if opcode == 3 {
            data.push(0);
        }
        rt_instruction(
            opcode,
            vec![
                AccountMeta::new_readonly(PAYER, true),
                rt_writable(self.curve),
                rt_writable(self.shares),
                rt_writable(self.holder_shares),
                rt_readonly(QUOTE),
                rt_writable(self.escrow),
                rt_writable(self.holder_quote),
                rt_writable(self.fee),
                rt_readonly(TOKEN_PROGRAM_ID),
            ],
            &data,
        )
    }

    fn graduate(&self, vault: Address) -> Instruction {
        rt_instruction(
            6,
            vec![
                AccountMeta::new(PAYER, true),
                rt_writable(self.curve),
                rt_readonly(SYSTEM_PROGRAM_ID),
                rt_readonly(TOKEN_PROGRAM_ID),
                rt_readonly(CORE),
                rt_readonly(ADAPTER),
                rt_readonly(MATCHER),
                rt_readonly(QUOTE),
                rt_writable(self.escrow),
                rt_readonly(self.shares),
                rt_writable(DEX),
                rt_writable(vault),
                rt_writable(self.market),
                rt_readonly(self.oracle),
                rt_writable(self.adapter),
                rt_writable(self.portfolio),
                rt_writable(self.matcher),
                rt_writable(self.release),
                rt_readonly(self.feed),
                rt_writable(self.fee),
            ],
            &[],
        )
    }

    fn deposit(&self, vault: Address, amount: u64, min: u64) -> Instruction {
        let mut accounts = vec![AccountMeta::new_readonly(PAYER, true)];
        accounts.extend(self.pool(vault));
        accounts.extend([rt_writable(self.holder_quote), rt_writable(self.holder_shares)]);
        rt_instruction(12, accounts, &[amount.to_le_bytes(), min.to_le_bytes()].concat())
    }

    fn lot(&self, epoch: u64, lot: u32) -> Address {
        Address::find_program_address(
            &[b"lot_", self.curve.as_ref(), PAYER.as_ref(), &epoch.to_le_bytes(), &lot.to_le_bytes()],
            &LAUNCH,
        )
        .0
    }

    fn epoch_end(&self, epoch: u64) -> Address {
        Address::find_program_address(&[b"lend", self.curve.as_ref(), &epoch.to_le_bytes()], &LAUNCH).0
    }

    fn redeem(&self, vault: Address, epoch: u64, shares: u64, min: u64, flags: u8, lot: u32) -> Instruction {
        let mut accounts = vec![AccountMeta::new(PAYER, true)];
        accounts.extend(self.pool(vault));
        accounts.extend([
            rt_writable(self.holder_shares),
            rt_writable(self.lot(epoch, lot)),
            rt_writable(self.holder_quote),
            rt_readonly(SYSTEM_PROGRAM_ID),
        ]);
        let mut payload = [shares.to_le_bytes(), min.to_le_bytes()].concat();
        payload.push(flags);
        payload.extend(lot.to_le_bytes());
        rt_instruction(7, accounts, &payload)
    }

    fn settle_fees(&self, vault: Address) -> Instruction {
        let pool = self.pool(vault);
        let mut accounts = vec![pool[0].clone(), pool[2].clone(), pool[3].clone()];
        accounts.extend_from_slice(&pool[5..]);
        rt_instruction(9, accounts, &[])
    }

    fn settle_locked(&self, vault: Address, epoch: u64) -> Instruction {
        let mut accounts = vec![AccountMeta::new(PAYER, true)];
        accounts.extend(self.pool(vault));
        accounts.extend([
            rt_writable(self.release),
            rt_writable(self.epoch_end(epoch)),
            rt_readonly(SYSTEM_PROGRAM_ID),
        ]);
        rt_instruction(13, accounts, &[])
    }

    fn collect(&self, epoch: u64, lot: u32) -> Instruction {
        rt_instruction(
            14,
            vec![
                AccountMeta::new_readonly(PAYER, true),
                rt_readonly(self.curve),
                rt_writable(self.lot(epoch, lot)),
                rt_readonly(self.epoch_end(epoch)),
                rt_writable(self.release),
                rt_writable(self.holder_quote),
                rt_readonly(QUOTE),
                rt_readonly(TOKEN_PROGRAM_ID),
            ],
            &[],
        )
    }

    fn recover(&self, vault: Address, treasury: Address) -> Instruction {
        let mut accounts = self.pool(vault);
        accounts.push(rt_writable(treasury));
        rt_instruction(15, accounts, &[])
    }

    fn sweep(&self, treasury: Address) -> Instruction {
        rt_instruction(
            10,
            vec![
                rt_readonly(self.curve),
                rt_writable(self.fee),
                rt_readonly(QUOTE),
                rt_writable(treasury),
                rt_readonly(TOKEN_PROGRAM_ID),
            ],
            &[],
        )
    }

    fn reset(&self, treasury: Address, tier: u8) -> Instruction {
        rt_instruction(
            11,
            vec![
                rt_writable(self.curve),
                rt_readonly(self.shares),
                rt_writable(self.escrow),
                rt_readonly(QUOTE),
                rt_writable(treasury),
                rt_readonly(TOKEN_PROGRAM_ID),
                rt_writable(self.fee),
            ],
            &[tier],
        )
    }
}

fn fb_view1(f: &Fixture) -> FbView {
    let mut v = FbView::derive(MINT, 1, MARKET_FEED, RUNTIME_HOLDER_SHARES, RUNTIME_QUOTE);
    assert_eq!(v.curve, f.curve);
    assert_eq!(v.market, f.market);
    v.state = Address::find_program_address(&[b"mnts", MINT.as_ref()], &LAUNCH).0;
    v
}

fn fb_fail(f: &mut Fixture, ix: Instruction) -> String {
    let before: Vec<_> = ix
        .accounts
        .iter()
        .filter(|a| a.pubkey != PAYER)
        .map(|a| (a.pubkey, f.svm.get_account(&a.pubkey)))
        .collect();
    let err = f.run(ix).expect_err("the instruction must be refused");
    for (key, old) in before {
        assert_eq!(f.svm.get_account(&key), old, "refusal changed {key}");
    }
    err
}

/// Opens, fills and graduates a second curve with the shipped Launch (no synthetic curve state).
fn fb_second_curve(f: &mut Fixture) -> FbView {
    let v = FbView::derive(FB_MINT2, 0, FB_FEED2, FB_SHARES2, FB_QUOTE2);
    let vault = f.vault;
    let cu = f.run(v.open(vault, 0, 0)).unwrap();
    println!("Open: {cu} CU");
    let curve = f.data(v.curve);
    assert_eq!(&curve[..8], b"PUCURVE3");
    assert_eq!(u64_at(&curve, 144), TARGET);
    put(&mut f.svm, FB_SHARES2, TOKEN_PROGRAM_ID, make_spl_token_account(&v.shares, &PAYER, 0));
    spl_account(&mut f.svm, FB_QUOTE2, PAYER, 2_000_000_000);
    let supply = u64_at(&f.data(QUOTE), 36);
    f.replace(QUOTE, 36, supply + 2_000_000_000);
    let cu = f.run(v.trade(1, 100_000_000, 1)).unwrap();
    println!("Buy: {cu} CU");
    // The rest of the target in one buy; the excess of `amount` is not taken.
    f.run(v.trade(1, 1_000_000_000, 1)).unwrap();
    let curve = f.data(v.curve);
    assert_eq!(curve[8], 1, "frozen at the target");
    assert_eq!(u64_at(&curve, 168), TARGET);
    assert_eq!(token_amount(&f.svm, &v.escrow), TARGET);
    let mut feed = f.data(MARKET_FEED);
    put_key(&mut feed, 41, FB_MINT2);
    put(&mut f.svm, FB_FEED2, FEED, feed);
    v
}

/// D-1: end to end on the shipped ELF: Open, Buy to the target, freeze, Graduate, Deposit, Redeem.
#[test]
fn g0001_pool_runtime_fable_end_to_end_second_curve_through_launch() {
    let mut f = rt_fixture();
    let vault = f.vault;
    let v = fb_second_curve(&mut f);
    let err = fb_fail(&mut f, v.trade(3, 1_000, 0));
    assert!(err.contains("Custom(900)"), "{err}");
    let fee_before = token_amount(&f.svm, &v.fee);
    assert!(fee_before >= BUFFER, "fee escrow {fee_before} covers the buffer seed");
    let cu = f.run(v.graduate(vault)).unwrap();
    println!("Graduate (curve opened by Launch): {cu} CU");
    assert_eq!(f.data(v.curve)[8], 2);
    assert_eq!(u64_at(&f.data(v.portfolio), 88), TARGET);
    assert_eq!(token_amount(&f.svm, &v.fee), fee_before - BUFFER);
    let supply = mint_supply(&f.svm, &v.shares);
    assert_eq!(token_amount(&f.svm, &FB_SHARES2), supply);
    println!("share supply at graduation {supply} for {TARGET} quote");
    f.run(v.deposit(vault, 10_000_000, 1)).unwrap();
    let all = token_amount(&f.svm, &FB_SHARES2);
    let before = token_amount(&f.svm, &FB_QUOTE2);
    f.run(v.redeem(vault, 0, all, 0, 0, 0)).unwrap();
    let got = token_amount(&f.svm, &FB_QUOTE2) - before;
    println!("deposit 10 then redeem everything paid {got}");
    assert!(got <= TARGET + 10_000_000 && got + 2 >= TARGET + 10_000_000);
    assert_eq!(u64_at(&f.data(v.portfolio), 88), TARGET + 10_000_000 - got);
}

fn fb_assert_position(portfolio: Address, market: Address, side: u8, basis: u64) -> Instruction {
    let mut data = vec![side];
    data.extend(basis.to_le_bytes());
    rt_instruction(17, vec![rt_readonly(portfolio), rt_readonly(market)], &data)
}

/// E-1: a lot is locked while the pool is short; the market goes stale and is wound down with
/// the pool's gain pending; nothing can be settled until resolution (912); after ResolveMarket
/// one SettleLocked claims the resolved profit through Core, pays the epoch, and every claim
/// is collected. The quote paid out in total equals the pool's capital at resolution.
#[test]
fn g0001_pool_runtime_fable_wind_down_then_resolution_pays_locked_and_ordinary_holders_in_full() {
    let mut f = rt_fixture();
    rt_position(&mut f);
    f.run(rt_settle_fees(&f)).unwrap();
    let supply = mint_supply(&f.svm, &f.shares);
    // Half of the shares: part paid now, part locked.
    let cash0 = token_amount(&f.svm, &RUNTIME_QUOTE);
    f.run(rt_redeem(&f, supply / 2, 0, 1, 0)).unwrap();
    let paid_now = token_amount(&f.svm, &RUNTIME_QUOTE) - cash0;
    let locked = u64_at(&f.data(f.curve), 392);
    assert!(locked > 0 && paid_now > 0);
    // The price falls one step: the short pool gains. Nobody refreshes anything.
    fb_publish(&mut f, 2, PRICE - PRICE / 200);
    f.run(fb_crank(&f)).unwrap();
    // The feed stops. After the staleness limit anyone winds the market down.
    let mut clock: Clock = f.svm.get_sysvar();
    clock.slot += 2_668;
    clock.unix_timestamp += 1_100;
    f.svm.set_sysvar(&clock);
    f.run(ix_start_wind_down(CORE, f.market, PAYER)).unwrap();
    // Positioned pool in wind-down: a refresh is enough, no feed is read (the feed is stale).
    fb_refresh(&mut f, true).unwrap();
    let residual = u64_at(&f.data(f.portfolio), 144 + 64);
    println!("wind-down: pool pending profit {residual}");
    assert!(residual > 0);
    let no_consent = rt_redeem(&f, supply / 4, 0, 1, 1);
    rt_refuse(&mut f, no_consent, 912);
    // Both legs are cleared by anyone.
    f.run(ix_clear_dead_leg(CORE, DEX, f.market, RUNTIME_TRADER)).unwrap();
    f.run(ix_clear_dead_leg(CORE, DEX, f.market, f.portfolio)).unwrap();
    assert_eq!(f.data(f.portfolio)[144 + 1], 0, "pool leg flat");
    let waiting = rt_settle(&f);
    rt_refuse(&mut f, waiting, 912);
    f.run(ix_resolve_market(CORE, DEX, f.market)).unwrap();
    assert_eq!(f.data(f.market)[4], 2);
    let capital_before_claim = u64_at(&f.data(f.portfolio), 88);
    let cu = f.run(rt_settle(&f)).unwrap();
    println!("SettleLocked with ClaimResolved in a resolved market: {cu} CU");
    let end = f.data(rt_epoch_end(&f, 0));
    let epoch_pay = u64_at(&end, 24);
    let capital_after = u64_at(&f.data(f.portfolio), 88);
    println!("capital before claim {capital_before_claim}, epoch payment {epoch_pay}, capital after {capital_after}");
    assert!(capital_after + epoch_pay >= capital_before_claim + residual - 1, "the resolved profit was claimed first");
    let before = token_amount(&f.svm, &RUNTIME_QUOTE);
    f.run(rt_collect(&f, 0, 0)).unwrap();
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE) - before, epoch_pay);
    assert_eq!(token_amount(&f.svm, &f.release), 0);
    let rest = mint_supply(&f.svm, &f.shares);
    let before = token_amount(&f.svm, &RUNTIME_QUOTE);
    f.run(rt_redeem(&f, rest, capital_after, 0, 0)).unwrap();
    assert_eq!(token_amount(&f.svm, &RUNTIME_QUOTE) - before, capital_after);
    assert_eq!(u64_at(&f.data(f.portfolio), 88), 0);
    // The treasury's part: what resolution swept into the reward is claimed and swept.
    f.run(rt_settle_fees(&f)).unwrap();
    assert_eq!(u64_at(&f.data(f.market), 304), 0);
}

/// E-3: Launch recomputes Core's margin of a leg on a side reduced by ADL (open interest below the
/// raw total). The market's short side is reduced synthetically, Core refreshes the pool leg with
/// its own formula, and Launch must accept that leg (no 922); AssertPosition refuses a non-flat
/// expectation there (925).
#[test]
fn g0001_pool_runtime_fable_adl_reduced_side_is_priced_like_core_prices_it() {
    let mut f = rt_fixture();
    rt_position(&mut f);
    f.run(rt_settle_fees(&f)).unwrap();
    for (lot, (oi, raw)) in [(200_000u64, 250_000u64), (1, 250_000), (249_999, 250_000), (250_000, 250_001)].into_iter().enumerate() {
        f.replace(f.market, 216, oi);
        f.replace(f.market, 232, raw);
        fb_refresh(&mut f, true).unwrap();
        let leg = f.data(f.portfolio);
        println!("oi {oi} raw {raw}: cachedMm {} cachedIm {} lockedMm {}", u64_at(&leg, 144 + 72), u64_at(&leg, 144 + 80), u64_at(&leg, 144 + 96));
        f.run(rt_redeem(&f, 1_000_000, 0, 1, lot as u32)).unwrap();
        let non_flat = fb_assert_position(f.portfolio, f.market, 2, 250_000);
        rt_refuse(&mut f, non_flat, 925);
    }
    f.replace(f.market, 216, 250_000);
    f.replace(f.market, 232, 250_000);
    f.run(fb_assert_position(f.portfolio, f.market, 2, 250_000)).unwrap();
    let wrong = fb_assert_position(f.portfolio, f.market, 2, 249_999);
    rt_refuse(&mut f, wrong, 926);
    let flat = fb_assert_position(f.portfolio, f.market, 0, 0);
    rt_refuse(&mut f, flat, 926);
    let cu = f.run(fb_assert_position(RUNTIME_TRADER, f.market, 1, 250_000)).unwrap();
    println!("AssertPosition: {cu} CU");
}

/// F-1: Relaunch on the shipped ELF. Refused while the previous market is Active or in wind-down
/// (921); accepted after resolution; the new epoch graduates on the same market feed; the old
/// pool still redeems in full; accounts of the two epochs are not interchangeable.
#[test]
fn g0001_pool_runtime_fable_relaunch_after_resolution_keeps_the_old_pool_redeemable() {
    let mut f = rt_fixture();
    let vault = f.vault;
    let old = fb_second_curve(&mut f);
    f.run(old.graduate(vault)).unwrap();
    let mut next = FbView::derive(FB_MINT2, 1, FB_FEED2, Address::new_from_array([0x85; 32]), FB_QUOTE2);
    next.state = old.state;
    let relaunch = |v: &FbView, prev: &FbView| {
        let mut ix = v.open(vault, 8, 0);
        ix.accounts.extend([rt_readonly(prev.curve), rt_readonly(prev.market)]);
        ix
    };
    let err = fb_fail(&mut f, relaunch(&next, &old));
    assert!(err.contains("Custom(921)"), "{err}");
    let mut clock: Clock = f.svm.get_sysvar();
    clock.slot += 2_668;
    clock.unix_timestamp += 1_100;
    f.svm.set_sysvar(&clock);
    f.run(ix_start_wind_down(CORE, old.market, PAYER)).unwrap();
    let err = fb_fail(&mut f, relaunch(&next, &old));
    assert!(err.contains("Custom(921)"), "{err}");
    f.run(ix_resolve_market(CORE, DEX, old.market)).unwrap();
    // A wrong previous market or previous curve is refused.
    let mut wrong = relaunch(&next, &old);
    wrong.accounts[12].pubkey = f.market;
    let err = fb_fail(&mut f, wrong);
    assert!(err.contains("Custom(901)"), "{err}");
    let cu = f.run(relaunch(&next, &old)).unwrap();
    println!("Relaunch: {cu} CU");
    assert_eq!(u64_at(&f.data(next.curve), 12) & 0xffff, 1);
    assert_eq!(u16::from_le_bytes(f.data(old.state)[10..12].try_into().unwrap()), 1);
    // A second relaunch of the same epoch, and an Open of the mint, are refused.
    assert!(f.run(relaunch(&next, &old)).is_err());
    assert!(f.run(old.open(vault, 0, 0)).is_err());
    // Fill and graduate epoch 1 on the same market feed, republished.
    put(&mut f.svm, next.holder_shares, TOKEN_PROGRAM_ID, make_spl_token_account(&next.shares, &PAYER, 0));
    f.run(next.trade(1, 1_000_000_000, 1)).unwrap();
    assert_eq!(f.data(next.curve)[8], 1);
    let mut a = f.svm.get_account(&FB_FEED2).unwrap();
    put_u64(&mut a.data, 93, clock.unix_timestamp as u64);
    put_u64(&mut a.data, 125, clock.slot);
    put_u64(&mut a.data, 208, clock.slot);
    f.svm.set_account(FB_FEED2, a).unwrap();
    f.run(next.graduate(vault)).unwrap();
    assert_eq!(f.data(next.curve)[8], 2);
    assert_ne!(u64_at(&f.data(next.curve), 352), u64_at(&f.data(old.curve), 352), "distinct Core market ids");
    // The old pool pays in full; the new pool takes a deposit.
    let all = token_amount(&f.svm, &old.holder_shares);
    let before = token_amount(&f.svm, &FB_QUOTE2);
    f.run(old.redeem(vault, 0, all, TARGET, 0, 0)).unwrap();
    assert_eq!(token_amount(&f.svm, &FB_QUOTE2) - before, TARGET);
    f.run(next.deposit(vault, 5_000_000, 1)).unwrap();
    // Old shares cannot be redeemed against the new pool.
    let mut cross = next.redeem(vault, 0, 1_000, 0, 1, 0);
    cross.accounts[2].pubkey = old.shares;
    assert!(f.run(cross).is_err());
}

const FB_SECOND_QUOTE: Address = Address::new_from_array([0x72; 32]);
const FB_SECOND_SHARES: Address = Address::new_from_array([0x73; 32]);

fn fb_as_second_holder(mut ix: Instruction, quote_index: usize, shares_index: usize) -> Instruction {
    ix.accounts[quote_index].pubkey = FB_SECOND_QUOTE;
    ix.accounts[shares_index].pubkey = FB_SECOND_SHARES;
    ix
}

struct FbRng(u64);
impl FbRng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn fb_code(err: &str) -> Option<u64> {
    err.split("Custom(").nth(1)?.split(')').next()?.parse().ok()
}

struct FbLot {
    epoch: u64,
    number: u32,
    start: u64,
    shares: u64,
}

/// Fee settlement as SPEC 9.2 from the state before the instruction: (lpPart, new carry).
fn fb_expected_fee_split(f: &Fixture) -> (u64, u64) {
    let m = f.data(f.market);
    let accrued = u128::from(u64_at(&m, 304));
    let carry = u128::from(u64_at(&f.data(f.curve), 384));
    if accrued == 0 || m[4] == 2 {
        return (0, carry as u64);
    }
    let total = accrued * 8_000 + carry;
    ((total / 10_000) as u64, (total % 10_000) as u64)
}

fn fb_fuzz(seed: u64, steps: usize) -> (usize, std::collections::BTreeMap<String, u32>) {
    let mut rng = FbRng(seed | 1);
    let mut f = rt_fixture();
    rt_position(&mut f);
    spl_account(&mut f.svm, FB_SECOND_QUOTE, PAYER, 5_000_000_000);
    let supply = u64_at(&f.data(QUOTE), 36);
    f.replace(QUOTE, 36, supply + 5_000_000_000);
    put(&mut f.svm, FB_SECOND_SHARES, TOKEN_PROGRAM_ID, make_spl_token_account(&f.shares, &PAYER, 0));
    let mut price = PRICE;
    let mut lots: Vec<FbLot> = Vec::new();
    let mut next_lot = 0u32;
    let mut outcomes = std::collections::BTreeMap::new();
    let mut note = |k: String| *outcomes.entry(k).or_insert(0u32) += 1;
    let mut checked = 0usize;
    for step in 0..steps {
        let has_leg = f.data(f.portfolio)[144] != 0 && f.data(f.market)[4] != 2;
        match rng.below(100) {
            // A new round. Usually the price moves by at most one full oracle step and everything is
            // cranked and refreshed; sometimes it jumps further than one step (the mark then lags the
            // feed), sometimes nobody cranks, sometimes the losing trader leg is left unrefreshed
            // (the pool's gain then stays pending).
            0..=24 => {
                let kind = rng.below(10);
                let reach = if kind == 0 { 150 } else { 74 };
                let delta = rng.below(price * reach / 10_000 + 1);
                let up = rng.below(2) == 0;
                let feed_now = u64_at(&f.data(MARKET_FEED), 73);
                let mut next = if up { feed_now + delta } else { feed_now - delta };
                next = next.clamp(PRICE * 90 / 100, PRICE * 110 / 100);
                if kind == 1 { next = feed_now; }
                fb_publish(&mut f, 1 + rng.below(3), next);
                if kind != 1 {
                    match f.run(fb_crank(&f)) {
                        Ok(_) => price = u64_at(&f.data(f.market), 80),
                        Err(e) => note(format!("crank:{:?}", fb_code(&e))),
                    }
                }
                if kind == 2 {
                    let _ = fb_refresh(&mut f, true);
                } else {
                    for pool in [true, false, true, false] {
                        let _ = fb_refresh(&mut f, pool);
                    }
                }
            }
            // The trader trades against the pool in either direction (netted mode).
            25..=44 => {
                let long = rng.below(2) == 0;
                let qty = 1 + rng.below(555_555);
                let _ = fb_refresh(&mut f, false);
                let _ = fb_refresh(&mut f, true);
                let r = f.run(ix_trade_with_matcher(CORE, DEX, f.market, RUNTIME_TRADER, PAYER, f.portfolio,
                    MATCHER, f.matcher, Some(MARKET_FEED), 4, long, qty, if long { PRICE * 2 } else { 1 }));
                note(format!("trade:{}", r.is_ok()));
            }
            // Deposit by either holder.
            45..=59 => {
                if has_leg { let _ = fb_refresh(&mut f, true); }
                let second_holder = rng.below(2) == 0;
                let amount = 1 + rng.below(if second_holder { 400_000_000 } else { 20_000_000 });
                let (lp, carry) = fb_expected_fee_split(&f);
                let (a, l, free, equity, _) = fb_pool_values(&f);
                let (free, equity) = (free + u128::from(lp), equity + u128::from(lp));
                let t = a + l;
                let ix = if second_holder { fb_as_second_holder(rt_deposit(&f, amount, 0), 13, 14) } else { rt_deposit(&f, amount, 0) };
                let quote = if second_holder { FB_SECOND_QUOTE } else { RUNTIME_QUOTE };
                let have = token_amount(&f.svm, &quote);
                match f.run(ix) {
                    Ok(_) => {
                        let minted = u128::from(amount) * t / equity;
                        let cost = (minted * equity).div_ceil(t);
                        assert_eq!(u128::from(have - token_amount(&f.svm, &quote)), cost, "seed {seed} step {step} deposit cost");
                        assert_eq!(u128::from(mint_supply(&f.svm, &f.shares)), a + minted, "seed {seed} step {step} minted");
                        assert_eq!(u128::from(u64_at(&f.data(f.portfolio), 88)), free + cost);
                        assert_eq!(u64_at(&f.data(f.curve), 384), carry);
                        checked += 1;
                        note("deposit:ok".into());
                    }
                    Err(e) => {
                        let code = fb_code(&e);
                        // 927: no oracle step in this slot or mark off the feed; 912: pending profit;
                        // 903: fewer than one share; 928: no equity; 900: market not Active; token error 1: no funds.
                        assert!(matches!(code, Some(927 | 912 | 903 | 928 | 900 | 1 | 922 | 906)), "seed {seed} step {step} deposit refused unexpectedly: {e}");
                        note(format!("deposit:{code:?}"));
                    }
                }
            }
            // Redeem by either holder, any amount up to the balance, consenting to zero and to forfeiture.
            60..=79 => {
                if has_leg { let _ = fb_refresh(&mut f, true); }
                let second_holder = rng.below(2) == 0;
                let shares_acc = if second_holder { FB_SECOND_SHARES } else { RUNTIME_HOLDER_SHARES };
                let quote = if second_holder { FB_SECOND_QUOTE } else { RUNTIME_QUOTE };
                let balance = token_amount(&f.svm, &shares_acc);
                if balance == 0 { continue; }
                let other = token_amount(&f.svm, &if second_holder { RUNTIME_HOLDER_SHARES } else { FB_SECOND_SHARES });
                let shares = match rng.below(4) { 0 if other > 0 => balance, 1 => 1 + rng.below(1_000), _ => 1 + rng.below(balance.div_ceil(2)) };
                let (lp, carry) = fb_expected_fee_split(&f);
                let (a, l, free0, equity0, _) = fb_pool_values(&f);
                let (free, equity) = (free0 + u128::from(lp), equity0 + u128::from(lp));
                let im = u128::from(u64_at(&f.data(f.portfolio), 104));
                let q = if im > equity / 5 { 0 } else { free.min(equity - 5 * im) };
                let t = a + l;
                let lot = next_lot;
                let ix = if second_holder { fb_as_second_holder(rt_redeem(&f, shares, 0, 3, lot), 15, 13) } else { rt_redeem(&f, shares, 0, 3, lot) };
                let have = token_amount(&f.svm, &quote);
                let epoch = u64_at(&f.data(f.curve), 400);
                match f.run(ix) {
                    Ok(_) => {
                        let paid = if equity == 0 { u128::from(shares) } else { fb_mul_div_192(u128::from(shares), q, t, a, equity) };
                        let pay = paid * equity / t;
                        let lock = u128::from(shares) - paid;
                        assert_eq!(u128::from(token_amount(&f.svm, &quote) - have), pay, "seed {seed} step {step} redeem pay");
                        assert_eq!(u128::from(u64_at(&f.data(f.curve), 392)), l + lock, "seed {seed} step {step} lock");
                        assert_eq!(u128::from(u64_at(&f.data(f.portfolio), 88)), free - pay);
                        assert_eq!(u64_at(&f.data(f.curve), 384), carry);
                        assert!(pay <= q, "never more than Q");
                        if lock > 0 {
                            lots.push(FbLot { epoch, number: lot, start: l as u64, shares: lock as u64 });
                            next_lot += 1;
                        }
                        checked += 1;
                        note(format!("redeem:ok:lock={}", lock > 0));
                    }
                    Err(e) => {
                        let code = fb_code(&e);
                        assert!(matches!(code, Some(927 | 922 | 906)), "seed {seed} step {step} redeem refused unexpectedly: {e}");
                        note(format!("redeem:{code:?}"));
                    }
                }
            }
            80..=84 => {
                let (lp, carry) = fb_expected_fee_split(&f);
                let capital = u64_at(&f.data(f.portfolio), 88);
                f.run(rt_settle_fees(&f)).unwrap_or_else(|e| panic!("seed {seed} step {step} SettleFees: {e}"));
                assert_eq!(u64_at(&f.data(f.portfolio), 88), capital + lp);
                assert_eq!(u64_at(&f.data(f.curve), 384), carry);
                note("settleFees:ok".into());
            }
            // SettleLocked whenever someone tries.
            85..=92 => {
                if has_leg { let _ = fb_refresh(&mut f, true); }
                let (lp, _) = fb_expected_fee_split(&f);
                let (a, l, free, equity, _) = fb_pool_values(&f);
                let equity = equity + u128::from(lp);
                let epoch = u64_at(&f.data(f.curve), 400);
                let release = token_amount(&f.svm, &f.release);
                match f.run(rt_settle(&f)) {
                    Ok(_) => {
                        let pay = l * equity / (a + l);
                        assert_eq!(u128::from(token_amount(&f.svm, &f.release) - release), pay, "seed {seed} step {step} epoch payment");
                        let end = f.data(rt_epoch_end(&f, epoch));
                        assert_eq!((u64_at(&end, 8), u128::from(u64_at(&end, 16)), u128::from(u64_at(&end, 24))), (epoch, l, pay));
                        assert_eq!(u64_at(&f.data(f.curve), 392), 0);
                        let _ = free;
                        checked += 1;
                        note("settleLocked:ok".into());
                    }
                    Err(e) => {
                        let code = fb_code(&e);
                        assert!(matches!(code, Some(929 | 912 | 927 | 922 | 906)), "seed {seed} step {step} SettleLocked refused unexpectedly: {e}");
                        note(format!("settleLocked:{code:?}"));
                    }
                }
            }
            // Collect a random lot.
            _ => {
                if lots.is_empty() { continue; }
                let i = rng.below(lots.len() as u64) as usize;
                let lot = &lots[i];
                let before = token_amount(&f.svm, &RUNTIME_QUOTE);
                match f.run(rt_collect(&f, lot.epoch, lot.number)) {
                    Ok(_) => {
                        let end = f.data(rt_epoch_end(&f, lot.epoch));
                        let (u, p) = (u128::from(u64_at(&end, 16)), u128::from(u64_at(&end, 24)));
                        let due = p * u128::from(lot.start + lot.shares) / u - p * u128::from(lot.start) / u;
                        assert_eq!(u128::from(token_amount(&f.svm, &RUNTIME_QUOTE) - before), due, "seed {seed} step {step} lot payment");
                        lots.remove(i);
                        checked += 1;
                        note("collect:ok".into());
                    }
                    Err(e) => {
                        let code = fb_code(&e);
                        assert!(matches!(code, Some(929)), "seed {seed} step {step} CollectLocked refused unexpectedly: {e}");
                        note(format!("collect:{code:?}"));
                    }
                }
            }
        }
        // Core's own conservation and Launch's lock ledger after every step.
        assert_eq!(u64_at(&f.data(DEX), 88), token_amount(&f.svm, &f.vault), "seed {seed} step {step} vault");
        let epoch = u64_at(&f.data(f.curve), 400);
        let open: u64 = lots.iter().filter(|x| x.epoch == epoch).map(|x| x.shares).sum();
        assert_eq!(u64_at(&f.data(f.curve), 392), open, "seed {seed} step {step} locked shares ledger");
    }
    // Wind everything up: the trader closes, the epoch settles, every lot collects, every share redeems.
    for _ in 0..40 {
        let feed_now = u64_at(&f.data(MARKET_FEED), 73);
        fb_publish(&mut f, 2, feed_now);
        let _ = f.run(fb_crank(&f));
        if u64_at(&f.data(f.market), 80) == feed_now { break; }
    }
    let _ = price;
    for pool in [true, false, true, false] { let _ = fb_refresh(&mut f, pool); }
    let trader = f.data(RUNTIME_TRADER);
    let (side, raw) = (trader[144 + 1], u64_at(&trader, 144 + 48));
    let mut left = raw;
    while left > 0 && side != 0 {
        let q = left.min(555_555);
        f.run(ix_trade_with_matcher(CORE, DEX, f.market, RUNTIME_TRADER, PAYER, f.portfolio, MATCHER, f.matcher,
            Some(MARKET_FEED), 1, side == 1, q, if side == 1 { 1 } else { PRICE * 2 }))
            .unwrap_or_else(|e| panic!("seed {seed} final close: {e}"));
        left -= q;
    }
    for pool in [true, false, true] { let _ = fb_refresh(&mut f, pool); }
    assert_eq!(f.data(f.portfolio)[144 + 1], 0, "pool flat at the end");
    if u64_at(&f.data(f.curve), 392) > 0 {
        f.run(rt_settle(&f)).unwrap_or_else(|e| panic!("seed {seed} final SettleLocked: {e}"));
    }
    for lot in lots.drain(..) {
        f.run(rt_collect(&f, lot.epoch, lot.number)).unwrap_or_else(|e| panic!("seed {seed} final collect: {e}"));
    }
    assert_eq!(token_amount(&f.svm, &f.release), 0, "seed {seed}: every epoch payment was collected exactly");
    for second_holder in [true, false] {
        let acc = if second_holder { FB_SECOND_SHARES } else { RUNTIME_HOLDER_SHARES };
        let balance = token_amount(&f.svm, &acc);
        if balance == 0 { continue; }
        let ix = if second_holder { fb_as_second_holder(rt_redeem(&f, balance, 0, 3, next_lot), 15, 13) } else { rt_redeem(&f, balance, 0, 3, next_lot) };
        f.run(ix).unwrap_or_else(|e| panic!("seed {seed} final redeem: {e}"));
    }
    assert_eq!(mint_supply(&f.svm, &f.shares), 0);
    assert_eq!(u64_at(&f.data(f.curve), 392), 0);
    let p = f.data(f.portfolio);
    assert_eq!(u64_at(&p, 88) + u64_at(&p, 16), 0, "seed {seed}: the last share took the last atom");
    (checked, outcomes)
}

#[test]
fn g0001_pool_runtime_fable_fuzz_pool_lifecycle_against_exact_model() {
    let mut total = 0;
    let mut all = std::collections::BTreeMap::new();
    for seed in 1..=40u64 {
        let (checked, outcomes) = fb_fuzz(seed * 0x9E3779B97F4A7C15, 250);
        total += checked;
        for (k, v) in outcomes { *all.entry(k).or_insert(0u32) += v; }
    }
    println!("{total} successful pool instructions matched the exact model; outcomes {all:?}");
}

// ---------------------------------------------------------------------------------------------
// H: curve paths of the shipped (full) Launch ELF.
// ---------------------------------------------------------------------------------------------

const FB_INCINERATOR: Address = Address::from_str_const("1nc1nerator11111111111111111111111111111111");

/// H-1: Sweep keeps the buffer seed; shares burned outside Launch orphan the reserve (Buy 913,
/// Graduate 913 at the target, ResetEmptyCurve to the treasury); freeze, Reopen after 600 s, no
/// second freeze, Graduate of an Open curve at the target; and nobody is paid for a burn from a
/// token account whose token owner is the System program or the incinerator, in Sell or Redeem.
#[test]
fn g0001_pool_runtime_fable_curve_paths_on_the_full_elf() {
    let mut f = rt_fixture();
    let vault = f.vault;
    let treasury = RUNTIME_TREASURY_QUOTE;
    let v = fb_second_curve(&mut f); // frozen at the target, PAYER holds every share
    // Sweep before graduation keeps exactly the seed.
    let fees = token_amount(&f.svm, &v.fee);
    f.run(v.sweep(treasury)).unwrap();
    assert_eq!(token_amount(&f.svm, &v.fee), BUFFER);
    assert_eq!(token_amount(&f.svm, &treasury), fees - BUFFER);
    // Frozen: no Sell, no Buy, no early Reopen.
    for ix in [v.trade(3, 1_000_000, 0), v.trade(1, 1_000_000, 0)] {
        let err = fb_fail(&mut f, ix);
        assert!(err.contains("Custom(900)"), "{err}");
    }
    let reopen = rt_instruction(5, vec![rt_writable(v.curve)], &[]);
    let err = fb_fail(&mut f, reopen.clone());
    assert!(err.contains("Custom(909)"), "{err}");
    // Shares in a token account whose token owner is the System program or the incinerator: anyone
    // could burn them through the Token program, so Launch must not pay for such a burn.
    let supply = mint_supply(&f.svm, &v.shares);
    for (i, owner) in [SYSTEM_PROGRAM_ID, FB_INCINERATOR].into_iter().enumerate() {
        let stray = Address::new_from_array([0x90 + i as u8; 32]);
        put(&mut f.svm, stray, TOKEN_PROGRAM_ID, make_spl_token_account(&v.shares, &owner, 1_000_000_000));
        f.replace(v.shares, 36, supply + 1_000_000_000 * (i as u64 + 1));
    }
    let mut clock: Clock = f.svm.get_sysvar();
    clock.unix_timestamp += 600;
    f.svm.set_sysvar(&clock);
    f.run(reopen).unwrap();
    assert_eq!((f.data(v.curve)[8], f.data(v.curve)[10]), (0, 1));
    for i in 0..2u8 {
        let stray = Address::new_from_array([0x90 + i; 32]);
        let mut sell = v.trade(3, 1_000_000_000, 0);
        sell.accounts[3].pubkey = stray;
        let err = fb_fail(&mut f, sell);
        assert!(err.contains("Custom(901)"), "{err}");
    }
    // Reopened: a sale leaves the target, a purchase returns to it without a second freeze.
    f.run(v.trade(3, 1_000_000_000, 1)).unwrap();
    assert!(u64_at(&f.data(v.curve), 168) < TARGET);
    f.run(v.trade(1, 1_000_000_000, 1)).unwrap();
    assert_eq!((f.data(v.curve)[8], u64_at(&f.data(v.curve), 168)), (0, TARGET));
    // Refresh the synthetic feed and graduate from phase Open.
    let mut a = f.svm.get_account(&FB_FEED2).unwrap();
    put_u64(&mut a.data, 93, clock.unix_timestamp as u64);
    f.svm.set_account(FB_FEED2, a).unwrap();
    f.run(v.graduate(vault)).unwrap();
    assert_eq!(f.data(v.curve)[8], 2);
    // Redeem refuses the same stray accounts after graduation.
    for i in 0..2u8 {
        let stray = Address::new_from_array([0x90 + i; 32]);
        let mut redeem = v.redeem(vault, 0, 1_000_000_000, 0, 1, 0);
        redeem.accounts[13].pubkey = stray;
        let err = fb_fail(&mut f, redeem);
        assert!(err.contains("Custom(901)"), "{err}");
    }

    // A third curve: every share is burned through the Token program; the reserve has no owner.
    let w = FbView::derive(Address::new_from_array([0xa1; 32]), 0, FB_FEED2, Address::new_from_array([0xa3; 32]), FB_QUOTE2);
    f.run(w.open(vault, 0, 0)).unwrap();
    put(&mut f.svm, w.holder_shares, TOKEN_PROGRAM_ID, make_spl_token_account(&w.shares, &PAYER, 0));
    f.run(w.trade(1, 50_000_000, 1)).unwrap();
    let held = token_amount(&f.svm, &w.holder_shares);
    let mut burn = vec![8];
    burn.extend(held.to_le_bytes());
    f.run(Instruction { program_id: TOKEN_PROGRAM_ID, data: burn,
        accounts: vec![rt_writable(w.holder_shares), rt_writable(w.shares), AccountMeta::new_readonly(PAYER, true)] }).unwrap();
    let reserve = u64_at(&f.data(w.curve), 168);
    assert!(reserve > 0 && mint_supply(&f.svm, &w.shares) == 0);
    let err = fb_fail(&mut f, w.trade(1, 10_000_000, 0));
    assert!(err.contains("Custom(913)"), "{err}");
    let before = token_amount(&f.svm, &treasury);
    let fee_balance = token_amount(&f.svm, &w.fee);
    f.run(w.reset(treasury, 1)).unwrap();
    assert_eq!(token_amount(&f.svm, &treasury) - before, reserve + fee_balance);
    let curve = f.data(w.curve);
    assert_eq!((u64_at(&curve, 144), u64_at(&curve, 168), curve[11]), (10_000_000_000, 0, 1));
}
