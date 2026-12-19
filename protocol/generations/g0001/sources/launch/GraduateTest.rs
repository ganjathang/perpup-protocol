// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Shared fixtures for the graduation and pool runtime runners.
// Fixture identities match the Launch generator's synthetic build input.
use super::*;

const LAUNCH: Address = Address::new_from_array([0x4c; 32]);
const CORE: Address = Address::from_str_const("11111111111111111111111111111112");
const FEED: Address = Address::from_str_const("11111111111111111111111111111113");
const MATCHER: Address = Address::from_str_const("11111111111111111111111111111114");
const ADAPTER: Address = Address::from_str_const("11111111111111111111111111111115");
const DEX: Address = Address::from_str_const("11111111111111111111111111111116");
const QUOTE: Address = Address::from_str_const("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
const PAYER: Address = Address::new_from_array([0x4d; 32]);
const MINT: Address = Address::new_from_array([0x4e; 32]);
const MARKET_FEED: Address = Address::new_from_array([0x4f; 32]);
const PRICE: u64 = 10_000_000;
const NOW: u64 = 1_760_000_000;
const SLOT: u64 = 1_000;
const TARGET: u64 = 500_000_000;
const DONATION: u64 = 12_345;
const BUFFER: u64 = 4_000_000;
const DEPTH: u64 = 15_000_000_000;

fn u64_at(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

fn put_u64(bytes: &mut [u8], offset: usize, value: u64) {
    bytes[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
}

fn put_key(bytes: &mut [u8], offset: usize, key: Address) {
    bytes[offset..offset + 32].copy_from_slice(key.as_ref());
}

fn put(svm: &mut LiteSVM, key: Address, owner: Address, data: Vec<u8>) {
    svm.set_account(
        key,
        Account {
            lamports: svm.minimum_balance_for_rent_exemption(data.len()),
            data,
            owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn spl_account(svm: &mut LiteSVM, account: Address, owner: Address, amount: u64) {
    let mut data = vec![0; 165];
    put_key(&mut data, 0, QUOTE);
    put_key(&mut data, 32, owner);
    put_u64(&mut data, 64, amount);
    data[108] = 1;
    put(svm, account, TOKEN_PROGRAM_ID, data);
}

fn spl_mint(svm: &mut LiteSVM, mint: Address, authority: Address, supply: u64) {
    let mut data = vec![0; 82];
    data[0] = 1;
    put_key(&mut data, 4, authority);
    put_u64(&mut data, 36, supply);
    data[44] = 6;
    data[45] = 1;
    put(svm, mint, TOKEN_PROGRAM_ID, data);
}

struct Fixture {
    svm: LiteSVM,
    curve: Address,
    escrow: Address,
    shares: Address,
    vault: Address,
    market: Address,
    oracle: Address,
    adapter: Address,
    portfolio: Address,
    matcher: Address,
    release: Address,
    fee: Address,
    reward: Address,
    reward_bump: u8,
    payer: Address,
}

impl Fixture {
    fn new() -> Self {
        Self::build(LiteSVM::new().with_sigverify(false), PAYER, true)
    }

    fn build(mut svm: LiteSVM, payer: Address, seed_feed: bool) -> Self {
        for (program, kind) in [
            (LAUNCH, "LAUNCH"),
            (CORE, "CORE"),
            (MATCHER, "MATCHER"),
            (ADAPTER, "ADAPTER"),
        ] {
            let path = std::env::var(format!("PERPUP_GRADUATE_{kind}_ELF")).unwrap();
            svm.add_program(program, &std::fs::read(path).unwrap())
                .unwrap();
        }
        let mut clock: Clock = svm.get_sysvar();
        clock.slot = SLOT;
        clock.unix_timestamp = NOW as i64;
        svm.set_sysvar(&clock);
        // All addresses and balances are synthetic. Seed balance directly without a transaction.
        svm.set_account(
            payer,
            Account {
                lamports: 10_000_000_000,
                data: vec![],
                owner: SYSTEM_PROGRAM_ID,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let (curve, bump) =
            Address::find_program_address(&[b"curv", MINT.as_ref(), &[1, 0]], &LAUNCH);
        let pda = |tag: &[u8]| Address::find_program_address(&[tag, curve.as_ref()], &LAUNCH);
        let (escrow, shares, fee) = (pda(b"escr").0, pda(b"shar").0, pda(b"fesc").0);
        let (market, adapter, portfolio) = (pda(b"mrkt").0, pda(b"adpt").0, pda(b"pfl_").0);
        let (matcher, release) = (pda(b"mctx").0, pda(b"resc").0);
        let (reward, reward_bump) = pda(b"rwrd");
        let (oracle, _) = Address::find_program_address(&[b"orac", adapter.as_ref()], &ADAPTER);
        let (vault, vault_bump) = Address::find_program_address(&[b"dvlt", DEX.as_ref()], &CORE);
        let mut dex_data = vec![0; 136];
        dex_data[..4].copy_from_slice(b"PDEX");
        dex_data[4..7].copy_from_slice(&[2, vault_bump, 6]);
        put_key(&mut dex_data, 8, QUOTE);
        put_key(&mut dex_data, 40, vault);
        put_u64(&mut dex_data, 72, 1);
        put_u64(&mut dex_data, 80, 1);
        put(&mut svm, DEX, CORE, dex_data);
        spl_account(&mut svm, vault, vault, 0);
        spl_account(&mut svm, escrow, curve, TARGET + DONATION);
        spl_account(&mut svm, fee, curve, BUFFER + 17);
        spl_mint(&mut svm, QUOTE, payer, TARGET + DONATION + BUFFER + 17);
        spl_mint(&mut svm, shares, curve, TARGET * 200);
        let mut curve_data = vec![0; 408];
        curve_data[..8].copy_from_slice(b"PUCURVE3");
        curve_data[8..14].copy_from_slice(&[1, bump, 0, 0, 1, 0]);
        for (offset, address) in [(16, MINT), (48, shares), (80, escrow), (112, fee)] {
            put_key(&mut curve_data, offset, address);
        }
        for (offset, value) in [
            (144, TARGET),
            (152, TARGET * 20),
            (160, TARGET * 3800),
            (168, TARGET),
            (176, NOW - 100),
        ] {
            put_u64(&mut curve_data, offset, value);
        }
        put(&mut svm, curve, LAUNCH, curve_data);
        let mut feed_data = vec![0; 240];
        feed_data[..8].copy_from_slice(&0xcdf47e9d6323f122u64.to_le_bytes());
        put_key(&mut feed_data, 8, FEED);
        feed_data[40] = 1;
        put_key(&mut feed_data, 41, MINT);
        feed_data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        for (offset, value) in [
            (73, PRICE),
            (81, PRICE / 20),
            (93, NOW - 60),
            (125, SLOT),
            (208, SLOT - 150),
            (216, DEPTH / 2),
            (224, DEPTH / 2),
        ] {
            put_u64(&mut feed_data, offset, value);
        }
        feed_data[232] = (-9i8) as u8;
        if seed_feed {
            put(&mut svm, MARKET_FEED, FEED, feed_data);
        }
        Self {
            svm,
            curve,
            escrow,
            shares,
            vault,
            market,
            oracle,
            adapter,
            portfolio,
            matcher,
            release,
            fee,
            reward,
            reward_bump,
            payer,
        }
    }

    fn instruction(&self) -> Instruction {
        let readonly = AccountMeta::new_readonly;
        let writable = AccountMeta::new;
        Instruction {
            program_id: LAUNCH,
            data: vec![6],
            accounts: vec![
                writable(self.payer, true),
                writable(self.curve, false),
                readonly(SYSTEM_PROGRAM_ID, false),
                readonly(TOKEN_PROGRAM_ID, false),
                readonly(CORE, false),
                readonly(ADAPTER, false),
                readonly(MATCHER, false),
                readonly(QUOTE, false),
                writable(self.escrow, false),
                readonly(self.shares, false),
                writable(DEX, false),
                writable(self.vault, false),
                writable(self.market, false),
                readonly(self.oracle, false),
                writable(self.adapter, false),
                writable(self.portfolio, false),
                writable(self.matcher, false),
                writable(self.release, false),
                readonly(MARKET_FEED, false),
                writable(self.fee, false),
            ],
        }
    }

    fn data(&self, key: Address) -> Vec<u8> {
        self.svm.get_account(&key).unwrap().data
    }

    fn replace(&mut self, key: Address, offset: usize, value: u64) {
        let mut a = self.svm.get_account(&key).unwrap();
        put_u64(&mut a.data, offset, value);
        self.svm.set_account(key, a).unwrap();
    }

    fn run(&mut self, ix: Instruction) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let mut msg = Message::new(&[ix], Some(&self.payer));
        msg.recent_blockhash = self.svm.latest_blockhash();
        let tx = Transaction::new_unsigned(msg);
        self.svm
            .send_transaction(tx)
            .map(|meta| meta.compute_units_consumed)
            .map_err(|error| format!("{error:?}"))
    }

    fn expect_custom(&mut self, code: u64) {
        let error = self.run(self.instruction()).unwrap_err();
        assert!(error.contains(&format!("Custom({code})")), "{error}");
    }
}

#[test]
fn g0001_graduate_creates_market_and_moves_exact_funds() {
    let mut f = Fixture::new();
    // A stranger fully pre-funded the release escrow. The other accounts still need rent transfers.
    let release_rent = f.svm.minimum_balance_for_rent_exemption(165);
    f.svm
        .set_account(
            f.release,
            Account {
                lamports: release_rent,
                data: vec![],
                owner: SYSTEM_PROGRAM_ID,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
    let compute = f.run(f.instruction()).unwrap();
    assert!(compute <= 400_000, "Graduate used {compute} compute units");
    println!("Graduate compute units: {compute}");
    let curve = f.data(f.curve);
    assert_eq!(curve[8], 2);
    assert_eq!(curve[14], (-9i8) as u8);
    assert_eq!(curve[15], f.reward_bump);
    assert_eq!(&curve[192..224], f.market.as_ref());
    assert_eq!(&curve[224..256], f.portfolio.as_ref());
    assert_eq!(&curve[256..288], f.matcher.as_ref());
    assert_eq!(&curve[288..320], f.release.as_ref());
    assert_eq!(&curve[320..352], MARKET_FEED.as_ref());
    for (offset, expected) in [
        (152, TARGET * 20),
        (160, TARGET * 3800),
        (168, 0),
        (176, 0),
        (184, NOW),
        (352, 1),
        (360, PRICE),
        (368, DEPTH),
        (376, BUFFER),
        (392, 0),
        (400, 0),
    ] {
        assert_eq!(u64_at(&curve, offset), expected, "curve field {offset}");
    }
    let market = f.data(f.market);
    assert_eq!(u64_at(&market, 80), PRICE);
    assert_eq!(u64_at(&market, 168), 4_444_444);
    assert_eq!(u64_at(&market, 400), BUFFER);
    assert_eq!(&market[312..344], f.reward.as_ref());
    let adapter = f.data(f.adapter);
    assert_eq!(&adapter[40..72], f.market.as_ref());
    assert_eq!(&adapter[72..104], MARKET_FEED.as_ref());
    assert_eq!(&adapter[160..192], MINT.as_ref());
    let matcher = f.data(f.matcher);
    assert_eq!(u64_at(&curve, 352), u64_at(&market, 8));
    assert_eq!(u64_at(&market, 8), u64_at(&matcher, 176)); // AmmOff.allowedMarkets[0]
    // OracleAmmMatcher.lean at the pinned upstream commit:
    // AmmOff.cooldownSlots = 304, AmmOff.slotsBase = 384.
    const SLOTS_BASE: usize = 384;
    assert_eq!(u64_at(&matcher, 304), 2_667);
    assert_eq!(u64_at(&matcher, SLOTS_BASE + 8), 3_333_333); // AmmSlotOff.maxInvQty
    assert_eq!(u64_at(&matcher, SLOTS_BASE + 16), 555_555); // AmmSlotOff.maxFillQty
    let portfolio = f.data(f.portfolio);
    assert_eq!(u64_at(&portfolio, 88), TARGET + DONATION);
    assert_eq!(&portfolio[56..88], f.curve.as_ref());
    assert_eq!(&portfolio[112..144], f.matcher.as_ref());
    assert_eq!(u64_at(&f.data(f.vault), 64), TARGET + DONATION + BUFFER);
    assert_eq!(u64_at(&f.data(f.escrow), 64), 0);
    assert_eq!(u64_at(&f.data(f.fee), 64), 17);
    assert_eq!(u64_at(&f.data(f.shares), 36), TARGET * 200);
    assert_eq!(
        f.svm.get_account(&f.release).unwrap().lamports,
        release_rent
    );
    let release = f.data(f.release);
    assert_eq!(&release[..32], QUOTE.as_ref());
    assert_eq!(&release[32..64], f.curve.as_ref());
    assert_eq!(u64_at(&release, 64), 0);
    f.expect_custom(900);
}

#[test]
fn g0001_graduate_respects_error_order_and_rolls_back() {
    let mut no_holders = Fixture::new();
    no_holders.replace(no_holders.shares, 36, 0);
    no_holders.replace(MARKET_FEED, 93, NOW - 61);
    no_holders.expect_custom(913);
    let mut dex = Fixture::new();
    let wrong_dex = Address::new_from_array([0x50; 32]);
    let dex_data = dex.data(DEX);
    put(&mut dex.svm, wrong_dex, CORE, dex_data);
    let mut ix = dex.instruction();
    ix.accounts[10].pubkey = wrong_dex;
    assert!(dex.run(ix).unwrap_err().contains("Custom(901)"));
    let mut confidence = Fixture::new();
    confidence.replace(MARKET_FEED, 81, PRICE / 20 + 1);
    confidence.expect_custom(905);
    let mut stale = Fixture::new();
    stale.replace(MARKET_FEED, 93, NOW - 61);
    stale.expect_custom(906);
    stale.replace(MARKET_FEED, 93, NOW);
    stale.replace(MARKET_FEED, 208, SLOT - 151);
    stale.expect_custom(906);
    let mut window = Fixture::new();
    window.replace(MARKET_FEED, 73, PRICE - 1);
    window.expect_custom(914);
    let mut cap = Fixture::new();
    cap.replace(MARKET_FEED, 216, 2_999);
    cap.replace(MARKET_FEED, 224, 3_000);
    cap.expect_custom(915);
    let mut underfunded = Fixture::new();
    underfunded.replace(underfunded.escrow, 64, TARGET - 1);
    underfunded.expect_custom(904);
    assert_eq!(underfunded.data(underfunded.curve)[8], 1);
    assert_eq!(u64_at(&underfunded.data(underfunded.fee), 64), BUFFER + 17);
    assert_eq!(underfunded.svm.get_account(&underfunded.market), None);
}

#[test]
fn g0001_graduate_requires_exact_instruction_shape_and_distinct_accounts() {
    let mut f = Fixture::new();
    let mut long_data = f.instruction();
    long_data.data.push(0);
    assert!(
        f.run(long_data)
            .unwrap_err()
            .contains("InvalidInstructionData")
    );
    let mut short_accounts = f.instruction();
    short_accounts.accounts.pop();
    assert!(
        f.run(short_accounts)
            .unwrap_err()
            .contains("InvalidInstructionData")
    );
    let mut duplicate = f.instruction();
    duplicate.accounts[19].pubkey = f.escrow;
    assert!(f.run(duplicate).unwrap_err().contains("Custom(901)"));
    assert_eq!(f.data(f.curve)[8], 1);
    assert_eq!(f.svm.get_account(&f.market), None);
}

#[test]
fn g0001_graduate_accepts_a_full_phase_zero_curve() {
    let mut f = Fixture::new();
    let mut a = f.svm.get_account(&f.curve).unwrap();
    a.data[8] = 0;
    put_u64(&mut a.data, 176, 0);
    f.svm.set_account(f.curve, a).unwrap();
    f.run(f.instruction()).unwrap();
    assert_eq!(f.data(f.curve)[8], 2);
    assert_eq!(u64_at(&f.data(f.portfolio), 88), TARGET + DONATION);
}
