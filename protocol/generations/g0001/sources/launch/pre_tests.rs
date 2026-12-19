// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Local LiteSVM tests for PreHarness. Core bootstrap/resolution accounts are synthetic.
use super::*;

const PROGRAM: Address = Address::new_from_array([0x50; 32]);
const QUOTE: Address = Address::new_from_array([0x40; 32]);
const CORE: Address = Address::new_from_array([0x42; 32]);
const DEX: Address = Address::new_from_array([0x45; 32]);
const TREASURY: Address = Address::new_from_array([0x46; 32]);
const DEX_VAULT: Address = Address::new_from_array([0x47; 32]);
const MINT: Address = Address::new_from_array([0x48; 32]);
const TARGET: u64 = 500_000_000;
const VQUOTE: u64 = 19 * TARGET;
const VSHARES: u64 = 4_000 * TARGET;
const SEED: u64 = 4_000_000;
const START_TIME: i64 = 1_760_000_000;

struct Curve {
    address: Address,
    bump: u8,
    state: Address,
    state_bump: u8,
    shares: Address,
    escrow: Address,
    fees: Address,
}

impl Curve {
    fn new(epoch: u16) -> Self {
        let (state, state_bump) =
            Address::find_program_address(&[b"mnts", MINT.as_ref()], &PROGRAM);
        let (address, bump) = Address::find_program_address(
            &[b"curv", MINT.as_ref(), &epoch.to_le_bytes()],
            &PROGRAM,
        );
        let child =
            |tag: &[u8]| Address::find_program_address(&[tag, address.as_ref()], &PROGRAM).0;
        Self {
            address,
            bump,
            state,
            state_bump,
            shares: child(b"shar"),
            escrow: child(b"escr"),
            fees: child(b"fesc"),
        }
    }

    fn expected(&self, epoch: u16, tier: u8, target: u64) -> Vec<u8> {
        let mut d = vec![0; 408];
        d[0..8].copy_from_slice(b"PUCURVE3");
        d[9] = self.bump;
        d[11] = tier;
        d[12..14].copy_from_slice(&epoch.to_le_bytes());
        d[16..48].copy_from_slice(MINT.as_ref());
        d[48..80].copy_from_slice(self.shares.as_ref());
        d[80..112].copy_from_slice(self.escrow.as_ref());
        d[112..144].copy_from_slice(self.fees.as_ref());
        for (off, value) in [(144, target), (152, target * 19), (160, target * 4_000)] {
            d[off..off + 8].copy_from_slice(&value.to_le_bytes());
        }
        d
    }
}

struct Env {
    svm: LiteSVM,
    payer: Keypair,
    buyer_quote: Address,
    treasury: Address,
}

impl Env {
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let elf = std::fs::read(std::env::var("PERPUP_G1_PRE_ELF").unwrap()).unwrap();
        svm.add_program(PROGRAM, &elf).unwrap();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        let set = |svm: &mut LiteSVM, address, owner, data: Vec<u8>| {
            let lamports = svm.minimum_balance_for_rent_exemption(data.len());
            svm.set_account(
                address,
                Account {
                    owner,
                    data,
                    lamports,
                    ..Account::default()
                },
            )
            .unwrap();
        };
        set(
            &mut svm,
            QUOTE,
            TOKEN_PROGRAM_ID,
            make_spl_mint(6, TARGET * 4, &payer.pubkey()),
        );
        set(
            &mut svm,
            DEX_VAULT,
            TOKEN_PROGRAM_ID,
            make_spl_token_account(&QUOTE, &DEX_VAULT, 0),
        );
        let mut dex = vec![0; 136];
        dex[0..4].copy_from_slice(b"PDEX");
        dex[6] = 6;
        dex[8..40].copy_from_slice(QUOTE.as_ref());
        dex[40..72].copy_from_slice(DEX_VAULT.as_ref());
        set(&mut svm, DEX, CORE, dex);
        let buyer_quote = create_tok_acc(&mut svm, &QUOTE, &payer.pubkey(), TARGET * 4);
        let treasury = create_tok_acc(&mut svm, &QUOTE, &TREASURY, 0);
        let mut e = Self {
            svm,
            payer,
            buyer_quote,
            treasury,
        };
        e.time(START_TIME);
        e
    }

    fn time(&mut self, ts: i64) {
        let mut clock: Clock = self.svm.get_sysvar();
        clock.slot += 1;
        clock.unix_timestamp = ts;
        self.svm.set_sysvar(&clock);
        self.svm.expire_blockhash();
    }

    fn open(&self, c: &Curve, tier: u8) -> Instruction {
        let mut data = vec![0];
        data.extend_from_slice(MINT.as_ref());
        data.push(tier);
        Instruction {
            program_id: PROGRAM,
            data,
            accounts: vec![
                AccountMeta::new(self.payer.pubkey(), true),
                AccountMeta::new(c.state, false),
                AccountMeta::new(c.address, false),
                AccountMeta::new(c.shares, false),
                AccountMeta::new(c.escrow, false),
                AccountMeta::new(c.fees, false),
                ro(QUOTE),
                ro(TOKEN_PROGRAM_ID),
                ro(SYSTEM_PROGRAM_ID),
                ro(DEX),
                ro(DEX_VAULT),
            ],
        }
    }

    fn relaunch(&self, old: &Curve, new: &Curve, market: Address, tier: u8) -> Instruction {
        let mut ix = self.open(new, tier);
        ix.data[0] = 8;
        ix.accounts.extend([ro(old.address), ro(market)]);
        ix
    }

    fn trade(
        &self,
        c: &Curve,
        user_shares: Address,
        opcode: u8,
        amount: u64,
        min: u64,
    ) -> Instruction {
        let mut data = vec![opcode];
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&min.to_le_bytes());
        if opcode == 3 {
            data.push(0);
        }
        Instruction {
            program_id: PROGRAM,
            data,
            accounts: vec![
                AccountMeta::new_readonly(self.payer.pubkey(), true),
                AccountMeta::new(c.address, false),
                AccountMeta::new(c.shares, false),
                AccountMeta::new(user_shares, false),
                ro(QUOTE),
                AccountMeta::new(c.escrow, false),
                AccountMeta::new(self.buyer_quote, false),
                AccountMeta::new(c.fees, false),
                ro(TOKEN_PROGRAM_ID),
            ],
        }
    }

    fn sweep(&self, c: &Curve) -> Instruction {
        Instruction {
            program_id: PROGRAM,
            data: vec![10],
            accounts: vec![
                ro(c.address),
                AccountMeta::new(c.fees, false),
                ro(QUOTE),
                AccountMeta::new(self.treasury, false),
                ro(TOKEN_PROGRAM_ID),
            ],
        }
    }

    fn reset(&self, c: &Curve, tier: u8) -> Instruction {
        Instruction {
            program_id: PROGRAM,
            data: vec![11, tier],
            accounts: vec![
                AccountMeta::new(c.address, false),
                ro(c.shares),
                AccountMeta::new(c.escrow, false),
                ro(QUOTE),
                AccountMeta::new(self.treasury, false),
                ro(TOKEN_PROGRAM_ID),
                AccountMeta::new(c.fees, false),
            ],
        }
    }

    fn send(&mut self, ix: Instruction) -> Result<u64, String> {
        self.svm.expire_blockhash();
        send_ixs_try(&mut self.svm, &[ix], &self.payer, &[&self.payer])
    }

    fn ok(&mut self, ix: Instruction) -> u64 {
        self.send(ix).unwrap()
    }

    fn refused(&mut self, ix: Instruction, code: u32) {
        let snap: Vec<_> = ix
            .accounts
            .iter()
            .filter(|a| a.pubkey != self.payer.pubkey())
            .map(|a| (a.pubkey, self.svm.get_account(&a.pubkey)))
            .collect();
        let err = self.send(ix).unwrap_err();
        assert!(err.contains(&format!("Custom({code})")), "{err}");
        for (key, account) in snap {
            assert_eq!(self.svm.get_account(&key), account, "{key}");
        }
    }

    fn data(&self, key: Address) -> Vec<u8> {
        self.svm.get_account(&key).unwrap().data
    }
    fn curve_at(&self, c: &Curve, offset: usize) -> u64 {
        u64::from_le_bytes(self.data(c.address)[offset..offset + 8].try_into().unwrap())
    }
    fn user_shares(&mut self, c: &Curve) -> Address {
        create_tok_acc(&mut self.svm, &c.shares, &self.payer.pubkey(), 0)
    }
}

fn ro(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}

fn fee(output: u64) -> u64 {
    ((u128::from(output) * 95).div_ceil(10_000)) as u64
}

#[test]
fn g0001_pre_open_validates_dex_and_allocates_the_canonical_accounts() {
    let mut e = Env::new();
    let c = Curve::new(0);
    let mut wrong_dex = e.open(&c, 99);
    wrong_dex.accounts[9] = ro(Address::new_unique());
    e.refused(wrong_dex, 901);
    e.refused(e.open(&c, 99), 920);
    e.refused(e.open(&Curve::new(1), 0), 901);
    let prefund = e.svm.minimum_balance_for_rent_exemption(0);
    e.svm.airdrop(&c.state, prefund).unwrap();
    e.svm.airdrop(&c.address, prefund).unwrap();
    assert!(e.ok(e.open(&c, 0)) <= 200_000);
    assert_eq!(e.data(c.address), c.expected(0, 0, TARGET));
    let mut state = vec![0; 64];
    state[0..8].copy_from_slice(b"PUMINT01");
    state[8] = c.state_bump;
    state[16..48].copy_from_slice(MINT.as_ref());
    assert_eq!(e.data(c.state), state);
    for a in [c.escrow, c.fees] {
        assert_eq!(e.data(a), make_spl_token_account(&QUOTE, &c.address, 0));
        assert_eq!(e.svm.get_account(&a).unwrap().owner, TOKEN_PROGRAM_ID);
    }
    assert_eq!(e.data(c.shares), make_spl_mint(6, 0, &c.address));
    e.refused(e.open(&c, 0), 900);
}

#[test]
fn g0001_pre_buy_cap_reopen_and_sell_follow_actual_token_balances() {
    let mut e = Env::new();
    let c = Curve::new(0);
    e.ok(e.open(&c, 0));
    let shares = e.user_shares(&c);
    let expected_shares = TARGET * 200;
    e.refused(e.trade(&c, shares, 1, TARGET * 2, expected_shares + 1), 903);
    e.time(-1);
    e.refused(e.trade(&c, shares, 1, TARGET * 2, expected_shares), 900);
    e.time(START_TIME);
    assert!(e.ok(e.trade(&c, shares, 1, TARGET * 2, expected_shares)) <= 200_000);
    assert_eq!(e.data(c.address)[8], 1);
    assert_eq!(e.curve_at(&c, 176), START_TIME as u64);
    assert_eq!(e.curve_at(&c, 152), VQUOTE + TARGET);
    assert_eq!(e.curve_at(&c, 160), VSHARES - expected_shares);
    assert_eq!(token_amount(&e.svm, &c.escrow), TARGET);
    assert_eq!(token_amount(&e.svm, &c.fees), fee(TARGET));
    assert_eq!(token_amount(&e.svm, &shares), expected_shares);
    e.refused(e.trade(&c, shares, 3, 1, 0), 900);
    e.refused(e.reset(&c, 1), 919);
    let reopen = Instruction {
        program_id: PROGRAM,
        data: vec![5],
        accounts: vec![AccountMeta::new(c.address, false)],
    };
    e.time(START_TIME + 599);
    e.refused(reopen.clone(), 909);
    e.time(START_TIME + 600);
    e.ok(reopen);
    assert_eq!(e.data(c.address)[8], 0);
    assert_eq!(e.data(c.address)[10], 1);
    assert_eq!(e.curve_at(&c, 176), 0);
    let burn = expected_shares / 2;
    let output = (u128::from(burn) * u128::from(VQUOTE + TARGET)
        / u128::from(VSHARES - expected_shares + burn)) as u64;
    let net = output - fee(output);
    e.refused(e.trade(&c, shares, 3, burn, net + 1), 903);
    let cash = token_amount(&e.svm, &e.buyer_quote);
    assert!(e.ok(e.trade(&c, shares, 3, burn, net)) <= 200_000);
    assert_eq!(token_amount(&e.svm, &e.buyer_quote), cash + net);
    assert_eq!(e.curve_at(&c, 168), TARGET - output);
    e.ok(e.trade(&c, shares, 1, TARGET * 2, 1));
    assert_eq!(
        e.data(c.address)[8],
        0,
        "reopened curves do not freeze again"
    );
    let last = mint_supply(&e.svm, &c.shares);
    e.ok(e.trade(&c, shares, 3, last, TARGET - fee(TARGET)));
    assert_eq!(e.curve_at(&c, 168), 0);
    assert_eq!(token_amount(&e.svm, &c.escrow), 0);
    assert_eq!(mint_supply(&e.svm, &c.shares), 0);
}

#[test]
fn g0001_pre_sweep_retains_seed_and_reset_recovers_an_orphan_reserve() {
    let mut e = Env::new();
    let c = Curve::new(0);
    e.ok(e.open(&c, 0));
    let user_shares = e.user_shares(&c);
    // Leave the curve open below target to expose the no-holder Buy guard after an external burn.
    let amount = 504_749_900;
    e.ok(e.trade(&c, user_shares, 1, amount, 1));
    let reserve = e.curve_at(&c, 168);
    assert!(reserve < TARGET);
    let fees_before = token_amount(&e.svm, &c.fees);
    assert!(fees_before > SEED);
    let curve_before = e.data(c.address);
    e.ok(e.sweep(&c));
    assert_eq!(e.data(c.address), curve_before);
    assert_eq!(token_amount(&e.svm, &c.fees), SEED);
    assert_eq!(token_amount(&e.svm, &e.treasury), fees_before - SEED);
    e.ok(e.sweep(&c));
    assert_eq!(token_amount(&e.svm, &c.fees), SEED);

    let share_supply = mint_supply(&e.svm, &c.shares);
    let mut data = vec![8];
    data.extend_from_slice(&share_supply.to_le_bytes());
    e.ok(Instruction {
        program_id: TOKEN_PROGRAM_ID,
        data,
        accounts: vec![
            AccountMeta::new(user_shares, false),
            AccountMeta::new(c.shares, false),
            AccountMeta::new_readonly(e.payer.pubkey(), true),
        ],
    });
    e.refused(e.trade(&c, user_shares, 1, 100, 1), 913);
    e.ok(e.reset(&c, 1));
    assert_eq!(e.data(c.address), c.expected(0, 1, 10_000_000_000));
    assert_eq!(token_amount(&e.svm, &c.escrow), 0);
    assert_eq!(token_amount(&e.svm, &c.fees), 0);
    assert_eq!(token_amount(&e.svm, &e.treasury), reserve + fees_before);
}

#[test]
fn g0001_pre_relaunch_accepts_only_the_next_epoch_after_resolution() {
    let mut e = Env::new();
    let old = Curve::new(0);
    let new = Curve::new(1);
    let market = Address::find_program_address(&[b"mrkt", old.address.as_ref()], &PROGRAM).0;
    e.ok(e.open(&old, 0));
    e.refused(e.relaunch(&old, &new, market, 1), 921);
    // Synthetic prior Graduate and Core market states. Neither program is exercised here.
    let mut c = e.svm.get_account(&old.address).unwrap();
    c.data[8] = 2;
    c.data[192..224].copy_from_slice(market.as_ref());
    e.svm.set_account(old.address, c.clone()).unwrap();
    let mut market_data = Account {
        owner: CORE,
        data: vec![0; 464],
        lamports: e.svm.minimum_balance_for_rent_exemption(464),
        ..Account::default()
    };
    market_data.data[0..4].copy_from_slice(b"MKTP");
    for status in [0, 1] {
        market_data.data[4] = status;
        e.svm.set_account(market, market_data.clone()).unwrap();
        e.refused(e.relaunch(&old, &new, market, 1), 921);
    }
    market_data.data[4] = 2;
    e.svm.set_account(market, market_data).unwrap();
    e.refused(e.relaunch(&old, &Curve::new(2), market, 1), 901);
    e.ok(e.relaunch(&old, &new, market, 1));
    assert_eq!(e.data(old.address), c.data);
    assert_eq!(&e.data(old.state)[10..12], &1u16.to_le_bytes());
    assert_eq!(e.data(new.address), new.expected(1, 1, 10_000_000_000));
    let shares = e.user_shares(&new);
    e.ok(e.trade(&new, shares, 1, 1_000_000, 1));
    let all = mint_supply(&e.svm, &new.shares);
    let output = e.curve_at(&new, 168);
    e.ok(e.trade(&new, shares, 3, all, output - fee(output)));
    assert_eq!(e.curve_at(&new, 168), 0);
    assert_eq!(e.data(old.address), c.data);
}
