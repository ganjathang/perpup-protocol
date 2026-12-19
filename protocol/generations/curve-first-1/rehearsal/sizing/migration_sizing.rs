// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Single-transaction migration sizing against the unmodified upstream programs.
// Copied into percolator-lean's svm-runner by ../../build.sh --test and run there; it uses the upstream
// harness helpers (BoringEnv, ix_* builders, legacy_tx_wire_bytes). It measures the upstream part of a
// migration in ONE transaction:
//   CreateMarket (Core op 2), InitAdapter (Adapter op 0), InitVault (Vault op 0, CPIs Core InitPortfolio),
//   DepositVault (Vault op 2, CPIs Core DepositCollateral and SPL TransferChecked), InitOracleAmm
//   (Matcher op 0), SetVaultMatcher (Vault op 1, CPIs Core SetPortfolioMatcher).
// Variants: upstream-preallocated (top-level upstream instructions, accounts preallocated, keypair signers);
// upstream-create-in-tx (the same plus a System CreateAccount per new account); standin-pda (one instruction
// to MigrationStandIn.lean, which does all of it by CPI with every required signer a PDA of the stand-in; no
// Launch logic). Each runs as a legacy and as a v0 transaction with one address lookup table holding every
// key that is neither a signer nor a top-level program. Wire sizes are counted from the compiled message in
// the Solana wire format (LiteSVM itself does not enforce the 1,232-byte packet limit).
use super::*;
use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;

const PACKET_BYTES: usize = 1232;

fn sizing_elf(name: &str) -> Vec<u8> {
    std::fs::read(crate::repo_root().join("build").join(name)).unwrap_or_else(|e| panic!("build/{name} missing ({e})"))
}

struct Migration {
    ixs: Vec<Instruction>,
    signers: Vec<Keypair>,
}

fn setup() -> (BoringEnv, Address, Address, Address, Address, [u8; 32]) {
    let mut e = BoringEnv::new(&sizing_elf("percolator.so"));
    let adapter_prog = Keypair::new().pubkey();
    let pv_prog = Keypair::new().pubkey();
    let amm_prog = Keypair::new().pubkey();
    e.svm.add_program(adapter_prog, &sizing_elf("oracle_adapter.so")).unwrap();
    e.svm.add_program(pv_prog, &sizing_elf("percolator_vault.so")).unwrap();
    e.svm.add_program(amm_prog, &sizing_elf("oracle_amm_matcher.so")).unwrap();
    let mut clock: Clock = e.svm.get_sysvar();
    if clock.unix_timestamp < 1_760_000_000 {
        clock.unix_timestamp = 1_760_000_000;
        e.svm.set_sysvar(&clock);
    }
    // First price publication: a fresh Pyth-layout feed exists before the migration transaction.
    let pyth_prog = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let feed_id = [0x42u8; 32];
    let feed = create_prog_acc(&mut e.svm, &pyth_prog, 133);
    let mut acc = e.svm.get_account(&feed).unwrap();
    acc.data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    acc.data[40] = 1;
    acc.data[41..73].copy_from_slice(&feed_id);
    acc.data[73..81].copy_from_slice(&((100 * POS_SCALE) as i64).to_le_bytes());
    acc.data[81..89].copy_from_slice(&100_000u64.to_le_bytes());
    acc.data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    acc.data[93..101].copy_from_slice(&clock.unix_timestamp.to_le_bytes());
    acc.data[125..133].copy_from_slice(&e.slot.to_le_bytes());
    e.svm.set_account(feed, acc).unwrap();
    (e, adapter_prog, pv_prog, amm_prog, feed, feed_id)
}

fn adapter_init_data(orac_bump: u8, feed_id: [u8; 32]) -> Vec<u8> {
    let mut d = vec![0u8; 60];
    d[1] = orac_bump;
    d[2] = 1;
    d[4..12].copy_from_slice(&60u64.to_le_bytes());
    d[12..20].copy_from_slice(&500u64.to_le_bytes());
    d[28..60].copy_from_slice(&feed_id);
    d
}

fn migration(e: &mut BoringEnv, adapter_prog: Address, pv_prog: Address, amm_prog: Address, feed: Address, feed_id: [u8; 32], preallocate: bool) -> Migration {
    let adp_kp = Keypair::new();
    let mkt_kp = Keypair::new();
    let vault_kp = Keypair::new();
    let pfl_kp = Keypair::new();
    let ctx_kp = Keypair::new();
    let rec_kp = Keypair::new();
    let depositor = Keypair::new();
    e.svm.airdrop(&depositor.pubkey(), 1_000_000_000).unwrap();
    let created = [
        (mkt_kp.pubkey(), MKT_SIZE, e.prog_id),
        (adp_kp.pubkey(), ADP_SIZE, adapter_prog),
        (vault_kp.pubkey(), PV_SIZE, pv_prog),
        (pfl_kp.pubkey(), PFL_SIZE, e.prog_id),
        (ctx_kp.pubkey(), ORACLE_AMM_SIZE, amm_prog),
        (rec_kp.pubkey(), PV_REC_SIZE, pv_prog),
    ];
    let mut ixs = Vec::new();
    for &(addr, size, owner) in &created {
        if preallocate {
            create_prog_acc_at(&mut e.svm, addr, &owner, size);
        } else {
            let rent = e.svm.minimum_balance_for_rent_exemption(size);
            ixs.push(create_account_ix(e.payer.pubkey(), addr, rent, size as u64, owner));
        }
    }
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp_kp.pubkey().as_ref()], &adapter_prog);
    let (auth, bump) = Address::find_program_address(&[b"pvlt", vault_kp.pubkey().as_ref()], &pv_prog);
    let fee_tok = create_tok_acc(&mut e.svm, &e.mint, &auth, 0);
    let escrow = create_tok_acc(&mut e.svm, &e.mint, &depositor.pubkey(), 500 * POS_SCALE);
    let market_id = read_u64(&e.svm, &e.dex, DEX_NEXT_MARKET_ID);
    ixs.push(ix_create_market(
        e.prog_id, e.dex, mkt_kp.pubkey(), e.mint, orac_pda, e.payer.pubkey(),
        100 * POS_SCALE, 10, 2667, 1000, 500, 50, 30, 75, 10_000 * POS_SCALE,
    ));
    ixs.push(Instruction {
        program_id: adapter_prog,
        accounts: vec![
            AccountMeta::new(adp_kp.pubkey(), true),
            AccountMeta::new_readonly(e.admin.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false),
            AccountMeta::new_readonly(mkt_kp.pubkey(), false),
            AccountMeta::new_readonly(feed, false),
        ],
        data: adapter_init_data(orac_bump, feed_id),
    });
    ixs.push(ix_init_pv_vault(pv_prog, vault_kp.pubkey(), e.payer.pubkey(), e.dex, pfl_kp.pubkey(), auth, fee_tok,
        e.prog_id, amm_prog, bump, 0, 0, POS_SCALE, &[market_id]));
    ixs.push(with_fresh_pv_receipt(ix_deposit_pv(pv_prog, vault_kp.pubkey(), rec_kp.pubkey(), depositor.pubkey(), escrow,
        e.dex, pfl_kp.pubkey(), e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 500 * POS_SCALE)));
    ixs.push(ix_init_oracle_amm(amm_prog, ctx_kp.pubkey(), pfl_kp.pubkey(), e.prog_id, feed, mkt_kp.pubkey(), adp_kp.pubkey(),
        0, 1, market_id, 15, 3, 18, 10, 20_000, 100 * POS_SCALE, 50 * POS_SCALE, 15_000, 60, 500, Some(feed_id)));
    ixs.push(ix_set_pv_matcher(pv_prog, vault_kp.pubkey(), e.payer.pubkey(), pfl_kp.pubkey(), auth, e.prog_id, Some(ctx_kp.pubkey()), None));
    let mut signers = vec![adp_kp, vault_kp, rec_kp, ctx_kp, depositor];
    if !preallocate {
        signers.push(mkt_kp);
        signers.push(pfl_kp);
    }
    Migration { ixs, signers }
}

// System program CreateAccount (instruction 0): lamports u64, space u64, owner.
fn create_account_ix(from: Address, to: Address, lamports: u64, space: u64, owner: Address) -> Instruction {
    let mut data = vec![0u8; 52];
    data[4..12].copy_from_slice(&lamports.to_le_bytes());
    data[12..20].copy_from_slice(&space.to_le_bytes());
    data[20..52].copy_from_slice(owner.as_ref());
    Instruction {
        program_id: SYSTEM_PROGRAM_ID,
        accounts: vec![AccountMeta::new(from, true), AccountMeta::new(to, true)],
        data,
    }
}

// Address lookup table account: 56-byte LookupTableMeta (discriminator 1, never deactivated, extended at
// slot 0, no authority), then the addresses. The caller advances one slot before using it.
fn install_lookup_table(e: &mut BoringEnv, addresses: &[Address]) -> Address {
    let key = Keypair::new().pubkey();
    let mut data = vec![0u8; 56];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..12].copy_from_slice(&u64::MAX.to_le_bytes());
    for a in addresses {
        data.extend_from_slice(a.as_ref());
    }
    let lamports = e.svm.minimum_balance_for_rent_exemption(data.len());
    let owner = Address::from_str_const("AddressLookupTab1e1111111111111111111111111");
    e.svm.set_account(key, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    key
}

// Wire size of a signed v0 transaction: signatures, version prefix, header, static keys, blockhash,
// compiled instructions and lookups, each vector with its compact-u16 length.
fn v0_wire_bytes(sigs: usize, m: &v0::Message) -> usize {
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

fn max_invoke_depth(logs: &[String]) -> usize {
    logs.iter()
        .filter_map(|l| l.split(" invoke [").nth(1))
        .filter_map(|r| r.trim_end_matches(']').parse().ok())
        .max()
        .unwrap_or(0)
}

struct Sizing {
    wire: usize,
    keys: usize,
    signatures: usize,
    cu: u64,
    depth: usize,
}

// Sends `ixs` as a legacy transaction or as v0 with one lookup table, prints one PERPUP_SIZING line and
// returns the measurements.
fn send_measured(e: &mut BoringEnv, label: &str, ixs: &[Instruction], extra: &[&Keypair], use_v0: bool) -> Sizing {
    let payer_kp = e.payer.insecure_clone();
    let mut signers: Vec<&Keypair> = vec![&payer_kp];
    signers.extend_from_slice(extra);
    let payer = payer_kp.pubkey();
    let legacy = Message::new(ixs, Some(&payer));
    let keys = legacy.account_keys.len();
    let programs: std::collections::BTreeSet<Address> = ixs.iter().map(|ix| ix.program_id).collect();
    let data_bytes: usize = ixs.iter().map(|ix| ix.data.len()).sum();
    let (wire, looked_up, static_keys, res) = if use_v0 {
        let table: Vec<Address> = legacy.account_keys.iter().copied()
            .filter(|k| !programs.contains(k) && !signers.iter().any(|s| s.pubkey() == *k))
            .collect();
        let lut = install_lookup_table(e, &table);
        e.slot += 1;
        set_slot(&mut e.svm, e.slot);
        e.svm.expire_blockhash();
        let alt = AddressLookupTableAccount { key: lut, addresses: table };
        let msg = v0::Message::try_compile(&payer, ixs, &[alt], e.svm.latest_blockhash()).unwrap();
        let wire = v0_wire_bytes(signers.len(), &msg);
        let looked_up: usize = msg.address_table_lookups.iter()
            .map(|l| l.writable_indexes.len() + l.readonly_indexes.len()).sum();
        let static_keys = msg.account_keys.len();
        let tx = VersionedTransaction::try_new(VersionedMessage::V0(msg), &signers).unwrap();
        (wire, looked_up, static_keys, e.svm.send_transaction(tx))
    } else {
        e.svm.expire_blockhash();
        let tx = Transaction::new(&signers, legacy.clone(), e.svm.latest_blockhash());
        (legacy_tx_wire_bytes(&tx), 0, keys, e.svm.send_transaction(tx))
    };
    let res = res.unwrap_or_else(|err| panic!("{label}: migration transaction failed: {err:?}"));
    println!("PERPUP_SIZING {{\"variant\":\"{label}\",\"format\":\"{}\",\"instructions\":{},\"accountKeys\":{keys},\"staticKeys\":{static_keys},\"lookedUp\":{looked_up},\"signatures\":{},\"instructionDataBytes\":{data_bytes},\"wireBytes\":{wire},\"fitsPacket\":{},\"cu\":{},\"maxInvokeDepth\":{}}}",
        if use_v0 { "v0" } else { "legacy" }, ixs.len(), signers.len(), wire <= PACKET_BYTES,
        res.compute_units_consumed, max_invoke_depth(&res.logs));
    Sizing { wire, keys, signatures: signers.len(), cu: res.compute_units_consumed, depth: max_invoke_depth(&res.logs) }
}

fn run_upstream_variant(label: &str, preallocate: bool, use_v0: bool) {
    let (mut e, adapter_prog, pv_prog, amm_prog, feed, feed_id) = setup();
    let m = migration(&mut e, adapter_prog, pv_prog, amm_prog, feed, feed_id, preallocate);
    let extra: Vec<&Keypair> = m.signers.iter().collect();
    send_measured(&mut e, label, &m.ixs, &extra, use_v0);
}

// Quote-token amount (SPL account offset 64) of every token-program account the instruction touches.
fn token_balances(e: &BoringEnv, ix: &Instruction) -> std::collections::BTreeMap<Address, u64> {
    ix.accounts.iter()
        .filter_map(|m| e.svm.get_account(&m.pubkey).filter(|a| a.owner == TOKEN_PROGRAM_ID && a.data.len() >= 165).map(|_| m.pubkey))
        .map(|k| (k, read_u64(&e.svm, &k, 64)))
        .collect()
}

// Recorded measurements of the stand-in migration. The wire size, account count,
// signature count and depth are deterministic and asserted exactly; CU may move with PDA bump search and
// is asserted within CU_TOLERANCE of the recorded value.
const STANDIN_V0_WIRE: usize = 670;
const STANDIN_LEGACY_WIRE: usize = 1316;
const STANDIN_ACCOUNTS: usize = 24;
const STANDIN_CU: u64 = 30_160;
const CU_TOLERANCE: u64 = 1_500;
const STANDIN_DEPTH: usize = 4;
const MIGRATED_QUOTE: u64 = 500 * POS_SCALE;

// One instruction to the stand-in; every account upstream wants signed is a stand-in PDA ["pd", tag].
fn run_standin_variant(label: &str, use_v0: bool) {
    let (mut e, adapter_prog, pv_prog, amm_prog, feed, feed_id) = setup();
    let standin = Keypair::new().pubkey();
    e.svm.add_program(standin, &sizing_elf("perpup_migration_standin.so")).unwrap();
    let pda = |tag: u8| Address::find_program_address(&[b"pd", &[tag]], &standin);
    let (mkt, b1) = pda(1);
    let (adp, b2) = pda(2);
    let (vault, b3) = pda(3);
    let (pfl, b4) = pda(4);
    let (ctx, b5) = pda(5);
    let (receipt, b6) = pda(6);
    let (depositor, b7) = pda(7);
    let (orac, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adapter_prog);
    let (auth, auth_bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv_prog);
    let fee_tok = create_tok_acc(&mut e.svm, &e.mint, &auth, 0);
    let dep_tok = create_tok_acc(&mut e.svm, &e.mint, &depositor, 500 * POS_SCALE);
    let market_id = read_u64(&e.svm, &e.dex, DEX_NEXT_MARKET_ID);
    let admin = e.admin.pubkey();
    let payer = e.payer.pubkey();
    let mut data = vec![b1, b2, b3, b4, b5, b6, b7, 0];
    for size in [MKT_SIZE, ADP_SIZE, PV_SIZE, PFL_SIZE, ORACLE_AMM_SIZE, PV_REC_SIZE] {
        data.extend_from_slice(&e.svm.minimum_balance_for_rent_exemption(size).to_le_bytes());
    }
    data.extend_from_slice(&ix_create_market(e.prog_id, e.dex, mkt, e.mint, orac, payer,
        100 * POS_SCALE, 10, 2667, 1000, 500, 50, 30, 75, 10_000 * POS_SCALE).data);
    data.extend_from_slice(&adapter_init_data(orac_bump, feed_id));
    data.extend_from_slice(&ix_init_pv_vault(pv_prog, vault, payer, e.dex, pfl, auth, fee_tok, e.prog_id, amm_prog,
        auth_bump, 0, 0, POS_SCALE, &[market_id]).data);
    data.extend_from_slice(&ix_deposit_pv(pv_prog, vault, receipt, depositor, dep_tok, e.dex, pfl, e.mint, e.dex_vault,
        TOKEN_PROGRAM_ID, e.prog_id, 500 * POS_SCALE).data);
    data.extend_from_slice(&ix_init_oracle_amm(amm_prog, ctx, pfl, e.prog_id, feed, mkt, adp,
        0, 1, market_id, 15, 3, 18, 10, 20_000, 100 * POS_SCALE, 50 * POS_SCALE, 15_000, 60, 500, Some(feed_id)).data);
    data.extend_from_slice(&ix_set_pv_matcher(pv_prog, vault, payer, pfl, auth, e.prog_id, Some(ctx), None).data);
    assert_eq!(data.len(), 419, "stand-in data layout");
    let w = |a: Address| AccountMeta::new(a, false);
    let r = |a: Address| AccountMeta::new_readonly(a, false);
    let accounts = vec![
        AccountMeta::new(payer, true), r(SYSTEM_PROGRAM_ID), r(e.prog_id), r(adapter_prog), r(pv_prog), r(amm_prog),
        r(TOKEN_PROGRAM_ID), w(e.dex), r(e.mint), w(e.dex_vault), r(feed), r(admin), w(mkt), r(orac), w(adp), w(vault),
        w(pfl), r(auth), r(fee_tok), w(ctx), w(receipt), r(depositor), w(dep_tok),
    ];
    let ix = Instruction { program_id: standin, accounts, data };
    let before = token_balances(&e, &ix);
    assert_eq!(before.len(), 3, "{label}: expected the escrow, the DEX vault and the vault fee account");
    let m = send_measured(&mut e, label, &[ix.clone()], &[], use_v0);
    let after = token_balances(&e, &ix);

    assert_eq!(m.wire, if use_v0 { STANDIN_V0_WIRE } else { STANDIN_LEGACY_WIRE }, "{label}: wire bytes");
    if use_v0 {
        assert!(m.wire <= PACKET_BYTES, "{label}: v0 transaction exceeds the packet");
    } else {
        assert!(m.wire > PACKET_BYTES, "{label}: legacy form unexpectedly fits");
    }
    assert_eq!(m.keys, STANDIN_ACCOUNTS, "{label}: account count");
    assert_eq!(m.signatures, 1, "{label}: signatures");
    assert!(m.cu.abs_diff(STANDIN_CU) <= CU_TOLERANCE, "{label}: {} CU outside {STANDIN_CU} ± {CU_TOLERANCE}", m.cu);
    assert_eq!(m.depth, STANDIN_DEPTH, "{label}: invocation depth");

    // Conservation: the escrow decrease equals the DEX vault increase, exactly the migrated amount, and no
    // other token account changed.
    let escrow_out = before[&dep_tok] - after[&dep_tok];
    let dex_in = after[&e.dex_vault] - before[&e.dex_vault];
    assert_eq!(escrow_out, MIGRATED_QUOTE, "{label}: escrow decrease");
    assert_eq!(dex_in, escrow_out, "{label}: DEX vault increase differs from escrow decrease");
    for (k, v) in &before {
        if *k != dep_tok && *k != e.dex_vault {
            assert_eq!(after[k], *v, "{label}: token account {k} changed");
        }
    }
    assert_eq!(before.values().sum::<u64>(), after.values().sum::<u64>(), "{label}: token total changed");
    assert_ne!(read_u64(&e.svm, &vault, PV_MAGIC), 0, "{label}: vault not initialized");
}

#[test]
fn perpup_single_tx_migration_sizing() {
    run_upstream_variant("upstream-preallocated", true, false);
    run_upstream_variant("upstream-preallocated", true, true);
    run_upstream_variant("upstream-create-in-tx", false, false);
    run_upstream_variant("upstream-create-in-tx", false, true);
    run_standin_variant("standin-pda", false);
    run_standin_variant("standin-pda", true);
}
