// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Local LiteSVM only. Run in the GraduateTest.rs runner with the exact five ELF inputs.
// Add the existing locked solana-address-lookup-table-interface and wincode packages
// as direct harness dependencies for canonical table and versioned packet serialization.
use super::*;
use sha2::{Digest, Sha256};
use solana_address_lookup_table_interface::{
    program as lookup_program,
    state::{AddressLookupTable, LookupTableMeta},
};
use solana_message::{AddressLookupTableAccount, VersionedMessage, v0};
use solana_transaction::versioned::VersionedTransaction;
use std::borrow::Cow;

const ED25519: Address = Address::from_str_const("Ed25519SigVerify111111111111111111111111111");
const IX_SYSVAR: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const COMPUTE: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const TABLE: Address = Address::new_from_array([0x61; 32]);
const LOT: i8 = -9;
const ROUND_TIME: u64 = NOW - 2;
const ROUND_SLOT: u64 = 300_001_000;
const GENESIS: Address = Address::from_str_const("EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG");
const CONFIDENCES: [u64; 2] = [1_000, 2_000];
const LOW: u64 = PRICE + 200;
const HIGH: u64 = PRICE + 400;
const POOLS: [Address; 2] = [
    Address::new_from_array([0x5f; 32]),
    Address::new_from_array([0x60; 32]),
];
const DEPTHS: [u64; 2] = [8_000_000_011, 9_000_000_019];

fn observed(ix: usize, payer: Address) -> (Address, Vec<Instruction>) {
    let peer = 1 - ix;
    let venue = (ix as u16 + 1).to_le_bytes();
    let peer_venue = (peer as u16 + 1).to_le_bytes();
    let record_seed = [b'e', b'v', venue[0], venue[1]];
    let (record, _) =
        Address::find_program_address(&[&record_seed, MINT.as_ref(), POOLS[ix].as_ref()], &FEED);
    let mut observation = vec![0; 256];
    observation[..16].copy_from_slice(b"PERPUP_FEED_OBS2");
    for (offset, value) in [
        (16, GENESIS),
        (48, FEED),
        (80, MINT),
        (112, POOLS[ix]),
        (144, POOLS[peer]),
    ] {
        put_key(&mut observation, offset, value);
    }
    observation[176..178].copy_from_slice(&venue);
    observation[178..180].copy_from_slice(&peer_venue);
    observation[180..184].copy_from_slice(&[9, 6, LOT as u8, 0]);
    for (offset, value) in [
        (184, [LOW, HIGH][ix]),
        (192, CONFIDENCES[ix]),
        (200, DEPTHS[ix]),
        (208, ROUND_SLOT),
        (216, ROUND_TIME),
        (224, SLOT - ix as u64),
    ] {
        put_u64(&mut observation, offset, value);
    }
    // Same deterministic synthetic publisher as the standalone FEED fixture.
    let seed: [u8; 32] = Sha256::digest(b"perpup g0001 test fixture: publisher").into();
    let publisher = Keypair::new_from_array(seed);
    let mut proof = vec![1u8, 0];
    for field in [48u16, u16::MAX, 16, u16::MAX, 112, 256, u16::MAX] {
        proof.extend_from_slice(&field.to_le_bytes());
    }
    proof.extend_from_slice(publisher.pubkey().as_ref());
    proof.extend_from_slice(publisher.sign_message(&observation).as_ref());
    proof.extend_from_slice(&observation);
    let verify = Instruction {
        program_id: ED25519,
        accounts: vec![],
        data: proof,
    };
    let observe = Instruction {
        program_id: FEED,
        data: vec![0],
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(record, false),
            AccountMeta::new_readonly(IX_SYSVAR, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };
    (record, vec![verify, observe])
}

fn compute_limit(limit: u32) -> Instruction {
    let mut data = vec![2];
    data.extend_from_slice(&limit.to_le_bytes());
    Instruction {
        program_id: COMPUTE,
        accounts: vec![],
        data,
    }
}

fn table(f: &mut Fixture, instructions: &[Instruction]) -> AddressLookupTableAccount {
    let mut addresses: Vec<_> = instructions
        .iter()
        .flat_map(|ix| ix.accounts.iter())
        .filter(|meta| !meta.is_signer)
        .map(|meta| meta.pubkey)
        .collect();
    addresses.sort_unstable();
    addresses.dedup();
    let data = AddressLookupTable {
        meta: LookupTableMeta::default(),
        addresses: Cow::Borrowed(&addresses),
    }
    .serialize_for_tests()
    .unwrap();
    put(&mut f.svm, TABLE, lookup_program::id(), data);
    AddressLookupTableAccount {
        key: TABLE,
        addresses,
    }
}

fn signed_v0(
    svm: &mut LiteSVM,
    payer: &Keypair,
    instructions: &[Instruction],
    table: &AddressLookupTableAccount,
) -> VersionedTransaction {
    svm.expire_blockhash();
    let message = v0::Message::try_compile(
        &payer.pubkey(),
        instructions,
        std::slice::from_ref(table),
        svm.latest_blockhash(),
    )
    .unwrap();
    assert_eq!(message.address_table_lookups.len(), 1);
    let lookup = &message.address_table_lookups[0];
    assert_eq!(lookup.account_key, TABLE);
    assert!(!lookup.writable_indexes.is_empty());
    assert!(!lookup.readonly_indexes.is_empty());
    VersionedTransaction::try_new(VersionedMessage::V0(message), &[payer]).unwrap()
}

#[test]
fn g0001_graduate_uses_newly_aggregated_feed_in_same_v0_packet() {
    // All keys, programs, balances, signatures and transactions here are local synthetic test inputs.
    let payer = Keypair::new_from_array([0x51; 32]);
    let mut f = Fixture::build(LiteSVM::new().with_sigverify(true), payer.pubkey(), false);
    let feed_elf = std::fs::read(std::env::var("PERPUP_GRADUATE_FEED_ELF").unwrap()).unwrap();
    f.svm.add_program(FEED, &feed_elf).unwrap();
    let (feed, _) = Address::find_program_address(&[b"mfed", MINT.as_ref(), &[LOT as u8]], &FEED);
    assert_eq!(f.svm.get_account(&feed), None);

    let (a, a_instructions) = observed(0, payer.pubkey());
    let (b, b_instructions) = observed(1, payer.pubkey());
    let mut observations = a_instructions;
    observations.extend(b_instructions);
    let observe_result = send_ixs_try(&mut f.svm, &observations, &payer, &[&payer]).unwrap();
    assert!(observe_result > 0);
    for record in [a, b] {
        let saved = f.svm.get_account(&record).unwrap();
        assert_eq!(saved.owner, FEED);
        assert_eq!(&saved.data[..8], b"PUEVID03");
        assert_eq!(u64_at(&saved.data, 144), ROUND_TIME);
    }
    assert_eq!(f.svm.get_account(&feed), None);

    let aggregate = Instruction {
        program_id: FEED,
        data: vec![1],
        accounts: vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(feed, false),
            AccountMeta::new_readonly(a, false),
            AccountMeta::new_readonly(b, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    };
    let mut graduate = f.instruction();
    graduate.accounts[18].pubkey = feed;
    let instructions = [compute_limit(500_000), aggregate, graduate];
    let lookup = table(&mut f, &instructions);

    // Advance the clock only in a separate bank. Stale records must not create the feed or graduate the market.
    let mut stale = f.svm.clone();
    let mut clock: Clock = stale.get_sysvar();
    clock.slot = SLOT + 151;
    stale.set_sysvar(&clock);
    let tx = signed_v0(&mut stale, &payer, &instructions, &lookup);
    let failure = stale.send_transaction(tx).unwrap_err();
    assert!(format!("{:?}", failure.err).contains("InstructionError(1, Custom(1010))"));
    assert_eq!(stale.get_account(&feed), None);
    assert_eq!(stale.get_account(&f.market), None);

    // An underfunded curve fails after Aggregate. Its transaction must roll back the feed creation too.
    let mut underfunded = f.svm.clone();
    let mut escrow = underfunded.get_account(&f.escrow).unwrap();
    put_u64(&mut escrow.data, 64, TARGET - 1);
    underfunded.set_account(f.escrow, escrow).unwrap();
    let tx = signed_v0(&mut underfunded, &payer, &instructions, &lookup);
    let failure = underfunded.send_transaction(tx).unwrap_err();
    assert!(format!("{:?}", failure.err).contains("InstructionError(2, Custom(904))"));
    assert_eq!(underfunded.get_account(&feed), None);
    assert_eq!(underfunded.get_account(&f.market), None);
    assert_eq!(
        u64_at(&underfunded.get_account(&f.fee).unwrap().data, 64),
        BUFFER + 17
    );

    let tx = signed_v0(&mut f.svm, &payer, &instructions, &lookup);
    let bytes = wincode::serialize(&tx).unwrap().len();
    assert!(bytes <= 1232, "atomic transaction is {bytes} bytes");
    let result = f.svm.send_transaction(tx).unwrap();
    assert!(result.compute_units_consumed <= 500_000);
    let invoke_height = result
        .inner_instructions
        .iter()
        .flatten()
        .map(|inner| inner.stack_height)
        .max()
        .unwrap();
    assert_eq!(invoke_height, 3);
    let market_feed = f.svm.get_account(&feed).unwrap();
    assert_eq!(market_feed.owner, FEED);
    let price = (LOW + HIGH) / 2;
    assert_eq!(u64_at(&market_feed.data, 73), price);
    let confidence = CONFIDENCES[0].max(CONFIDENCES[1]) + (HIGH - LOW).div_ceil(2);
    assert_eq!(u64_at(&market_feed.data, 81), confidence);
    assert_eq!(u64_at(&market_feed.data, 93), ROUND_TIME);
    assert_eq!(u64_at(&market_feed.data, 101), 0);
    assert_eq!(u64_at(&market_feed.data, 125), SLOT);
    assert_eq!(u64_at(&market_feed.data, 208), SLOT - 1);
    let curve = f.data(f.curve);
    assert_eq!(curve[8], 2);
    assert_eq!(curve[14], LOT as u8);
    assert_eq!(&curve[320..352], feed.as_ref());
    assert_eq!(u64_at(&curve, 360), price);
    assert_eq!(u64_at(&curve, 368), DEPTHS.iter().sum::<u64>());
    let market = f.data(f.market);
    let matcher = f.data(f.matcher);
    assert_eq!(u64_at(&market, 80), price);
    assert_eq!(u64_at(&curve, 352), u64_at(&market, 8));
    assert_eq!(u64_at(&market, 8), u64_at(&matcher, 176)); // AmmOff.allowedMarkets[0]
    assert_eq!(u64_at(&f.data(f.portfolio), 88), TARGET + DONATION);
    println!(
        "Aggregate→Graduate v0 packet: {bytes} bytes, {} CUs, invoke height {invoke_height}",
        result.compute_units_consumed
    );
}
