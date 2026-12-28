// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The wallet that is a compiled program (`sources/testing/PerpUpG0004/Testing/Wallet.lean`), test code that
//! `../../../build.sh` compiles beside the other programs.

use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

pub const WALLET: Address = Address::new_from_array([0x5B; 32]);
/// The most bytes of a serialized transaction.
pub const PACKET: usize = 1_232;

/// The address of `authority`'s wallet and the bump of its seeds.
pub fn vault(authority: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"vault", authority.as_ref()], &WALLET)
}

/// `inner`, which names the wallet's address as a signer, as the wallet sends it for `authority`.
pub fn wrap(authority: Address, inner: Instruction) -> Instruction {
    let (own, bump) = vault(&authority);
    let place = inner.accounts.iter().position(|m| m.pubkey == own).expect("the wallet is one of the accounts");
    let mut accounts =
        vec![AccountMeta::new_readonly(authority, true), AccountMeta::new_readonly(inner.program_id, false)];
    accounts.extend(inner.accounts.into_iter().map(|m| AccountMeta { is_signer: m.is_signer && m.pubkey != own, ..m }));
    Instruction { program_id: WALLET, accounts, data: [&[bump, place as u8][..], &inner.data].concat() }
}
