// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! A wallet that is a program: its address signs by the program's own seeds, passed on through CPI, and never at the
//! top level. The program is built into the simulator, so nothing is compiled for it.

use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

pub const WALLET: Address = Address::new_from_array([0x5A; 32]);
const SEED: &[u8] = b"vault";

/// The address of the wallet `id` and the bump of its seeds.
pub fn vault(id: u8) -> (Address, u8) {
    Address::find_program_address(&[SEED, &[id]], &WALLET)
}

/// `inner` as the wallet `id` sends it. Accounts: the program to call, then the accounts of `inner`; data: the
/// wallet, its bump and the data of `inner`. Every other signature of `inner` stays one of the transaction.
pub fn wrap(id: u8, inner: Instruction) -> Instruction {
    let (own, bump) = vault(id);
    let mut accounts = vec![AccountMeta::new_readonly(inner.program_id, false)];
    accounts.extend(inner.accounts.into_iter().map(|m| AccountMeta { is_signer: m.is_signer && m.pubkey != own, ..m }));
    Instruction { program_id: WALLET, accounts, data: [&[id, bump][..], &inner.data].concat() }
}

solana_program_runtime::declare_process_instruction!(ProgramWallet, 100, |invoke_context| {
    let (program_id, accounts, data, id, bump) = {
        let tc = &invoke_context.transaction_context;
        let ic = tc.get_current_instruction_context()?;
        let data = ic.get_instruction_data().to_vec();
        let (id, bump) = (data[0], data[1]);
        let own = Address::create_program_address(&[SEED, &[id], &[bump]], &WALLET)
            .map_err(|_| solana_instruction::error::InstructionError::InvalidSeeds)?;
        let program_id = *ic.get_key_of_instruction_account(0)?;
        let mut accounts = vec![];
        for i in 1..ic.get_number_of_instruction_accounts() {
            let pubkey = *ic.get_key_of_instruction_account(i)?;
            accounts.push(AccountMeta {
                pubkey,
                is_signer: pubkey == own || ic.is_instruction_account_signer(i)?,
                is_writable: ic.is_instruction_account_writable(i)?,
            });
        }
        (program_id, accounts, data[2..].to_vec(), id, bump)
    };
    let inner = Instruction { program_id, accounts, data };
    invoke_context.native_invoke_signed(inner, &[&[SEED, &[id], &[bump]]])
});
