// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The smallest matcher that Core's Op 23 accepts, so that the call can be checked without a matcher of ours: it
//! takes each asked quantity at the mark.

use litesvm::LiteSVM;
use solana_address::Address;
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;

pub const MATCHER: Address = Address::new_from_array([0x3B; 32]);
pub const CONTEXT_SIZE: usize = 144;

// Accounts: the context, the maker's portfolio, the instructions sysvar. The request is a head of 16 bytes and 48
// bytes for each market; the answer is "MRET", a status, the request's number and a price and quantity each.
solana_program_runtime::declare_process_instruction!(TestMatcher, 100, |invoke_context| {
    let tc = &invoke_context.transaction_context;
    let ic = tc.get_current_instruction_context()?;
    let request = ic.get_instruction_data().to_vec();
    let mut answer = vec![0; CONTEXT_SIZE];
    answer[..4].copy_from_slice(b"MRET");
    answer[8..16].copy_from_slice(&request[8..16]);
    for market in 0..usize::from(request[1]) {
        let row = &request[16 + 48 * market..][..48];
        answer[16 + 16 * market..][..8].copy_from_slice(&row[24..32]);
        answer[24 + 16 * market..][..8].copy_from_slice(&row[16..24]);
    }
    ic.try_borrow_instruction_account(0)?.set_data_from_slice(&answer)?;
    Ok(())
});

pub fn add(svm: &mut LiteSVM) {
    svm.add_builtin(MATCHER, TestMatcher::register);
}
