// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A transaction that has to be accepted or refused.

/// The transaction is refused by `program` with `code` and changes nothing but the fee.
#[track_caller]
fn refused(world: &World, ixs: &[Instruction], signers: &[&Keypair], program: &'static str, code: u32) -> Outcome {
    let out = send(&mut world.clone(), signers, ixs);
    assert!(out.matches(&Expect::Code(program, code)), "expected {program} {code}, got {} from {}", out.error, out.program);
    assert!(out.changed.is_empty(), "a refusal changes nothing");
    out
}
#[track_caller]
fn accepted(world: &mut World, ixs: &[Instruction], signers: &[&Keypair]) -> Outcome {
    let out = send(world, signers, ixs);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    out
}

impl World {
    fn word(&self, account: Address, at: usize) -> u64 { u64_at(&self.data(account), at) }
}
