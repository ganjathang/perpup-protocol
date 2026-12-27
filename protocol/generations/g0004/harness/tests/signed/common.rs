// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The two ends of a limit.

/// floor(a x b / c) and ceil(a x b / c) without loss.
fn floor_of(a: u64, b: u64, c: u64) -> u64 { u64::try_from(u128::from(a) * u128::from(b) / u128::from(c)).unwrap() }
fn ceil_of(a: u64, b: u64, c: u64) -> u64 { u64::try_from((u128::from(a) * u128::from(b)).div_ceil(u128::from(c))).unwrap() }

/// The instruction with `value` in place of the eight bytes of its data at `at`.
fn signing(ix: &Instruction, at: usize, value: u64) -> Instruction {
    let mut ix = ix.clone();
    put(&mut ix.data, at, &value.to_le_bytes());
    ix
}

impl World {
    /// The transaction is refused with `expect`, and nothing changed but the network fee.
    #[track_caller]
    fn refused_untouched(&self, label: &str, ixs: &[Instruction], signers: &[&Keypair], expect: Expect) {
        let out = send(&mut self.clone(), signers, ixs);
        assert!(out.matches(&expect), "{label}: expected {expect:?}, got accepted={} {} from {}", out.accepted, out.error, out.program);
        assert!(out.changed.is_empty(), "{label}: {:?} changed", out.changed);
    }
    #[track_caller]
    fn takes(&mut self, label: &str, ixs: &[Instruction], signers: &[&Keypair]) {
        let out = send(self, signers, ixs);
        assert!(out.accepted, "{label}: {} from {}", out.error, out.program);
    }
}
