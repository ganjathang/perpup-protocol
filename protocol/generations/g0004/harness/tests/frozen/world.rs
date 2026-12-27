// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One instruction, sent with nothing frozen and then with each of the three accounts frozen.

/// What an instruction does while an account is frozen.
#[derive(Clone, Copy)]
enum Then {
    /// Every balance ends as without the freeze.
    Works,
    Refused(&'static str, u32),
}
use Then::{Refused, Works};
/// The Token program moves nothing out of or into a frozen account.
const TOKEN_FROZEN: Then = Refused("Token", 17);

impl World {
    fn set_state(&mut self, account: Address, state: u8) { self.patch(account, |a| a.data[108] = state); }
    fn freeze(&mut self, account: Address) { self.set_state(account, 2); }
    fn thaw(&mut self, account: Address) { self.set_state(account, 1); }
    fn balances(&self, accounts: &[Address]) -> Vec<u64> { accounts.iter().map(|k| self.tokens(*k)).collect() }

    /// `ixs` with the vault, the treasury's account and `holder` frozen, one at a time, against the run without a
    /// freeze, which has to move at least one of the balances of `moved`.
    #[track_caller]
    fn under_freeze(&self, label: &str, ixs: &[Instruction], signers: &[&Keypair], holder: Address, then: [Then; 3], moved: &[Address]) {
        let mut control = self.clone();
        let out = send(&mut control, signers, ixs);
        assert!(out.accepted, "{label}: {} from {}", out.error, out.program);
        assert_ne!(control.balances(moved), self.balances(moved), "{label}: nothing moves");
        for ((name, account), then) in [("the vault", vault()), ("the treasury", treasury()), ("the holder", holder)].into_iter().zip(then) {
            let mut world = self.clone();
            world.freeze(account);
            let out = send(&mut world, signers, ixs);
            match then {
                Works => {
                    assert!(out.accepted, "{label}, {name} frozen: {} from {}", out.error, out.program);
                    assert_eq!(world.balances(moved), control.balances(moved), "{label}, {name} frozen");
                }
                Refused(program, code) => {
                    assert!(out.matches(&Expect::Code(program, code)), "{label}, {name} frozen: expected {program} {code}, got {} from {}", out.error, out.program);
                    assert_eq!(world.balances(moved), self.balances(moved), "{label}, {name} frozen");
                }
            }
        }
    }
    /// A second quote account of `owner`, empty.
    fn second_account(&mut self, label: &str, owner: Address) -> Address {
        let account = named(label);
        self.seed(account, token_bytes(quote(), owner, 0));
        account
    }
}

/// The instruction with the account at `from` replaced by `to`.
fn redirected(ix: &Instruction, from: Address, to: Address) -> Instruction {
    let mut ix = ix.clone();
    let place = ix.accounts.iter().position(|a| a.pubkey == from).expect("the account is in the instruction");
    ix.accounts[place].pubkey = to;
    ix
}
