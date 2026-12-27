// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Wrapper reads the delegate and the close authority of the holder's share account when a request names it, not
// the native tag.

const ERR_DELEGATED: u32 = 1424;

/// The request is refused for each value of the delegate and the close authority of the account at `at`.
fn refuses_delegated(world: &World, ix: &Instruction, at: usize, account: Address) {
    assert_eq!(ix.accounts[at].pubkey, account);
    for tag in [DELEGATE, CLOSE] {
        for value in SET {
            world.tagged(account, tag, value).refused_untouched(&format!("tag {tag} = {value}"), &[ix.clone()], &[&wallet("alice")], Expect::Code("Wrapper", ERR_DELEGATED));
        }
    }
}

#[test]
fn the_share_account_of_a_deposit_request() {
    let (world, p) = World::graduated();
    let account = world.shares(&p, "alice");
    let ix = world.ix_request_deposit(&p, &deposit("alice", 100 * USDC));
    refuses_delegated(&world, &ix, 6, account);
    for mut world in [world.clone(), world.tagged(account, NATIVE, 1)] {
        world.takes("accepted", &[ix.clone()], &[&wallet("alice")]);
    }
}

#[test]
fn the_share_account_of_a_redemption_request() {
    let (world, p) = World::graduated();
    let account = world.shares(&p, "alice");
    let ix = world.ix_request_redeem(&p, &redemption("alice", world.held(&p, "alice") / 3));
    refuses_delegated(&world, &ix, 5, account);
    for mut world in [world.clone(), world.tagged(account, NATIVE, 1)] {
        world.takes("accepted", &[ix.clone()], &[&wallet("alice")]);
    }
}
