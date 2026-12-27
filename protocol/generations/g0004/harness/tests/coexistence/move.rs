// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A holder moves unlocked pool shares of mint A from the released line's pool into this line's: a redemption there
// and a deposit here, each built by `client/exits.mjs` with the least amount the holder accepts and signed by them.

/// Both pools of mint A, the released one with locked shares and an uncollected receipt.
fn two_pools() -> (old::Released, new::Platform) {
    let (sim, _) = old::graduated();
    let mut platform = new::joined(sim);
    new::graduates_mint_a(&mut platform);
    (old::locks_and_returns(new::sim(&platform)), platform)
}

#[test]
fn a_holder_moves_unlocked_shares_to_the_newer_pool() {
    let (mut released, mut platform) = two_pools();
    let kept = released.kept("alice");
    let paid = released.redeems("alice");
    platform.adopt(released.sim());

    let (least, expected) = platform.quote_shares(paid);
    let (minted, spent) = platform.deposits("alice", paid, least);
    assert_eq!((minted, spent), (expected, paid));
    released.takes_over(platform.sim_of());
    assert_eq!(released.kept("alice"), kept, "the locked shares and the receipt are as they were");
}

#[test]
fn a_deposit_that_fails_leaves_the_usdc_with_the_holder() {
    let (mut released, mut platform) = two_pools();
    let kept = released.kept("alice");
    let before = released.cash("alice");
    let paid = released.redeems("alice");
    platform.adopt(released.sim());

    let (least, _) = platform.quote_shares(paid);
    // One share more than the pool gives for the payment.
    assert_eq!(platform.deposits("alice", paid, least + 1), (0, 0));
    released.takes_over(platform.sim_of());
    assert_eq!(released.cash("alice"), before + paid);
    assert_eq!(released.kept("alice"), kept);
}

/// The released market ends, and what its shares are worth leaves with the key: every step is the one status names.
#[test]
fn a_holder_leaves_a_released_market_after_its_end() {
    let (mut released, _) = two_pools();
    released.ends("alice");
}
