// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Core's instructions that anyone sends with their own key. Its other payments, the reward and the market's
// buffer, go to the pool and only the Wrapper can ask for them.

#[test]
fn a_traders_collateral_and_the_two_pots() {
    let (mut world, p) = World::graduated();
    world.trader("tom", 1_000 * USDC);
    let (tom, portfolio) = (quote_of("tom"), portfolio_of("tom"));
    let signer = wallet("tom");
    let pays = |op: u8, goal: Address| core_ix([&[op][..], &USDC.to_le_bytes()].concat(),
        vec![r(dex()), w(goal), rs(at("tom")), w(tom), r(quote()), w(vault()), r(TOKEN)]);
    for (name, ix) in [("DepositCollateral", ix_collateral("tom", portfolio, USDC)), ("DepositInsurance", pays(8, p.market)), ("DepositBuffer", pays(24, p.market))] {
        world.under_freeze(name, &[ix], &[&signer], tom, [TOKEN_FROZEN, Works, TOKEN_FROZEN], &[tom, vault()]);
    }
    let withdraw = core_ix([&[7][..], &USDC.to_le_bytes()].concat(), vec![r(dex()), w(portfolio), rs(at("tom")), w(tom), r(quote()), w(vault()), r(TOKEN)]);
    world.under_freeze("WithdrawCollateral", std::slice::from_ref(&withdraw), &[&signer], tom, [TOKEN_FROZEN, Works, TOKEN_FROZEN], &[tom, vault()]);
    let second = world.second_account("tom's second quote account", at("tom"));
    world.freeze(tom);
    world.must(&[redirected(&withdraw, tom, second)], &[&signer]);
    assert_eq!(world.tokens(second), USDC);
}

/// A trade moves no token: positions open and close with any of the three accounts frozen.
#[test]
fn positions_open_and_close_with_a_frozen_account() {
    for account in [vault(), treasury(), quote_of("tom")] {
        let (mut world, p) = World::graduated();
        world.trader("tom", 1_000 * USDC);
        world.freeze(account);
        world.priced_round(&p);
        let quantity = world.capacity(&p) / 2;
        world.trade(&p, "tom", true, false, quantity);
        assert_eq!(world.position(&p, portfolio_of("tom")).unwrap().raw, quantity);
        world.priced_round(&p);
        world.trade(&p, "tom", false, true, quantity);
        assert!(world.position(&p, portfolio_of("tom")).is_none_or(|l| l.side == 0));
    }
}
