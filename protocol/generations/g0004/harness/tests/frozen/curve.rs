// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Curve's trades, sweep and recovery, and the two steps of a graduation.

const CURVE_ERR_TREASURY: u32 = 1164;
const CURVE_ERR_USER_TOKEN: u32 = 1175;

impl World {
    /// Mint A's curve is open and alice has bought.
    fn selling() -> Self {
        let mut world = Self::with_head(&[]);
        world.bound(&site_a());
        world
    }
    fn coins(&self, user: &str) -> u64 { self.tokens(shares_of(user, self.curve(&site_a()).key(crv::SHARES))) }
}

fn escrows() -> [Address; 2] { [site_a().escrow(), site_a().fee_escrow()] }

#[test]
fn buying_and_selling_on_the_curve() {
    let mut world = World::selling();
    let [reserve, fees] = escrows();
    world.share_account("bob", world.curve(&site_a()).key(crv::SHARES));
    let buy = ix_buy(&world, &site_a(), "bob", 5_000_003);
    let bob = quote_of("bob");
    world.under_freeze("BuyV1", &[buy], &[&wallet("bob")], bob, [Works, Works, TOKEN_FROZEN], &[bob, reserve, fees]);

    let alice = quote_of("alice");
    let sell = ix_sell(&world, &site_a(), "alice", world.coins("alice") / 2, false);
    let refused = Refused("Curve", CURVE_ERR_USER_TOKEN);
    world.under_freeze("SellV1", std::slice::from_ref(&sell), &[&wallet("alice")], alice, [Works, Works, refused], &[alice, reserve, fees]);

    // The seller names where the proceeds go: any account of the collateral that can receive.
    let second = world.second_account("alice's second quote account", at("alice"));
    let mut control = world.clone();
    control.must(std::slice::from_ref(&sell), &[&wallet("alice")]);
    let proceeds = control.tokens(alice) - world.tokens(alice);
    world.freeze(alice);
    world.must(&[redirected(&sell, alice, second)], &[&wallet("alice")]);
    assert_eq!(world.tokens(second), proceeds);
}

#[test]
fn the_sweep_and_the_recovery_reset() {
    let mut world = World::selling();
    let [reserve, fees] = escrows();
    let holder = quote_of("alice");
    world.must(&[ix_token_transfer("bob", quote_of("bob"), reserve, 7)], &[&wallet("bob")]);
    let refused = Refused("Curve", CURVE_ERR_TREASURY);
    world.under_freeze("SweepV1", &[ix_sweep(&site_a())], &[], holder, [Works, refused, Works], &[treasury(), reserve, fees]);

    // All shares are burned outside the Curve: the reserve moves to the fee escrow.
    let mint = world.curve(&site_a()).key(crv::SHARES);
    let burn = ix_token_burn("alice", mint, world.coins("alice"));
    world.must(&[burn], &[&wallet("alice")]);
    let recovery = ix_recovery(&world, &site_a());
    world.under_freeze("RecoveryResetV1", &[recovery], &[], holder, [Works, Works, Works], &[reserve, fees]);
}

#[test]
fn a_full_curve_does_not_graduate_into_a_frozen_vault() {
    let world = World::reserved();
    let [reserve, fees] = escrows();
    let g = world.graduation();
    let holder = quote_of("alice");
    world.under_freeze("Graduate and FinalizeHandover", &g.ixs(), &[], holder, [TOKEN_FROZEN, Works, Works], &[vault(), reserve, fees]);

    // The money stays on the curve: ten minutes later anyone reopens it, and a holder sells as without the freeze.
    let mut frozen = world.clone();
    frozen.freeze(vault());
    frozen.pass(600);
    frozen.must(&[ix_reopen(&site_a())], &[]);
    let sell = ix_sell(&frozen, &site_a(), "alice", frozen.coins("alice"), false);
    let mut thawed = frozen.clone();
    thawed.thaw(vault());
    for world in [&mut frozen, &mut thawed] { world.must(std::slice::from_ref(&sell), &[&wallet("alice")]); }
    assert!(frozen.tokens(holder) > world.tokens(holder));
    assert_eq!(frozen.balances(&[holder, reserve, fees]), thawed.balances(&[holder, reserve, fees]));
}

/// After the graduation the sweep also closes the curve's escrows and returns their rent to who paid it. With the
/// treasury's account frozen that waits, unless the sender names another account of the treasury.
#[test]
fn a_frozen_treasury_account_holds_back_the_escrows_rent_until_another_account_is_named() {
    let (mut world, _) = World::graduated();
    let [reserve, fees] = escrows();
    let holder = quote_of("alice");
    let sweep = ix_sweep(&site_a());
    let refused = Refused("Curve", CURVE_ERR_TREASURY);
    world.under_freeze("SweepV1 after graduation", std::slice::from_ref(&sweep), &[], holder, [Works, refused, Works], &[treasury(), reserve, fees]);

    let payer = opener().pubkey();
    let (due, rent) = (world.tokens(reserve) + world.tokens(fees), world.lamports(reserve) + world.lamports(fees));
    assert!(due > 0 && rent > 0);
    // Anyone can create an account for the treasury's owner.
    let second = world.second_account("a second account of the treasury", key(ids::TREASURY_OWNER));
    world.freeze(treasury());
    let before = world.lamports(payer);
    world.must(&[redirected(&sweep, treasury(), second)], &[]);
    assert_eq!((world.tokens(second), world.lamports(payer) - before), (due, rent));
    assert!(!world.exists(reserve) && !world.exists(fees));
}
