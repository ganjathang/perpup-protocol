// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The pool: the least shares of a deposit and the least payment of a redemption. A request is executed by anyone, so a
// minimum that is not met returns what was given in place of an error. A redemption out of an ended market is the
// holder's own instruction and is refused.

const ERR_MIN_OUT: u32 = 1430;

/// What a pool and one holder have in money and shares.
#[derive(Debug, PartialEq)]
struct Balances { cash: u64, shares: u64, capital: u64, total: u64, buffer: u64, vault: u64, fees: u64, escrows: [u64; 2], pending: [u64; 2] }

fn balances(world: &World, p: &Pool, user: &str) -> Balances {
    Balances {
        cash: world.tokens(quote_of(user)), shares: world.held(p, user), capital: world.capital(p), total: world.total(p),
        buffer: world.u(p.market, mkt::BUFFER), vault: world.tokens(vault()), fees: world.tokens(p.fee_escrow),
        escrows: [world.tokens(p.deposit_escrow), world.tokens(p.share_escrow)],
        pending: [world.u(p.key, pol::PENDING_DEPOSIT), world.u(p.key, pol::PENDING_REDEEM)],
    }
}

#[test]
fn the_least_shares_of_a_deposit() {
    let (world, p) = World::graduated();
    let before = balances(&world, &p, "alice");
    let amount = 100 * USDC;
    // Flat: no unpaid gain, so a share costs capital and buffer by the shares.
    let base = before.capital + before.buffer;
    let minted = floor_of(amount, before.total, base);
    assert!(u128::from(amount) * u128::from(before.total) % u128::from(base) != 0, "the rounding shows");
    let cost = ceil_of(minted, base, before.total);
    for (min_out, met) in [(minted, true), (minted + 1, false)] {
        let mut world = world.clone();
        let request = world.requests_deposit(&p, &Deposit { min_out, ..deposit("alice", amount) });
        world.priced_round(&p);
        world.executes(&p, request);
        let expected = if met {
            Balances { cash: before.cash - cost, shares: before.shares + minted, capital: before.capital + cost, total: before.total + minted,
                vault: before.vault + cost, ..before }
        } else {
            Balances { ..before }
        };
        assert_eq!(balances(&world, &p, "alice"), expected, "minimum {min_out}");
        assert!(!world.exists(request));
    }
}

#[test]
fn the_least_payment_of_a_redemption() {
    let (world, p) = World::graduated();
    let before = balances(&world, &p, "alice");
    let shares = before.shares / 3;
    // Flat: the shares' part of the capital less the exit fee; the fee and the buffer stay.
    let gross = floor_of(shares, before.capital, before.total);
    let pay = gross - (gross * 20).div_ceil(10_000);
    assert!(u128::from(shares) * u128::from(before.capital) % u128::from(before.total) != 0, "the rounding shows");
    for (min_out, met) in [(pay, true), (pay + 1, false)] {
        let mut world = world.clone();
        let request = world.requests_redemption(&p, &Redemption { min_out, flags: 0, ..redemption("alice", shares) });
        world.priced_round(&p);
        world.executes(&p, request);
        let expected = if met {
            Balances { cash: before.cash + pay, shares: before.shares - shares, capital: before.capital - pay, total: before.total - shares,
                vault: before.vault - pay, ..before }
        } else {
            Balances { ..before }
        };
        assert_eq!(balances(&world, &p, "alice"), expected, "minimum {min_out}");
        assert!(!world.exists(request));
    }
}

#[test]
fn the_least_payment_of_a_redemption_after_the_end() {
    let (mut world, p) = World::graduated();
    let before = balances(&world, &p, "alice");
    let shares = before.shares / 3;
    world.wind_down(&p);
    world.resolve(&p, &[]);
    // The buffer goes to the holders when the market ends.
    let pay = floor_of(shares, before.capital + before.buffer, before.total);
    let ix = signing(&world.ix_redeem_resolved(&p, "alice", shares), 9, pay);
    let alice = wallet("alice");
    world.refused_untouched("one atom more", &[compute_limit(1_400_000), signing(&ix, 9, pay + 1)], &[&alice], Expect::Code("Wrapper", ERR_MIN_OUT));
    let held = (world.tokens(quote_of("alice")), world.held(&p, "alice"), world.total(&p));
    world.takes("exactly the payment", &[compute_limit(1_400_000), ix], &[&alice]);
    assert_eq!((world.tokens(quote_of("alice")) - held.0, held.1 - world.held(&p, "alice"), held.2 - world.total(&p)), (pay, shares, shares));
}
