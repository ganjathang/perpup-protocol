// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The depositor's requests and the fees of a running pool.

const ERR_DESTINATION: u32 = 1428;
const ERR_TREASURY: u32 = 1455;

impl World {
    /// Tom has opened and closed one position: its fees wait in the market.
    fn with_fees_waiting() -> (Self, Pool) {
        let (mut world, p) = Self::graduated();
        world.trader("tom", 1_000 * USDC);
        world.priced_round(&p);
        world.trade(&p, "tom", true, false, world.capacity(&p) / 2);
        world.priced_round(&p);
        world.trade(&p, "tom", false, true, world.capacity(&p) / 2);
        world.refresh(&p, p.portfolio);
        assert!(world.u(p.market, mkt::REWARD) > 0);
        (world, p)
    }
    /// A request of alice with a round that can price it.
    fn priced(&mut self, p: &Pool, request: Address) {
        self.priced_round(p);
        self.refresh(p, p.portfolio);
        assert!(self.exists(request));
    }
}

fn money_of(p: &Pool, user: &str) -> [Address; 5] { [quote_of(user), vault(), p.deposit_escrow, p.release_escrow, p.fee_escrow] }

#[test]
fn asking_for_a_deposit_or_a_redemption() {
    let (mut world, p) = World::graduated();
    world.share_account("alice", world.share_mint(&p));
    let alice = quote_of("alice");
    let join = world.ix_request_deposit(&p, &deposit("alice", 10 * USDC));
    world.under_freeze("RequestDeposit", &[join], &[&wallet("alice")], alice, [Works, Works, TOKEN_FROZEN], &money_of(&p, "alice"));
    // A redemption moves shares only.
    let shares = world.shares(&p, "alice");
    let leave = world.ix_request_redeem(&p, &redemption("alice", world.held(&p, "alice")));
    world.under_freeze("RequestRedeem", &[leave], &[&wallet("alice")], alice, [Works, Works, Works], &[shares, p.share_escrow]);
}

#[test]
fn the_fee_settlement_and_the_treasurys_claim() {
    let (mut world, p) = World::with_fees_waiting();
    let moved = money_of(&p, "alice");
    let settle = world.ix_settle_fees(&p);
    world.under_freeze("SettleFees", std::slice::from_ref(&settle), &[], quote_of("alice"), [TOKEN_FROZEN, Works, Works], &moved);
    world.must(&[settle], &[]);
    let claim = world.ix_claim_fees(&p);
    let refused = Refused("Wrapper", ERR_TREASURY);
    world.under_freeze("ClaimFees", std::slice::from_ref(&claim), &[], quote_of("alice"), [Works, refused, Works], &[treasury(), p.fee_escrow]);
    let due = world.u(p.key, pol::HELD);
    let second = world.second_account("a second account of the treasury", key(ids::TREASURY_OWNER));
    world.freeze(treasury());
    world.must(&[redirected(&claim, treasury(), second)], &[]);
    assert_eq!((world.tokens(second), world.u(p.key, pol::HELD)), (due, 0));
}

#[test]
fn executing_and_cancelling_while_no_fee_waits() {
    let (mut world, p) = World::graduated();
    let moved = money_of(&p, "alice");
    let alice = quote_of("alice");
    let join = world.requests_deposit(&p, &deposit("alice", 10 * USDC));
    let cancel = world.ix_cancel(&p, at("alice"), join);
    let mut later = world.clone();
    later.pass(200);
    let refused = Refused("Wrapper", ERR_DESTINATION);
    later.under_freeze("CancelLpRequest of a deposit", std::slice::from_ref(&cancel), &[&wallet("alice")], alice, [Works, Works, refused], &moved);
    let second = later.second_account("alice's second quote account", at("alice"));
    later.freeze(alice);
    later.must(&[redirected(&cancel, alice, second)], &[&wallet("alice")]);
    assert_eq!(later.tokens(second), 10 * USDC);
    world.priced(&p, join);
    // The third column is an account the execution does not name; what a frozen recorded account does is in
    // `what_a_frozen_account_cannot_take_stays_owed`.
    let execute = world.ix_execute(&p, join);
    let other = world.second_account("an unused account", at("alice"));
    world.under_freeze("ExecuteLpRequest of a deposit", std::slice::from_ref(&execute), &[], other, [TOKEN_FROZEN, Works, Works], &moved);

    // A request that goes back for its minimum needs nothing from the vault.
    let (mut world, p) = World::graduated();
    let q = Deposit { min_out: u64::MAX, ..deposit("alice", 10 * USDC) };
    let back = world.requests_deposit(&p, &q);
    world.priced(&p, back);
    let execute = world.ix_execute_by(&p, "alice", back);
    let other = world.second_account("an unused account", at("alice"));
    world.under_freeze("ExecuteLpRequest that returns a deposit", &[execute], &[&wallet("alice")], other, [Works, Works, Works], &moved);

    let (mut world, p) = World::graduated();
    let leave = world.requests_redemption(&p, &redemption("alice", world.held(&p, "alice") / 2));
    let shares = world.shares(&p, "alice");
    let cancel = world.ix_cancel(&p, at("alice"), leave);
    let mut later = world.clone();
    later.pass(200);
    later.under_freeze("CancelLpRequest of a redemption", &[cancel], &[&wallet("alice")], alice, [Works, Works, Works], &[shares, p.share_escrow]);
    world.priced(&p, leave);
    let execute = world.ix_execute(&p, leave);
    let other = world.second_account("an unused account", at("alice"));
    world.under_freeze("ExecuteLpRequest of a redemption", &[execute], &[], other, [TOKEN_FROZEN, Works, Works], &money_of(&p, "alice"));
}

#[test]
fn with_fees_waiting_a_frozen_vault_stops_the_executions() {
    for (what, joins) in [("a deposit", true), ("a redemption", false)] {
        let (mut world, p) = World::with_fees_waiting();
        let request = if joins {
            world.requests_deposit(&p, &deposit("alice", 10 * USDC))
        } else {
            world.requests_redemption(&p, &redemption("alice", world.held(&p, "alice") / 2))
        };
        world.priced(&p, request);
        let execute = world.ix_execute(&p, request);
        let other = world.second_account("an unused account", at("alice"));
        world.under_freeze(&format!("ExecuteLpRequest of {what}"), &[execute], &[], other, [TOKEN_FROZEN, Works, Works], &money_of(&p, "alice"));
    }
}

#[test]
fn what_a_frozen_account_cannot_take_stays_owed() {
    for joins in [true, false] {
        let (mut world, p) = World::graduated();
        let alice = quote_of("alice");
        let request = if joins {
            world.requests_deposit(&p, &Deposit { min_out: u64::MAX, ..deposit("alice", 10 * USDC) })
        } else {
            world.requests_redemption(&p, &redemption("alice", world.held(&p, "alice") / 2))
        };
        world.priced(&p, request);
        let mut control = world.clone();
        control.executes(&p, request);
        let due = control.tokens(alice) - world.tokens(alice);
        world.freeze(alice);
        let (cash, capital) = (world.tokens(alice), world.capital(&p));
        world.executes(&p, request);
        assert!(due > 0);
        assert_eq!((world.tokens(alice), world.tokens(p.deposit_escrow), world.u(p.key, pol::OWED_QUOTE)), (cash, due, due));
        assert_eq!(world.capital(&p), control.capital(&p), "the pool is as if it had paid: from {capital}");

        let collect = world.ix_collect_request(&p, "alice", request);
        let vault_frozen = { let mut w = world.clone(); w.thaw(alice); w };
        vault_frozen.under_freeze("CollectRequest", std::slice::from_ref(&collect), &[&wallet("alice")], alice,
            [Works, Works, Refused("Wrapper", ERR_DESTINATION)], &[alice, p.deposit_escrow]);
        // The owner names another account of theirs.
        let second = world.second_account("alice's second quote account", at("alice"));
        world.must(&[redirected(&collect, alice, second)], &[&wallet("alice")]);
        assert_eq!((world.tokens(second), world.u(p.key, pol::OWED_QUOTE)), (due, 0));
    }
}
