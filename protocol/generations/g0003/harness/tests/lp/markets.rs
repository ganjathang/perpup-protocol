// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The accounts of other programs as the LP instructions read them: every form of the market account
// (sections 11.10 and 13.2), and the state of token accounts (section 11.4). `World::market_state`
// tells the forms apart without the program's help.

fn market_cases(s: &mut Suite) {
    let p = pool_a();
    closed_market_cases(s, &p);
    malformed_market_cases(s, &p);
    token_state_cases(s, &p);
}

impl World {
    /// Ordinary shares, a cohort, a pending deposit and a pending redemption of `bob`.
    fn with_everything_open(p: &Pool) -> (Self, [Address; 2]) {
        let mut world = Self::with_free_cohort();
        let requests = [world.deposits(p, &deposit("bob", 9 * USDC)), world.redeems(p, &redemption("bob", 1_000_000))];
        (world, requests)
    }
    /// A resolved market from which the whole reward has been claimed.
    fn emptied(mut self, p: &Pool) -> Self {
        self.end_market(p);
        self.must(&[self.ix_settle_fees(p)], &[]);
        self
    }
    /// Terminal forms 2 and 3 of an emptied market.
    fn closed_forms(&self, p: &Pool) -> [(&'static str, Self); 5] {
        let (close, rent) = (self.ix_close_market(p, opener().pubkey()), self.rent(464));
        // Lamports that arrive in the closing transaction keep the account, its size and its owner.
        let mut marked = self.clone();
        marked.must(&[close.clone(), ix_lamports(p.market, rent)], &[&opener()]);
        assert!(marked.market_state(p) == MarketState::Closed && marked.data(p.market).len() == 464, "Core left its marker in 464 bytes");
        let mut short = marked.clone();
        short.patch(p.market, |a| a.data.truncate(4));
        let mut gone = self.clone();
        gone.must(&[close], &[]);
        let mut funded = gone.clone();
        funded.must(&[ix_lamports(p.market, rent)], &[&opener()]);
        let mut foreign = self.clone();
        foreign.patch(p.market, |a| a.owner = third_party());
        let forms = [("the closed marker in 464 bytes", marked), ("the closed marker in four bytes", short), ("no account", gone), ("a System account with lamports", funded), ("another program's account with the market's bytes", foreign)];
        for (i, (name, world)) in forms.iter().enumerate() {
            assert_eq!(world.market_state(p), if i < 2 { MarketState::Closed } else { MarketState::Foreign }, "{name}");
        }
        forms
    }
    /// Nothing was recorded before the market disappeared.
    fn unrecorded(mut self, p: &Pool) -> Self {
        self.patch(p.key, |a| a.data[pol::BUFFER_RECORDED] = 0);
        self.patch_u64(p.key, pol::BUFFER_RETURNED, 0);
        self
    }
    fn ownerless(mut self, p: &Pool) -> Self {
        self.patch_u64(self.share_mint(p), 36, 0);
        self
    }
}

fn closed_market_cases(s: &mut Suite, p: &Pool) {
    s.group = "MARKET-FORMS";
    let (world, [paid_in, shares_in]) = World::with_everything_open(p);
    let (open, plain) = (world.emptied(p).closed_forms(p), World::graduated().emptied(p).closed_forms(p));
    let bob = wallet("bob");
    for ((form, open), (_, plain)) in open.into_iter().zip(plain) {
        for (when, open, plain) in [("", open.clone(), plain.clone()), (", nothing recorded before", open.unrecorded(p), plain.unrecorded(p))] {
            let name = |what: &str| format!("{what}: {form}{when}");
            let recorded = "A market that is gone returns no buffer; that is recorded once and stops nothing";
            s.settles_fees(&mut open.clone(), p, &name("SettleFees"), recorded);
            s.settlement(&mut open.clone(), p, &name("SettleLocked"), recorded);
            let held = plain.balance_of(p, "bob");
            let mut after = After::new(&plain, p);
            after.resolved_redemption("bob", held);
            let ix = plain.ix_redeem_resolved(p, "bob", held, 0, 0);
            s.leaves(&mut plain.clone(), &name("RedeemResolved"), recorded, &[ix], &[&bob], &after);
            let mut orphan = plain.ownerless(p);
            let mut after = After::new(&orphan, p);
            after.recovered();
            let ix = orphan.ix_recover_orphan(p);
            s.leaves(&mut orphan, &name("RecoverOrphan"), recorded, &[ix], &[], &after);
            for (what, request) in [("a deposit", paid_in), ("a redemption", shares_in)] {
                s.returns(&open, p, request, &name(&format!("ExecuteLpRequest of {what}")));
                s.cancelled(&open, p, &bob, request, None, &name(&format!("CancelLpRequest of {what}")), "A market that is not Active ends the wait at once");
            }
            for (what, ix) in [("RequestDeposit", open.ix_request_deposit(p, &deposit("bob", 5))), ("RequestRedeem", open.ix_request_redeem(p, &Redemption { nonce: 5, ..redemption("bob", 5) })), ("RefreshCapacity", open.ix_refresh_capacity(p))] {
                let signer = if what == "RefreshCapacity" { opener() } else { wallet("bob") };
                s.code(&open, &name(what), ix, &[&signer], 1406, "the market is not Active");
            }
        }
    }
}

/// Core data that is no market. None of it is a transition of the pinned Core.
const MALFORMED: [(&str, fn(&mut Vec<u8>)); 8] = [
    ("464 bytes of zero", |d| d.fill(0)), ("a magic of zero", |d| d[..4].fill(0)), ("another magic", |d| d[0] = b'X'), ("one byte less", |d| d.truncate(463)),
    ("one byte more", |d| d.push(0)), ("the status 3", |d| d[mkt::STATUS] = 3), ("three bytes of the closed marker", |d| *d = b"DAE".to_vec()), ("no data", Vec::clear),
];

fn malformed_market_cases(s: &mut Suite, p: &Pool) {
    s.group = "MARKET-FORMS";
    let (active, [paid_in, shares_in]) = World::with_everything_open(p);
    let mut ended = active.clone();
    ended.end_market(p);
    let mut plain = World::graduated();
    plain.end_market(p);
    let orphan = plain.clone().ownerless(p);
    let bob = wallet("bob");
    for (form, spoil) in MALFORMED {
        let spoiled = |world: &World| {
            let mut world = world.clone();
            world.patch(p.market, |a| spoil(&mut a.data));
            assert_eq!(world.market_state(p), MarketState::Malformed, "{form}");
            world
        };
        let why = "malformed Core data is no closed market";
        for (state, world) in [("resolved", &ended), ("Active", &active)] {
            let world = spoiled(world);
            for (what, ix, signer) in [
                ("SettleFees", world.ix_settle_fees(p), None), ("SettleLocked", world.ix_settle_locked(p), Some(opener())),
                ("ExecuteLpRequest of a deposit", world.ix_execute(p, keeper().pubkey(), paid_in), None), ("ExecuteLpRequest of a redemption", world.ix_execute(p, keeper().pubkey(), shares_in), None),
                ("CancelLpRequest by the owner", world.ix_cancel(p, at("bob"), paid_in, None), Some(wallet("bob"))), ("CancelLpRequest by a stranger", world.ix_cancel(p, stranger().pubkey(), shares_in, None), Some(stranger())),
            ] {
                s.code(&world, &format!("{what}: {form}, once {state}"), ix, &signer.iter().collect::<Vec<_>>(), 1407, why);
            }
        }
        let (world, orphan) = (spoiled(&plain), spoiled(&orphan));
        s.code(&world, &format!("RedeemResolved: {form}"), world.ix_redeem_resolved(p, "bob", 5, 0, 1), &[&bob], 1407, why);
        s.code(&orphan, &format!("RecoverOrphan: {form}"), orphan.ix_recover_orphan(p), &[], 1407, why);
        let world = spoiled(&active);
        s.code(&world, &format!("RequestDeposit: {form}"), world.ix_request_deposit(p, &deposit("bob", 5)), &[&bob], 1406, "only an Active market takes requests");
        s.code(&world, &format!("RequestRedeem: {form}"), world.ix_request_redeem(p, &Redemption { nonce: 5, ..redemption("bob", 5) }), &[&bob], 1406, "only an Active market takes requests");
        s.code(&world, &format!("RefreshCapacity: {form}"), world.ix_refresh_capacity(p), &[&opener()], 1406, "only an Active market gets a new context");
    }
}

impl World {
    fn with_token_state(&self, account: Address, state: u8) -> Self {
        let mut world = self.clone();
        world.patch(account, |a| a.data[108] = state);
        world
    }
}

/// TOKEN-STATE: 1 and 2 are initialised, only 1 is usable. The Token program leaves no account of a
/// mint and an owner in another state, so those are constructed.
fn token_state_cases(s: &mut Suite, p: &Pool) {
    s.group = "TOKEN-STATE";
    let (bob, base) = (wallet("bob"), World::graduated());
    let shares = base.shares(p, "bob");
    let mut idle = base.clone();
    idle.must(&[idle.ix_settle_fees(p)], &[]);
    let mut ended = base.clone();
    ended.end_market(p);
    let held = ended.balance_of(p, "bob");
    for (state, what) in [(0, "not initialised"), (3, "of an unknown state")] {
        let world = idle.with_token_state(p.fee_escrow, state);
        s.code(&world, &format!("a fee escrow {what}, no reward"), world.ix_settle_fees(p), &[], 1445, "F2 asks for an initialised account");
        let world = ended.with_token_state(p.fee_escrow, state);
        s.code(&world, &format!("RedeemResolved, a fee escrow {what}"), world.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1445, "the embedded settlement asks the same");
        let world = ended.with_token_state(shares, state);
        s.code(&world, &format!("RedeemResolved, a share account {what}"), world.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1422, "the shares come from an initialised account");
        for (which, account) in [("quote account", quote_of("bob")), ("share account", shares)] {
            let world = base.with_token_state(account, state);
            s.code(&world, &format!("RequestDeposit, a {which} {what}"), world.ix_request_deposit(p, &deposit("bob", 5)), &[&bob], 1422, "a request names initialised accounts");
            s.code(&world, &format!("RequestRedeem, a {which} {what}"), world.ix_request_redeem(p, &redemption("bob", 5)), &[&bob], 1422, "a request names initialised accounts");
        }
        destination_states(s, p, state, what);
    }
    // A frozen account is initialised. It can be named in a request and cannot be its source.
    let world = base.with_token_state(shares, 2);
    let mut after = After::new(&world, p);
    let q = deposit("bob", 5);
    after.deposit_requested(&q);
    s.leaves(&mut world.clone(), "RequestDeposit, a frozen share account", "Frozen is initialised; the delivery judges it again", &[world.ix_request_deposit(p, &q)], &[&bob], &after);
    s.refused(&world, "RequestRedeem, a frozen share account", world.ix_request_redeem(p, &redemption("bob", 5)), &[&bob], ESCROW_FROZEN, "the transfer out of a frozen account fails");
    let mut world = base.clone();
    world.freeze(quote_of("bob"));
    let mut after = After::new(&world, p);
    after.redemption_requested(&redemption("bob", 5));
    s.leaves(&mut world.clone(), "RequestRedeem, a frozen quote account", "Frozen is initialised; the delivery judges it again", &[world.ix_request_redeem(p, &redemption("bob", 5))], &[&bob], &after);
    s.refused(&world, "RequestDeposit, a frozen quote account", world.ix_request_deposit(p, &q), &[&bob], ESCROW_FROZEN, "the transfer out of a frozen account fails");
    destination_states(s, p, 2, "frozen");
}

/// A destination that is not usable is owed or refused, whatever makes it unusable.
fn destination_states(s: &mut Suite, p: &Pool, state: u8, what: &str) {
    let bob = wallet("bob");
    let mut world = World::graduated();
    world.next_round(p, START);
    let request = world.deposits(p, &deposit("bob", 9 * USDC));
    let old = world.aged(request, RETURN_AFTER_SLOTS).with_token_state(quote_of("bob"), state);
    s.not_cancelled(&old, p, &bob, request, &format!("the owner cancels into an account {what}"), 1428, "the owner names an account that can receive");
    let mut late = world.aged(request, EXPIRY).with_token_state(quote_of("bob"), state);
    s.execution(&mut late, p, request, &format!("an expired deposit, its account {what}"), "What cannot be delivered is owed");
    let ix = late.ix_collect_request(p, at("bob"), request, quote_of("bob"), late.share_mint(p));
    s.code(&late, &format!("a receipt into an account {what}"), ix, &[&bob], 1428, "the owner names an account that can receive");
    let mut settled = World::with_free_cohort();
    settled.settles(p);
    let settled = settled.with_token_state(quote_of("carol"), state);
    s.code(&settled, &format!("a lot into an account {what}"), settled.ix_collect_locked(p, "carol", 0, 7), &[&wallet("carol")], 1428, "the holder names an account that can receive");
}
