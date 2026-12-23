// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// FEE-CLAIM and FEE-HELD: the treasury's claim (section 11.6), and that no LP depends on it. A pool with
// one claim of every kind is paid out to the last atom: with a frozen treasury, with lifetime totals that
// wrap, and in attribution.rs after a returned buffer that could not be recorded.

impl After {
    /// ClaimFees into `to`.
    fn claimed(&mut self, to: Address) -> u64 {
        let p = self.pool;
        let pay = self.before.u(p.key, pol::HELD).min(self.before.tokens(p.fee_escrow));
        self.moves(p.fee_escrow, to, pay);
        self.pool(pol::HELD, -i128::from(pay));
        self.count(pol::PAID, pay);
        pay
    }
    /// CollectRequest into the accounts named.
    fn collected(&mut self, request: Address, quote_account: Address, share_account: Address) {
        let (d, p) = (self.before.data(request), self.pool);
        let (owed_quote, owed_shares) = (u64_at(&d, req::OWED_QUOTE), u64_at(&d, req::OWED_SHARES));
        self.moves(p.deposit_escrow, quote_account, owed_quote);
        self.moves(p.share_escrow, share_account, owed_shares);
        self.pool(pol::OWED_QUOTE, -i128::from(owed_quote));
        self.pool(pol::OWED_SHARES, -i128::from(owed_shares));
        self.closed(request, "request", key_at(&d, req::USER));
    }
}

impl World {
    /// Ordinary shares of `bob`, two locked lots, and a receipt that owes `bob` quote.
    fn with_every_claim(p: &Pool) -> (Self, Address) {
        let mut world = Self::with_free_cohort();
        let request = world.redeems(p, &Redemption { flags: NO_LOCK, ..redemption("bob", world.balance_of(p, "bob") / 3) });
        let mut world = world.executable(p);
        world.freeze(quote_of("bob"));
        world.executes(p, request);
        world.thaw(quote_of("bob"));
        assert!(world.u(request, req::OWED_QUOTE) > 0, "the payment is owed");
        (world, request)
    }
    /// Tokens of everybody who is paid at the end of a pool.
    fn paid_out(&self) -> [u64; 4] { [quote_of("alice"), quote_of("bob"), quote_of("carol"), treasury()].map(|k| self.tokens(k)) }
}

impl Suite {
    fn claims(&mut self, world: &mut World, p: &Pool, name: &str, proves: &str) -> u64 {
        let mut after = After::new(world, p);
        let pay = after.claimed(treasury());
        let ix = world.ix_claim_fees(p);
        self.leaves(world, name, proves, &[ix], &[], &after);
        pay
    }
    /// The end of a FEE case, on a copy of its world: the treasury claims what it is due (row 73 of section 18).
    fn treasury_leaves(&mut self, world: &World, p: &Pool, name: &str) {
        let (mut world, name) = (world.clone(), format!("{name}: ClaimFees"));
        let (held, before) = (world.u(p.key, pol::HELD), world.tokens(treasury()));
        if held.min(world.tokens(p.fee_escrow)) == 0 { self.code(&world, &name, world.ix_claim_fees(p), &[], 1456, "nothing is due"); return; }
        let paid = self.claims(&mut world, p, &name, "The treasury's part of the case leaves in full");
        let (got, left) = (world.tokens(treasury()) - before, world.u(p.key, pol::HELD));
        let same = world.u(p.key, pol::ACCRUED) == world.u(p.key, pol::PAID);
        self.rows.last_mut().unwrap().check(paid == held && got == held && left == 0 && same, "all that was held is paid, and both lifetime totals are equal");
    }
    /// Every terminal payout of a pool from `with_every_claim` whose market is swept, except the treasury's.
    fn pays_every_lp(&mut self, world: &mut World, p: &Pool, request: Address, name: &str) {
        let bob = wallet("bob");
        let held = world.balance_of(p, "bob");
        self.code(world, &format!("{name}: RedeemResolved before the cohort"), world.ix_redeem_resolved(p, "bob", held, 0, 0), &[&bob], 1415, "the locked cohort is settled first");
        let settled = self.settlement(world, p, &format!("{name}: SettleLocked"), "The cohort is paid");
        let mut lots = 0;
        for (user, lot) in COHORT {
            let mut after = After::new(world, p);
            lots += after.lot_collected(user, 0, lot);
            let ix = world.ix_collect_locked(p, user, 0, lot);
            self.leaves(world, &format!("{name}: CollectLocked by {user}"), "Each lot is paid", &[ix], &[&wallet(user)], &after);
        }
        self.rows.last_mut().unwrap().check(lots == settled && settled > 0, "the lots add up to the payment of the cohort");
        let mut after = After::new(world, p);
        let mint = world.share_mint(p);
        after.collected(request, quote_of("bob"), mint);
        let ix = world.ix_collect_request(p, at("bob"), request, quote_of("bob"), mint);
        self.leaves(world, &format!("{name}: CollectRequest"), "The receipt is paid from its escrow", &[ix], &[&bob], &after);
        let held = world.balance_of(p, "bob");
        let mut after = After::new(world, p);
        after.resolved_redemption("bob", held);
        let ix = world.ix_redeem_resolved(p, "bob", held, 0, 0);
        self.leaves(world, &format!("{name}: RedeemResolved"), "The ordinary shares are paid", &[ix], &[&bob], &after);
        let d = world.data(p.key);
        let open = [pol::LOCKED, pol::UNPAID, pol::PENDING_DEPOSIT, pol::PENDING_REDEEM, pol::OWED_QUOTE, pol::OWED_SHARES].iter().any(|at| u64_at(&d, *at) != 0);
        let left = (world.u(p.portfolio, pfl::CAPITAL), world.u(world.share_mint(p), 36), world.tokens(p.release_escrow));
        self.rows.last_mut().unwrap().check(!open && left == (0, 0, 0), "nothing is owed any more, and pool, supply and release escrow are empty");
    }
}

fn claim_cases(s: &mut Suite) {
    let p = pool_a();
    s.group = "FEE-CLAIM";
    let fresh = World::graduated();
    s.code(&fresh, "before any fee", fresh.ix_claim_fees(&p), &[], 1456, "nothing is due");
    let mut world = World::with_largest_long();
    s.code(&world, "fees that are not settled", world.ix_claim_fees(&p), &[], 1456, "only SettleFees makes an amount due");
    world.must(&[world.ix_settle_fees(&p)], &[]);
    let due = world.clone();
    let paid = s.claims(&mut world, &p, "the treasury's part of a settlement", "Anyone can send the claim; it pays what is held");
    s.rows.last_mut().unwrap().check(paid > 0, "an amount above zero");
    s.code(&world, "claimed again", world.ix_claim_fees(&p), &[], 1456, "nothing is due");
    destination_of_the_treasury(s, &p, &due);
    s.group = "FEE-CLAIM";
    amounts_of_a_claim(s, &p, &due);
    let ix = due.ix_claim_fees(&p);
    let key = p.key;
    let mut faults = prefix(&ix, 0, &[1, 2, 4]);
    faults.push(wrote(1455, "a treasury account of somebody else", treasury(), 32, vec![1, 2]));
    faults.push(wrote(1455, "a frozen treasury account", treasury(), 108, vec![2]));
    faults.push(fault(1456, "nothing held", move |world, _| world.patch_u64(key, pol::HELD, 0)));
    s.order(&due, &ix, &[], faults);
    s.group = "FEE-CLAIM";
    without_the_treasury(s, &p);
    lifetime_totals(s, &p);
}

fn destination_of_the_treasury(s: &mut Suite, p: &Pool, due: &World) {
    let to = |world: &World, k: Address| edited(&world.ix_claim_fees(p), |_, a| a[3].pubkey = k);
    let second = named("another account of the treasury");
    let mut world = due.clone();
    world.seed(second, token_bytes(quote(), key(ids::TREASURY_OWNER), 0));
    let mut after = After::new(&world, p);
    after.claimed(second);
    s.leaves(&mut world.clone(), "into another account of the treasury", "The owner is compiled in, the account is not", &[to(&world, second)], &[], &after);
    s.code(due, "into an account of a holder", to(due, quote_of("bob")), &[], 1455, "the owner is the treasury");
    let foreign = named("a share account of the treasury");
    let mut world = due.clone();
    world.seed(foreign, token_bytes(world.share_mint(p), key(ids::TREASURY_OWNER), 0));
    s.code(&world, "into an account of another mint", to(&world, foreign), &[], 1455, "the account holds the collateral");
    s.code(due, "into no account", to(due, named("no account")), &[], 1455, "the account exists");
    let mut world = due.clone();
    world.freeze(treasury());
    s.code(&world, "into a frozen account", world.ix_claim_fees(p), &[], 1455, "the account is not frozen");
    world.thaw(treasury());
    s.claims(&mut world, p, "after the account is thawed", "The amount waited");
    let mut world = due.clone();
    world.freeze(p.fee_escrow);
    s.refused(&world, "out of a frozen fee escrow", world.ix_claim_fees(p), &[], ESCROW_FROZEN, "the transfer out of a frozen account fails");
    s.group = "FEE-CLAIM (constructed)";
    for word in 0..4 {
        let mut world = due.clone();
        world.patch(treasury(), |a| a.data[32 + 8 * word + 7] ^= 0x80);
        s.code(&world, &format!("an owner that differs in word {word}"), world.ix_claim_fees(p), &[], 1455, "all four words of the owner are compared");
    }
    s.code(&due.with_token_state(treasury(), 0), "into an account that is not initialised", due.ix_claim_fees(p), &[], 1455, "the account is initialised");
    let mut world = due.clone();
    world.patch(treasury(), |a| a.owner = third_party());
    s.code(&world, "into an account of another program", world.ix_claim_fees(p), &[], 1455, "the account belongs to the Token program");
}

/// The smaller of what is held and what the escrow has. Neither difference can arise from a transaction,
/// except a donation to the escrow.
fn amounts_of_a_claim(s: &mut Suite, p: &Pool, due: &World) {
    let held = due.u(p.key, pol::HELD);
    let mut world = due.clone();
    world.run(|world| step_donation(world, "carol", p.fee_escrow, 5));
    let paid = s.claims(&mut world, p, "five atoms donated to the fee escrow", "A donation to the escrow is not the treasury's");
    let left = world.tokens(p.fee_escrow);
    s.rows.last_mut().unwrap().check(paid == held && left == 5, "the donation stays");
    s.group = "FEE-CLAIM (constructed)";
    let mut world = due.clone();
    world.patch_u64(p.fee_escrow, 64, held - 1);
    let mut after = After::new(&world, p);
    let paid = after.claimed(treasury());
    let ix = world.ix_claim_fees(p);
    let row = s.case(&mut world, "one atom less in the escrow than held", "The escrow's balance limits the payment, and the rest stays held", &[ix], &[], Expect::Ok, "");
    row.check(paid == held - 1, "the escrow's balance is paid");
    row.wrote(&world, &after.bytes, &[]);
    s.code(&world, "the escrow is empty", world.ix_claim_fees(p), &[], 1456, "nothing can be paid");
}

/// A treasury that cannot receive delays only the treasury.
fn without_the_treasury(s: &mut Suite, p: &Pool) {
    let (mut world, request) = World::with_every_claim(p);
    world.freeze(treasury());
    let bob = wallet("bob");
    s.settles_fees(&mut world, p, "a frozen treasury: SettleFees", "The fee settlement does not touch the treasury's account");
    let added = world.deposits(p, &Deposit { nonce: 7, ..deposit("bob", 9 * USDC) });
    world = world.executable(p);
    s.execution(&mut world, p, added, "a frozen treasury: a deposit executes", "The fee settlement does not touch the treasury's account");
    let asked = world.redeems(p, &Redemption { nonce: 8, flags: ACCEPT_ZERO | NO_LOCK, ..redemption("bob", 1_000_000) });
    s.cancelled(&world.aged(asked, RETURN_AFTER_SLOTS), p, &bob, asked, None, "a frozen treasury: a redemption is cancelled", "The treasury has no part in it");
    world = world.executable(p);
    s.execution(&mut world, p, asked, "a frozen treasury: a redemption executes", "The fee settlement does not touch the treasury's account");
    world.end_market(p);
    s.pays_every_lp(&mut world, p, request, "a frozen treasury");
    s.code(&world, "a frozen treasury: ClaimFees", world.ix_claim_fees(p), &[], 1455, "only the treasury waits");
    world.must(&[world.ix_close_market(p, opener().pubkey())], &[]);
    world.thaw(treasury());
    s.claims(&mut world, p, "thawed after every LP was paid and the market closed", "The treasury's part waited in the escrow");
    let empty = world.tokens(p.fee_escrow);
    s.rows.last_mut().unwrap().check(empty == 0, "the fee escrow is empty");
}

/// FEE-HELD: the lifetime totals wrap in the middle of a pool's end. Nobody receives another amount.
fn lifetime_totals(s: &mut Suite, p: &Pool) {
    let (mut world, request) = World::with_every_claim(p);
    // Income that is settled only after the market's end carries the total over its edge.
    world.trade(p, "tess", true, 1_000);
    world.trade(p, "tess", false, 1_000);
    world.end_market(p);
    let mut ends = vec![];
    for (group, name, total) in [("FEE-HELD", "small totals", None), ("FEE-HELD (constructed)", "totals that wrap", Some(MAX - 1))] {
        s.group = group;
        let mut world = world.clone();
        if let Some(total) = total {
            let held = world.u(p.key, pol::HELD);
            world.patch_u64(p.key, pol::PAID, total - held);
            world.patch_u64(p.key, pol::ACCRUED, total);
            world.patch_u64(p.key, pol::OWNERLESS, MAX);
        }
        s.pays_every_lp(&mut world, p, request, name);
        s.claims(&mut world, p, &format!("{name}: ClaimFees"), "The held amount is paid, whatever the totals are");
        ends.push(world.paid_out());
        let (accrued, paid) = (world.u(p.key, pol::ACCRUED), world.u(p.key, pol::PAID));
        let row = s.rows.last_mut().unwrap();
        row.check(accrued == paid && (total.is_none() || accrued < 1_000_000_000_000), "both totals are equal, and wrapped where they were at their end");
        row.check(ends[0] == *ends.last().unwrap(), "alice, bob, carol and the treasury have the same amounts");
    }
    s.group = "FEE-HELD (constructed)";
    let mut orphan = World::graduated();
    orphan.end_market(p);
    let mut orphan = orphan.ownerless(p);
    for at in [pol::ACCRUED, pol::PAID, pol::OWNERLESS] { orphan.patch_u64(p.key, at, MAX); }
    let mut after = After::new(&orphan, p);
    after.recovered();
    let ix = orphan.ix_recover_orphan(p);
    s.leaves(&mut orphan, "RecoverOrphan with totals at their end", "They wrap and refuse nothing", &[ix], &[], &after);
    s.claims(&mut orphan, p, "ClaimFees of a recovered amount, the total at its end", "What was recovered is the treasury's");
}
