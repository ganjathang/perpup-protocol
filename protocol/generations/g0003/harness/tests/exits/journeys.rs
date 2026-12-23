// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Journeys of holders of pool shares from the first payment to the last withdrawal.

const TESS: &str = "tess";
const UMA: &str = "uma";
const VERA: &str = "vera";
const WALT: &str = "walt";
/// The largest position the pool of 500 USDC takes at the start price, less one fill.
const LARGE: u64 = 600_000;

impl Life {
    /// Every holder requests every share, one after the other, each executed at the next round.
    fn everyone_redeems(&mut self, i: usize) -> Vec<LpOutcome> { HOLDERS.iter().map(|user| self.leaves(i, user, 1)).collect() }
    /// `tess` is long as much as the pool takes and every holder has redeemed: the locked rest waits.
    fn with_locked(quantity: u64) -> Self {
        let mut life = Self::new();
        life.trader(TESS, 60 * USDC);
        life.trade(0, TESS, true, quantity);
        life.everyone_redeems(0);
        life
    }
    /// Lots of the current epoch, by holder.
    fn lots(&self, i: usize, epoch: u64) -> Vec<&'static str> { HOLDERS.into_iter().filter(|user| {
        let lot = self.m[i].lot(at(user), 1).0;
        self.world.exists(lot) && self.world.u(lot, 16) == epoch
    }).collect() }
    fn all_collect(&mut self, i: usize, epoch: u64) -> u64 { self.lots(i, epoch).into_iter().map(|user| self.collects(i, user, epoch, 1)).sum() }
    /// Core's wind-down condition holds from now on; nobody updated the price.
    fn until_overdue(&mut self, i: usize) { let age = self.age(i); self.quiet(STALE_SLOTS.saturating_sub(age)); }
}

fn holder_cases(s: &mut Suite) {
    let start = Life::new();

    s.group = "LPJ-001";
    let mut new = start.clone();
    new.joins(DORA);
    s.journey("deposit and full redemption on a flat pool", "A new holder pays in, holds shares and has everything back", &new, |l| {
        let request = l.asks_in(0, &deposit(DORA, 123_456_789));
        let early = l.ix_execute(0, request);
        l.refuse("execution in the round of the request", "Wrapper", 1432, &[], &[early]);
        l.round(0);
        l.executes(0, DORA, request);
        let outcome = l.leaves(0, DORA, 1);
        l.note(is_paid(outcome), "nothing is locked");
        l.gone(&[DORA]);
    });

    s.group = "LPJ-002";
    let mut four = start.clone();
    four.joins(DORA);
    s.journey("four holders through trades, fees, a gain and a loss, all out", "Wallets, fees and the pool's result add up", &four, |l| {
        let request = l.asks_in(0, &deposit(DORA, 100_000_001));
        l.round(0);
        l.executes(0, DORA, request);
        for user in [TESS, UMA] { l.trader(user, 50 * USDC); }
        let escrow = i128::from(l.world.tokens(l.m[0].fee_escrow));
        l.trade(0, TESS, true, 300_000);
        l.mark_to(0, START * 104 / 100);
        l.close(0, TESS);
        l.trade(0, UMA, false, 246_913);
        l.mark_to(0, START * 108 / 100);
        l.close(0, UMA);
        for user in [TESS, UMA] { l.withdraw(user); }
        for user in [DORA, "alice", "bob", "carol"] {
            let outcome = l.leaves(0, user, 1);
            l.note(is_paid(outcome), format!("nothing of {user} is locked"));
        }
        let pool = l.book(l.m[0].portfolio).clone();
        let fees = pool.trade_fees + [TESS, UMA].iter().map(|u| l.book(portfolio_of(u)).trade_fees).sum::<i128>();
        let left = l.equity(l.m[0].portfolio);
        l.same("left in the pool without a share", left, 0);
        let taken = l.treasury_leaves(0);
        l.same("the treasury has the curve fee above the buffer and the trading fees without the pool's part", taken, escrow + fees - pool.fee_income);
        for (name, v) in [("trading fees", fees), ("fee income of the pool", pool.fee_income), ("spread earned by the pool", pool.spread)] { l.value(name, v); }
        l.gone(&[DORA, "alice", "bob", "carol", TESS, UMA]);
    });

    s.group = "LPJ-003";
    s.journey("locked shares through settlement and collection", "The locked part carries the pool's result until it is settled", &Life::with_locked(LARGE), |l| {
        let v = l.pool(0);
        l.note(v.a == 0 && v.l > 0, format!("no ordinary share is left, {} are locked", v.l));
        l.mark_to(0, START * 104 / 100);
        l.close(0, TESS);
        l.round(0);
        let paid = l.settles(0);
        let got = l.all_collect(0, 0);
        l.note(paid >= got && paid - got < 3, format!("the lots receive {got} of {paid}, less than one atom per lot stays"));
        l.withdraw(TESS);
        let left = l.equity(l.m[0].portfolio);
        l.same("left in the pool", left, 0);
        l.gone(&["alice", "bob", "carol", TESS]);
    });

    let requests = |l: &mut Life| {
        let shares = l.held(0, "alice");
        let one = l.asks_in(0, &deposit(DORA, 100 * USDC));
        let two = l.asks_out(0, &redemption("alice", shares));
        (one, two, shares)
    };
    s.group = "LPJ-004";
    s.journey("cancelling a request without a newer price", "After about a minute the owner has everything back; nobody else can do it before the return limit", &new, |l| {
        let (one, two, shares) = requests(l);
        l.quiet(CANCEL_AFTER_SLOTS - 1);
        for (user, request) in [(DORA, one), ("alice", two)] {
            let ix = l.world.ix_cancel(&l.m[0], at(user), request, None);
            l.refuse(&format!("{user} cancels one slot too early"), "Wrapper", 1434, &[user], &[ix]);
        }
        l.quiet(1);
        for (user, request) in [(DORA, one), ("alice", two)] {
            let ix = l.world.ix_cancel(&l.m[0], at("bob"), request, None);
            l.refuse(&format!("bob cancels the request of {user} as soon as the owner may"), "Wrapper", 1437, &["bob"], &[ix]);
            l.cancels(0, user, user, request);
        }
        let held = l.held(0, "alice");
        l.same("shares of alice", held, shares);
        l.gone(&[DORA]);
        l.statement("alice");
    });

    s.group = "LPJ-005";
    s.journey("a request with a newer price", "Nobody can cancel it: it is executed, or it ends by an outage or by its expiry", &new, |l| {
        let (one, two, shares) = requests(l);
        l.round(0);
        l.quiet(200);
        for caller in [DORA, "bob"] {
            let ix = l.world.ix_cancel(&l.m[0], at(caller), one, None);
            l.refuse(&format!("{caller} cancels after a newer price"), "Wrapper", 1435, &[caller], &[ix]);
        }
        let mut outage = l.branch();
        outage.quiet(OUTAGE_AFTER_SLOTS);
        outage.cancels(0, DORA, DORA, one);
        outage.cancels(0, "alice", "alice", two);
        let held = outage.held(0, "alice");
        outage.same("shares of alice", held, shares);
        outage.gone(&[DORA]);
        l.also("no round until the outage rule opens", outage);
        let mut late = l.branch();
        while late.world.now().0 < late.world.u(one, req::SLOT) + EXPIRY_AFTER_SLOTS { late.quiet(8_900); late.round(0); }
        let outcome = late.executes(0, DORA, one);
        late.note(outcome == LpOutcome::Returned, "anyone returns the deposit although prices kept coming");
        late.gone(&[DORA]);
        l.also("the expiry", late);
        l.round(0);
        l.executes(0, DORA, one);
        l.executes(0, "alice", two);
        l.leaves(0, DORA, 2);
        l.gone(&[DORA, "alice"]);
    });

    s.group = "LPJ-006";
    s.journey("everybody out after the operator has disappeared", "Open requests, a locked lot, a trader with profit and two holders leave without PerpUp", &new, |l| {
        l.trader(TESS, 60 * USDC);
        l.trade(0, TESS, true, 400_000);
        let outcome = l.leaves(0, "alice", 1);
        l.note(is_locked(outcome), "a part of alice is locked");
        l.mark_to(0, START * 103 / 100);
        l.alone = true;
        l.caller = "bob";
        let half = l.held(0, "bob") / 2;
        let out = l.asks_out(0, &redemption("bob", half));
        let into = l.asks_in(0, &deposit(DORA, 50 * USDC));
        let age = l.age(0);
        l.quiet(STALE_SLOTS - 1 - age);
        let early = l.ix_wind_down(0);
        l.refuse("wind-down 9,000 slots after the last price", "Core", 105, &[], &[early]);
        l.quiet(1);
        l.winds_down(0);
        l.cancels(0, "bob", "bob", out);
        l.cancels(0, DORA, DORA, into);
        l.not_settled(0, "settlement during the wind-down", 1413);
        l.ends(0);
        l.settles_fees(0);
        l.settles(0);
        l.collects(0, "alice", 0, 1);
        for user in ["bob", "carol"] { let shares = l.held(0, user); l.redeems_resolved(0, user, shares); }
        l.withdraw(TESS);
        let left = l.equity(l.m[0].portfolio);
        l.same("left in the pool", left, 0);
        l.gone(&["alice", "bob", "carol", DORA, TESS]);
    });

    s.group = "LPJ-007";
    let mut fees = start.clone();
    fees.trader(TESS, 60 * USDC);
    s.journey("fees settled before or after the resolution, unused buffer", "The holders receive the same in both orders", &fees, |l| {
        l.trade(0, TESS, true, 246_913);
        l.close(0, TESS);
        l.until_overdue(0);
        let mut late = l.branch();
        l.settles_fees(0);
        let paid = [&mut *l, &mut late].map(|l| {
            l.winds_down(0);
            l.resolves(0);
            l.settles_fees(0);
            let paid: u64 = HOLDERS.iter().map(|user| { let shares = l.held(0, user); l.redeems_resolved(0, user, shares) }).sum();
            (paid, l.treasury_leaves(0))
        });
        l.also("settled after", late);
        l.note(paid[0] == paid[1], format!("holders and treasury receive {:?}, settled before, and {:?}, settled after", paid[0], paid[1]));
        l.withdraw(TESS);
        l.gone(&["alice", "bob", "carol", TESS]);
    });

    s.group = "LPJ-008";
    let mut empty = start.clone();
    empty.everyone_redeems(0);
    for user in [TESS, UMA] { empty.trader(user, 50 * USDC); }
    s.journey("a remainder after the last holder has left", "Fee income without an owner goes to the treasury, also after it was frozen", &empty, |l| {
        let supply = l.world.supply(l.world.share_mint(&l.m[0]));
        l.same("shares", supply, 0u64);
        l.round(0);
        l.trade_direct(0, TESS, UMA, 0, 200_000);
        l.round(0);
        l.world.freeze(treasury());
        let amount = l.recovers(0);
        l.value("recovered while the treasury is frozen", amount);
        let claim = l.world.ix_claim_fees(&l.m[0]);
        l.refuse("payment to the frozen treasury", "Wrapper", 1455, &[], &[claim]);
        l.world.thaw(treasury());
        l.treasury_leaves(0);
        l.trade_direct(0, TESS, UMA, 1, 200_000);
        for user in [TESS, UMA] { l.withdraw(user); }
        let left = l.equity(l.m[0].portfolio);
        l.same("left in the pool", left, 0);
        l.gone(&["alice", "bob", "carol", TESS, UMA]);
    });
}
