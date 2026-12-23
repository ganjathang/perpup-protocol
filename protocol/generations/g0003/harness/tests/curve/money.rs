// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Conservation of money over sequences: purchases, sales, recovery resets, sweeps, donations and
// burns outside the Curve in different orders. Every step is compared with the model account by
// account. After every step the sum of all quote accounts is unchanged and the ledger rules hold;
// at the end every holder leaves.

/// Deterministic generator (splitmix64).
struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn pick<T: Copy>(&mut self, from: &[T]) -> T { from[self.below(from.len() as u64) as usize] }
    /// An amount of any order of magnitude up to about twice `top`.
    fn size(&mut self, top: u64) -> u64 { let bits = self.below(u64::from(66 - top.leading_zeros())); self.below(1 << bits) }
    /// Nothing, one atom, everything or something between.
    fn part(&mut self, held: u64) -> u64 { match self.below(6) { 0 => held, 1 => held.min(1), _ if held > 0 => self.below(held) + 1, _ => 0 } }
}

const USERS: [&str; 3] = ["alice", "bob", "carol"];

/// Every quote account a token can be in.
fn all_quote(world: &World, site: &Site) -> u128 {
    let mut keys: Vec<Address> = USERS.iter().map(|u| quote_of(u)).collect();
    keys.extend([treasury(), key(ids::VAULT), site.escrow(), site.fee_escrow()]);
    keys.into_iter().map(|k| u128::from(world.tokens(k))).sum()
}

struct Book { site: Site, total: u128 }
impl Book {
    fn new(world: &World) -> Self { Self { site: site_a(), total: all_quote(world, &site_a()) } }
    fn step(&self, t: &mut Steps, world: &mut World, step: impl FnOnce(&mut World) -> Step) {
        let step = step(world);
        t.step(world, &step);
        let at = format!("after step {}", t.transactions);
        t.check(all_quote(world, &self.site) == self.total, &format!("{at}: no quote atom appeared or vanished"));
        check_ledger(t, world, &self.site, &at);
    }
    /// Every holder sells. A frozen curve is reopened first.
    fn everybody_leaves(&self, t: &mut Steps, world: &mut World) {
        let site = self.site;
        if world.curve(&site).phase() == FROZEN {
            world.wait(600);
            self.step(t, world, |w| step_reopen(w, &site));
        }
        for user in USERS {
            let held = world.tokens(shares_of(user, site.shares(0)));
            if held > 0 { self.step(t, world, |w| step_sell(w, &site, user, held, true)); }
        }
    }
    /// Nothing but the reserve of a curve whose last shares were burned outside may be left.
    fn settled(&self, t: &mut Steps, world: &mut World, burned: bool) {
        let site = self.site;
        self.step(t, world, |w| step_sweep(w, &site));
        let c = world.curve(&site);
        t.check(world.tokens(site.escrow()) == c.u(crv::RESERVE), "the reserve escrow holds exactly the contractual reserve");
        t.check(world.tokens(site.fee_escrow()) == c.u(crv::FEE_HELD), "the fee escrow holds exactly the held fees");
        if !burned { t.check(c.is_at_opening() && world.supply(c.key(crv::SHARES)) == 0, "no share and no reserve is left, and the curve is at its opening state"); }
    }
}

fn money_cases(s: &mut Suite) {
    s.group = "CRV-MONEY";
    let site = site_a();
    let holdings = |world: &World, user: &str| world.tokens(shares_of(user, site.shares(0)));
    // Sales in every order: whoever leaves last gets what rounding left.
    for order in [["alice", "bob", "carol"], ["alice", "carol", "bob"], ["bob", "alice", "carol"], ["bob", "carol", "alice"], ["carol", "alice", "bob"], ["carol", "bob", "alice"]] {
        s.sequence(&format!("leaving by sale: {}", order.join(", ")), "All reserve money goes back to the sellers, whatever the order", |t| {
            let mut world = World::open();
            let book = Book::new(&world);
            for (user, spend) in [("alice", 7_000_003), ("bob", 11), ("carol", 123_456_789), ("alice", 19)] { book.step(t, &mut world, |w| step_buy(w, &site, user, spend)); }
            for user in order {
                let held = holdings(&world, user);
                book.step(t, &mut world, |w| step_sell(w, &site, user, held, true));
            }
            book.settled(t, &mut world, false);
        });
    }
    let mut plain = World::funded();
    let before = (plain.tokens(quote_of("alice")), plain.tokens(quote_of("bob")));
    for user in ["alice", "bob"] {
        let held = holdings(&plain, user);
        plain.run(|w| step_sell(w, &site, user, held, false));
    }
    let undisturbed = (plain.tokens(quote_of("alice")) - before.0, plain.tokens(quote_of("bob")) - before.1);
    for (name, order) in [("sweep first", [0u8, 1, 2]), ("sweep last", [1, 2, 0]), ("sweep between", [1, 0, 2])] {
        s.sequence(&format!("donations, sales and a sweep: {name}"), "In every order the treasury gets exactly the donations and the holders the same amounts", |t| {
            let mut world = World::funded();
            let book = Book::new(&world);
            let before = (world.tokens(quote_of("alice")), world.tokens(quote_of("bob")), world.tokens(treasury()));
            for (to, amount) in [(site.escrow(), 100), (site.fee_escrow(), 80)] { book.step(t, &mut world, |w| step_donation(w, "carol", to, amount)); }
            for action in order {
                let user = if action == 1 { "alice" } else { "bob" };
                let held = holdings(&world, user);
                if action == 0 { book.step(t, &mut world, |w| step_sweep(w, &site)); } else { book.step(t, &mut world, |w| step_sell(w, &site, user, held, false)); }
            }
            book.settled(t, &mut world, false);
            let paid = (world.tokens(quote_of("alice")) - before.0, world.tokens(quote_of("bob")) - before.1);
            t.check(paid == undisturbed, "alice and bob get what they get without donations and sweep");
            t.check(world.tokens(treasury()) - before.2 == 180, "the treasury got exactly the two donations");
        });
    }
    s.sequence("burns outside the Curve", "A holder who burns shares directly gives the money to nobody by accident: the last seller gets it, and without a seller it becomes ownerless", |t| {
        let mut world = World::funded();
        let book = Book::new(&world);
        let held = holdings(&world, "alice");
        book.step(t, &mut world, |w| step_burn(w, "alice", site.shares(0), held));
        let (reserve, before) = (world.curve(&site).u(crv::RESERVE), world.tokens(quote_of("bob")));
        let held = holdings(&world, "bob");
        let mut other = world.clone();
        book.step(t, &mut world, |w| step_sell(w, &site, "bob", held, false));
        let fee = (reserve * FEE_BPS).div_ceil(10_000);
        t.check(world.tokens(quote_of("bob")) - before == reserve - fee, "the last seller got the whole reserve less the fee");
        book.step(t, &mut other, |w| step_burn(w, "bob", site.shares(0), held));
        book.step(t, &mut other, |w| step_recovery(w, &site));
        book.step(t, &mut other, |w| step_buy(w, &site, "carol", 1_000_000));
        book.settled(t, &mut other, true);
        t.check(other.curve(&site).u(crv::PAID_OWNERLESS) == reserve, "the ownerless reserve was paid out as such");
    });
    for seed in 1..=24u64 {
        let mut kinds = std::collections::BTreeSet::new();
        s.sequence(&format!("random operations, seed {seed}"), "Whatever the order, the model holds account by account, no atom is lost, and every holder can leave", |t| {
            let mut random = Random(seed * 7_919);
            let mut world = World::open_with(random.pick(&[1_000_000, 7_654_321, TARGET, 1_000_000_000_000]), random.pick(&[80, 95, 110]));
            let book = Book::new(&world);
            let mut burned = false;
            for _ in 0..70 {
                let user = random.pick(&USERS);
                let c = world.curve(&site);
                let target = c.u(crv::TARGET);
                let action = random.below(17);
                kinds.insert(action);
                match action {
                    0..=5 => { let spend = random.size(target); book.step(t, &mut world, |w| step_buy(w, &site, user, spend)); }
                    6..=9 => { let amount = random.part(holdings(&world, user)); let zero = random.below(2) == 0; book.step(t, &mut world, |w| step_sell(w, &site, user, amount, zero)); }
                    10 => { let to = random.pick(&[site.escrow(), site.fee_escrow()]); let amount = random.size(target / 100); book.step(t, &mut world, |w| step_donation(w, user, to, amount)); }
                    11 => book.step(t, &mut world, |w| step_sweep(w, &site)),
                    12 | 13 => world.wait(random.pick(&[1, 600, 3_600])),
                    14 | 15 => match c.phase() {
                        FROZEN => book.step(t, &mut world, |w| step_reopen(w, &site)),
                        _ => book.step(t, &mut world, |w| step_recovery(w, &site)),
                    },
                    16 if random.below(3) == 0 => {
                        let amount = random.part(holdings(&world, user));
                        if amount > 0 {
                            burned = true;
                            book.step(t, &mut world, |w| step_burn(w, user, site.shares(0), amount));
                        }
                    }
                    _ => (),
                }
            }
            book.everybody_leaves(t, &mut world);
            t.check(USERS.iter().all(|u| holdings(&world, u) == 0), "nobody holds a share any more");
            book.settled(t, &mut world, burned);
        }).metric("kindsOfAction", kinds.len() as u64);
    }
}
