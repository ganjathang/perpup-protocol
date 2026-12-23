// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The sale of the last shares (section 7.3), opcodes that do not exist
// (sections 7.5 and 7.6), and a full curve with fewer shares than reserve atoms (section 7.5).

/// Rounds of purchase, outside burn and sale that a sole holder repeats to wear the price path down.
const WEAR_ROUNDS: usize = 200;

impl CurveV1 {
    /// The state of section 7.3 after the last sale: that of a new curve, apart from the opening
    /// time and the ledger counters.
    fn is_at_opening(&self) -> bool {
        let target = self.u(crv::TARGET);
        self.u(crv::VQ) == 19 * target && self.u(crv::VS) == 4_000 * target && self.u(crv::RESERVE) == 0 && self.u(crv::FROZEN) == 0
            && self.phase() == OPEN && self.0[crv::REOPENED] == 0
    }
    fn product(&self) -> u128 { self.w(crv::VQ) * self.w(crv::VS) }
}

/// Sequences whose steps are compared with the model account by account. After every single
/// transaction the bounds of section 7.2 are checked on the bytes of the curve.
struct Path { site: Site, world: World }
impl Path {
    fn step(&mut self, t: &mut Steps, step: impl FnOnce(&mut World) -> Step) {
        let mint = self.site.shares(0);
        let (before, supply) = (self.curve(), self.world.supply(mint));
        let step = step(&mut self.world);
        t.step(&mut self.world, &step);
        let (c, now, target) = (self.curve(), self.world.supply(mint), self.curve().w(crv::TARGET));
        let ok = c.product() >= 19 * target * 4_000 * target && c.w(crv::VS) >= 3_800 * target && c.w(crv::VS) + u128::from(now) <= 4_000 * target
            && now.saturating_sub(supply) >= 190 * c.u(crv::RESERVE).saturating_sub(before.u(crv::RESERVE));
        t.check(ok, &format!("step {} {}: product {}, virtual shares {} and supply {now} are within the bounds", t.transactions, step.name, c.product(), c.u(crv::VS)));
    }
    fn curve(&self) -> CurveV1 { self.world.curve(&self.site) }
    fn held(&self, user: &str) -> u64 { self.world.tokens(shares_of(user, self.site.shares(0))) }
    /// `user` buys, burns all but one share atom outside the Curve and sells that one.
    fn wear(&mut self, t: &mut Steps, user: &str, spend: u64) {
        let site = self.site;
        self.step(t, |w| step_buy(w, &site, user, spend));
        let held = self.held(user);
        self.step(t, |w| step_burn(w, user, site.shares(0), held - 1));
        self.reopen(t);
        self.step(t, |w| step_sell(w, &site, user, 1, false));
    }
    fn reopen(&mut self, t: &mut Steps) {
        let site = self.site;
        if self.curve().phase() == FROZEN {
            self.world.wait(600);
            self.step(t, |w| step_reopen(w, &site));
        }
    }
}

fn last_sale_cases(s: &mut Suite) {
    s.group = "CRV-LASTSALE";
    let site = site_a();
    let mint = site.shares(0);

    // A sole holder burned all but one share atom.
    let mut world = with_reserve(TARGET / 2);
    let opened = world.curve(&site).u(crv::OPENED);
    let held = world.tokens(shares_of("alice", mint));
    world.run(|w| step_burn(w, "alice", mint, held - 1));
    let step = step_sell(&mut world, &site, "alice", 1, false);
    s.step(&mut world, "last sale: one share atom after an outside burn", "The burned shares are forgotten: the price path is the one of a new curve", &step);
    let c = world.curve(&site);
    s.rows.last_mut().unwrap().check(c.is_at_opening(), "price path, reserve, phase and reopened have their opening values")
        .check(c.nonce() == 0 && c.key(crv::SHARES) == mint && c.u(crv::OPENED) == opened, "nonce, share mint and opening time are unchanged");

    // The same again and again, each time for the fees of one round only.
    for (name, spend) in [("5 percent of the target", TARGET / 20 * 10_095 / 10_000), ("the whole target", 2 * TARGET)] {
        let mut path = Path { site, world: World::open() };
        s.sequence(&format!("last sale: {WEAR_ROUNDS} rounds of {name}"), "Purchase, outside burn and last sale leave no trace, so a complete funding mints 200 shares per quote atom", |t| {
            for _ in 0..WEAR_ROUNDS { path.wear(t, "alice", spend); }
            t.check(path.curve().is_at_opening(), "the curve is at its opening state");
            path.step(t, |w| step_buy(w, &site, "bob", 2 * TARGET));
            let supply = path.world.supply(mint);
            t.check(supply == 200 * TARGET, &format!("one complete funding minted {supply} share atoms for {TARGET} quote atoms"));
            t.check(path.curve().phase() == FROZEN, "the complete funding froze the curve");
        });
        let g = path.world.graduation();
        s.graduates(&mut path.world, &format!("last sale: graduation after rounds of {name}"), "The curve graduates as a new one does", &g);
    }

    // Another holder: nothing is restored, and nothing is lost either.
    let mut world = World::funded();
    let held = world.tokens(shares_of("alice", mint));
    world.run(|w| step_burn(w, "alice", mint, held / 2));
    let before = world.curve(&site);
    let step = step_sell(&mut world, &site, "alice", held - held / 2, false);
    s.step(&mut world, "last sale: another holder is left", "The sale of one holder's last shares is an ordinary sale", &step);
    let c = world.curve(&site);
    s.rows.last_mut().unwrap().check(c.u(crv::VS) < 4_000 * TARGET && c.u(crv::RESERVE) > 0, "the price path is not restored")
        .check(c.product() >= before.product(), "the product of both virtual amounts is not lower");

    // The last seller is not the first buyer, and others burned their shares.
    let held = world.tokens(shares_of("bob", mint));
    let (reserve, before) = (c.u(crv::RESERVE), world.tokens(quote_of("bob")));
    let quoted = world.clone();
    let step = step_sell(&mut world, &site, "bob", held, false);
    s.step(&mut world, "last sale: by a later buyer after burns by others", "Whoever sells last gets the whole reserve, and the curve starts again", &step)
        .check(world.tokens(quote_of("bob")) - before == reserve - (reserve * FEE_BPS).div_ceil(10_000), "the seller got the whole reserve less the fee")
        .check(world.curve(&site).is_at_opening(), "the curve is at its opening state");

    // A purchase quoted before the last sale: the opening price is the lowest, so its minimum holds.
    let mut world = quoted;
    let net = 1_000_000 * 10_000 / (10_000 + FEE_BPS);
    let c = world.curve(&site);
    let minimum = (u128::from(net) * c.w(crv::VS) / (c.w(crv::VQ) + u128::from(net))) as u64;
    world.share_account("carol", mint);
    let ix = edited(&ix_buy(&world, &site, "carol", 1_000_000), |d, _| put(d, 9, &minimum.to_le_bytes()));
    world.run(|w| step_sell(w, &site, "bob", held, false));
    s.accepted(&mut world, "last sale: purchase quoted before it", "A last sale never makes a signed purchase fail", ix, &[&wallet("carol")])
        .check(world.supply(mint) >= minimum, "the buyer got at least the quoted shares");

    // A reopened curve that its holders emptied.
    let mut path = Path { site, world: World::full() };
    s.sequence("last sale: reopened curve", "The next complete funding of an emptied curve gets the freeze of a first one", |t| {
        path.reopen(t);
        t.check(path.curve().0[crv::REOPENED] == 1, "the curve was reopened");
        for user in ["alice", "bob", "carol"] {
            let held = path.held(user);
            path.step(t, |w| step_sell(w, &site, user, held, false));
        }
        t.check(path.curve().is_at_opening(), "the curve is at its opening state");
        path.world.wait(60);
        let now = path.world.now().1;
        path.step(t, |w| step_buy(w, &site, "bob", 2 * TARGET));
        t.check(path.curve().phase() == FROZEN && path.curve().u(crv::FROZEN) == now as u64, "the curve froze at the time of this purchase");
    });

    for seed in 1..=16u64 { price_bound(s, seed, 150); }
}

/// A random run on the program itself; `Path::step` checks the bounds after every transaction.
fn price_bound(s: &mut Suite, seed: u64, steps: u64) {
    let site = site_a();
    let mint = site.shares(0);
    let (mut last_sales, mut recoveries, mut purchases) = (0, 0, 0);
    let row = s.sequence(&format!("price path bounds, seed {seed}"), "Purchases, sales, outside burns and recovery resets never lower the product of the virtual amounts below its opening value", |t| {
        let mut random = Random(seed * 104_729);
        let target = random.pick(&[1_000_000, 7_654_321, TARGET, 10_000_000_000, 1_000_000_000_000]);
        let mut path = Path { site, world: World::open_with(target, random.pick(&[80, 95, 110])) };
        for _ in 0..steps {
            let user = random.pick(&USERS);
            let (before, supply, held) = (path.curve(), path.world.supply(mint), path.held(user));
            match random.below(12) {
                0..=4 => { let spend = random.size(target); path.step(t, |w| step_buy(w, &site, user, spend)); }
                5 | 6 => { let amount = random.part(held); path.step(t, |w| step_sell(w, &site, user, amount, true)); }
                7..=9 if held > 0 => { let amount = if random.below(3) == 0 { held } else { held - 1 }; if amount > 0 { path.step(t, |w| step_burn(w, user, mint, amount)); } }
                10 if before.phase() == FROZEN => path.reopen(t),
                10 if supply == 0 => path.step(t, |w| step_recovery(w, &site)),
                // Everybody leaves in turn, so a last sale is frequent.
                _ => for user in USERS {
                    let held = path.held(user);
                    if held > 0 && path.curve().phase() == OPEN { path.step(t, |w| step_sell(w, &site, user, held, true)); }
                },
            }
            let (c, minted) = (path.curve(), path.world.supply(mint).saturating_sub(supply));
            if minted > 0 { purchases += 1; }
            if supply > 0 && path.world.supply(mint) == 0 && before.u(crv::RESERVE) > 0 && c.u(crv::RESERVE) == 0 { last_sales += 1; }
            if supply == 0 && before.u(crv::RESERVE) > 0 && c.u(crv::RESERVE) == 0 { recoveries += 1; }
        }
    });
    row.metric("lastSales", last_sales).metric("recoveryResets", recoveries).metric("purchases", purchases);
}

/// Opcodes 11, 14 and 18 with well-formed accounts and data.
fn removed_instructions(world: &World, site: &Site) -> Vec<(&'static str, Instruction, Option<Keypair>)> {
    let (base, per_byte) = world.rent_terms();
    let old = |tag: &[u8; 4]| site.indexed(tag, 0).0;
    let holder = wallet("alice");
    vec![
        ("ResetV1", curve_ix([&[11u8][..], &base.to_le_bytes(), &per_byte.to_le_bytes()].concat(), vec![ws(opener().pubkey()), w(site.key), r(site.shares(0)), w(site.shares(1)),
            w(site.escrow()), w(old(b"rste")), w(old(b"rstr")), r(quote()), r(TOKEN), r(SYSTEM)]), Some(opener())),
        ("SweepResetV1", curve_ix(vec![14, 0, 0], vec![w(site.key), w(old(b"rstr")), w(old(b"rste")), r(quote()), w(treasury()), r(TOKEN), w(opener().pubkey())]), None),
        ("RefundResetHolder", curve_ix([&[18u8][..], &1u64.to_le_bytes()].concat(), vec![rs(holder.pubkey()), r(site.key), w(old(b"rstr")), w(site.shares(0)), w(shares_of("alice", site.shares(0))),
            w(old(b"rste")), w(quote_of("alice")), r(quote()), r(TOKEN), w(opener().pubkey())]), Some(holder)),
    ]
}

fn removed_cases(s: &mut Suite) {
    s.group = "CRV-REMOVED";
    let site = site_a();
    // 2 percent of the target, an hour after the opening.
    let mut world = with_reserve(TARGET / 50);
    world.wait(1);
    for (name, ix, signer) in removed_instructions(&world, &site) {
        let opcode = ix.data[0];
        let signers: Vec<&Keypair> = signer.iter().collect();
        let unknown = Expect::Runtime("Curve", "InvalidInstructionData");
        s.refused(&world, &format!("removed: opcode {opcode}, {name}"), ix.clone(), &signers, unknown, "the opcode is unknown");
    }
    let ix = edited(&ix_buy(&world, &site, "alice", 1_000_000), |d, _| put(d, 19, &1u16.to_le_bytes()));
    s.code(&world, "removed: purchase for reset nonce 1", ix, &[&wallet("alice")], 1161, "the nonce of every curve is 0");
}

/// A full curve whose sole holder burned all but one share atom. The graduation suite shows that
/// the Verifier refuses it. Only users sign and pay.
fn full_burn_cases(s: &mut Suite) {
    s.group = "CRV-FULL-BURN";
    let site = site_a();
    let mint = site.shares(0);
    let mut world = with_reserve(TARGET);
    let held = world.tokens(shares_of("alice", mint));
    world.run_by("alice", |w| step_burn(w, "alice", mint, held - 1));
    let step = step_buy(&mut world, &site, "bob", 1_000_000);
    s.step_by(&mut world, &wallet("bob"), "full burn: purchase from the frozen curve", "Nobody can add shares to a full curve", &step);
    world.wait(600);
    let step = step_reopen(&mut world, &site);
    s.step_by(&mut world, &wallet("alice"), "full burn: reopening", "Anyone reopens the curve after 600 seconds", &step);
    let step = step_buy(&mut world, &site, "bob", 1_000_000);
    s.step_by(&mut world, &wallet("bob"), "full burn: purchase from the reopened curve", "The reserve is still at the target", &step);
    let before = world.tokens(quote_of("alice"));
    let step = step_sell(&mut world, &site, "alice", 1, false);
    s.step_by(&mut world, &wallet("alice"), "full burn: sale of the last share atom", "The holder leaves with the whole reserve and the curve starts again", &step)
        .check(world.tokens(quote_of("alice")) - before == TARGET - (TARGET * FEE_BPS).div_ceil(10_000), "the holder got the whole reserve less the fee, and alone signed and paid")
        .check(world.curve(&site).is_at_opening(), "the curve is at its opening state");
}
