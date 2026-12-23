// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Graduations that succeed, over the range of prices, depths and targets; the size of the
// transaction; the share supply.

impl World {
    /// Mint A's curve is full; the reference shows `price` in unit 0 and the mint's price account exists.
    fn priced(target: u64, price: u64, depth: u64) -> Self {
        let mut world = Self::with_target(&[], target);
        world.run(step_open);
        world.fill(&site_a());
        world.init_reference(site_a().mint);
        let round = Round { depth, ..world.round(site_a().mint, 0, price) };
        world.deliver(&round);
        let unit = world.selected(site_a().mint);
        world.init_price(site_a().mint, unit);
        world
    }
}

fn success_cases(s: &mut Suite) {
    s.group = "GRAD";
    let mut world = World::ready();
    let g = world.graduation();
    let signed = transaction(&world.sim, &keeper(), &[], &g.ixs());
    let row = s.graduates(&mut world, "the graduation of section 10.1", "One transaction with real programs only moves a full curve into a market with the capacity of the policy", &g, 50_000_000, 2 * DEPTH);
    let (bytes, signatures) = (row.out.bytes as u64, signed.signatures.len() as u64);
    row.check(signatures == 1 && signed.message.header().num_required_signatures == 1, "the message requires and carries one signature");
    row.check(bytes <= 1_232, "at most 1,232 bytes");
    row.metric("signatures", signatures).metric("remainingBytes", 1_232 - bytes);
    s.case(&mut world, "the same graduation again", "A curve graduates once", &g.ixs(), &[], Expect::Code("Wrapper", 1408), "the pool address is in use").before_any_call_of_curve();

    // name, target, reference price in unit 0, depth of each venue, price in the selected unit
    for (name, target, price, depth, shown) in [
        ("depth limits the capacity", TARGET, 5_000_000, 500_000_000, 50_000_000),
        ("the lowest price the selection starts with", TARGET, 3_000_000, DEPTH, 30_000_000),
        ("the highest price the selection starts with", TARGET, 29_999_999, DEPTH, 299_999_990),
        ("a very small depth", TARGET, 5_000_000, 20_000, 50_000_000),
        ("the open-interest ceiling reaches its notional limit", TARGET, 3_000_000, 10_000_000_000_000_000, 30_000_000),
        ("a target of 2,500 quote", 2_500_000_000, 5_000_000, DEPTH, 50_000_000),
    ] {
        let mut world = World::priced(target, price, depth);
        let g = world.graduation();
        s.graduates(&mut world, name, "Market, Matcher and pool hold exactly the values of section 12.2", &g, shown, 2 * depth);
    }
    after_last_sale(s);
    worn_price_path(s);
    after_full_burn(s);
    freeze_cases(s);
    surplus_cases(s);
    s.group = "GRAD";
    second_mint(s);
    any_coin(s);
    supply_cases(s);
    size_cases(s);
}

impl Row {
    fn before_any_call_of_curve(&mut self) -> &mut Self {
        let ok = !self.out.calls.iter().any(|c| c == "Curve");
        self.check(ok, "the Curve was not called")
    }
}

impl World {
    /// Mint A's curve is open and has never been traded.
    fn opened() -> Self { Self::opened_with(&[]) }
    fn opened_with(replaced: &[(&str, &str)]) -> Self {
        let mut world = Self::with_head(replaced);
        world.run(step_open);
        world
    }
    /// Alice buys for `spend`, burns all but one share atom outside the Curve and sells that one,
    /// `rounds` times.
    fn wear(&mut self, rounds: usize, spend: u64) {
        let site = site_a();
        for _ in 0..rounds {
            self.run(|w| step_buy(w, &site, "alice", spend));
            self.burn_all_but("alice", 1);
            if self.curve(&site).phase() == FROZEN {
                self.pass(600);
                self.run(|w| step_reopen(w, &site));
            }
            self.run(|w| step_sell(w, &site, "alice", 1, false));
        }
    }
    /// `user` buys whatever the curve still needs for its target.
    fn complete(&mut self, user: &str) { self.run(|w| step_buy(w, &site_a(), user, 2 * w.curve(&site_a()).u(crv::TARGET))); }
    /// Reference and price account of mint A, delivered now.
    fn price_now(&mut self) -> Graduation {
        self.init_reference(site_a().mint);
        let round = self.round(site_a().mint, 0, 5_000_000);
        self.deliver(&round);
        self.init_price(site_a().mint, 1);
        self.graduation()
    }
    fn burn_all_but(&mut self, user: &str, kept: u64) {
        let mint = site_a().shares(0);
        let held = self.tokens(shares_of(user, mint));
        self.run(|w| step_burn(w, user, mint, held - kept));
    }
}

const WHOLE: u64 = 2 * TARGET;
const FIVE_PERCENT: u64 = TARGET / 20 * 10_095 / 10_000;

/// GRAD-AFTER-LASTSALE: a curve that was emptied by last sales after outside burns.
fn after_last_sale(s: &mut Suite) {
    s.group = "GRAD-AFTER-LASTSALE";
    let (site, mint) = (site_a(), site_a().shares(0));
    let mut world = World::opened();
    world.wear(200, WHOLE);
    world.fill(&site);
    let supply = world.supply(mint);
    let g = world.price_now();
    let row = s.graduates(&mut world, "a curve emptied 200 times", "Outside burns before a last sale leave no trace: the curve funds and graduates as a new one does", &g, 50_000_000, 2 * DEPTH);
    row.check(supply > 199 * TARGET && supply <= 200 * TARGET, "the funding minted 200 share atoms per quote atom, less rounding");
    row.check(row.out.accepted && world.curve(&site).nonce() == 0 && key_at(&world.data(g.pool.key), 80) == mint, "the pool names the share mint of nonce 0");
}

/// The deliberately failing variant of the same case: a Curve whose last sale keeps the worn price
/// path (sources/curve/testing/faults.mjs), behind the real Verifier. A round of
/// the whole target takes a twentieth of the virtual shares, a round of 5 percent a twentieth of
/// that, so the smaller rounds need 2,017 repetitions where the large ones need 104.
fn worn_price_path(s: &mut Suite) {
    s.group = "GRAD-FAULTS";
    let site = site_a();
    let worn = |rounds: usize, spend: u64| {
        let mut world = World::opened_with(&[("CURVE", "FAULT_LASTSALE")]);
        world.wear(rounds, spend);
        world.complete("bob");
        let g = world.price_now();
        (world, g)
    };
    let few = "fewer share atoms exist than the target has quote atoms";
    for (name, rounds, spend, supply) in [
        ("200 rounds of the whole target", 200, WHOLE, 3_505_268),
        ("2,017 rounds of 5 percent", 2_017, FIVE_PERCENT, 498_698_960),
    ] {
        let (world, g) = worn(rounds, spend);
        s.graduation(&world, &format!("a Curve that keeps a worn price path: {name}"), &g, Expect::Code("Verifier", 1362), few)
            .check(world.supply(site.shares(0)) == supply && world.curve(&site).u(crv::RESERVE) == TARGET, "the worn path sold exactly the calculated number of shares for the whole target");
    }
    let (mut world, g) = worn(200, FIVE_PERCENT);
    let supply = world.supply(site.shares(0));
    s.graduates(&mut world, "a Curve that keeps a worn price path: 200 rounds of 5 percent", "So few small rounds cost the next buyers shares, but the Verifier's minimum still holds", &g, 50_000_000, 2 * DEPTH)
        .check(supply == 59_118_606_457, "the worn path sold about 118 instead of 200 share atoms per quote atom");
}

/// CRV-FULL-BURN: what the Verifier says to a full curve whose shares were burned (section 7.3).
fn after_full_burn(s: &mut Suite) {
    s.group = "CRV-FULL-BURN";
    let (site, mint) = (site_a(), site_a().shares(0));
    let mut world = World::opened();
    world.complete("alice");
    world.burn_all_but("alice", 1);
    let g = world.price_now();
    s.graduation(&world, "full burn by the sole holder", &g, Expect::Code("Verifier", 1362), "one share atom is less than one per quote atom");

    // The same burn next to a holder who bought for ceil(target / 190) net and kept the shares.
    let mut world = World::opened();
    let net = TARGET.div_ceil(190);
    let spend = (net * (10_000 + FEE_BPS)).div_ceil(10_000);
    world.run(|w| step_buy(w, &site, "bob", spend));
    assert_eq!(world.curve(&site).u(crv::RESERVE), net);
    world.complete("alice");
    world.burn_all_but("alice", 0);
    let supply = world.supply(mint);
    let g = world.price_now();
    s.graduates(&mut world, "full burn next to a holder who kept shares", "Shares kept for a 190th of the target are enough for a graduation", &g, 50_000_000, 2 * DEPTH)
        .check(supply >= TARGET, "at least one share atom per quote atom exists");
}

/// A second mint graduates into the same DEX.
fn second_mint(s: &mut Suite) {
    let mut world = World::graduated().full_at(&site_b());
    let g = world.graduation_of(site_b());
    s.graduates(&mut world, "a second mint", "Every market of a DEX has its own number, and the pre-state check holds for a DEX in use", &g, 50_000_000, 2 * DEPTH);
}

/// GRAD-COIN: the coin mint is a name of the source cluster. A coin without an account here, or with a
/// Token-2022 mint, gets a curve, a pool and a market like any other.
fn any_coin(s: &mut Suite) {
    s.group = "GRAD-COIN";
    for (name, coin, proves) in [
        ("a coin without a mint account", "absent coin", "Open, buy, sell, graduation and a trade work without a mint account of the coin"),
        ("a coin of a Token-2022 mint", "token-2022 coin", "Open, buy, sell, graduation and a trade work with a Token-2022 mint of the coin"),
    ] {
        let mut world = World::with_head(&[]);
        if coin == "absent coin" { world.absent_coin(coin); } else { world.token_2022_coin(coin); }
        let site = Site::new(coin, 0);
        let step = step_open_at(&mut world, &site);
        s.step(&mut world, &format!("{name}: open"), proves, &step);
        // A refused opening is reported above; nothing can follow it.
        if !world.exists(site.key) { continue; }
        let step = step_buy(&mut world, &site, "alice", 10_000_000);
        s.step(&mut world, &format!("{name}: buy"), proves, &step);
        let shares = world.tokens(shares_of("alice", site.shares(0))) / 2;
        let step = step_sell(&mut world, &site, "alice", shares, false);
        s.step(&mut world, &format!("{name}: sell"), proves, &step);
        world.fill(&site);
        world.init_reference(site.mint);
        let round = world.round(site.mint, 0, 5_000_000);
        world.deliver(&round);
        world.init_price(site.mint, 1);
        let g = world.graduation_of(site);
        s.graduates(&mut world, &format!("{name}: graduation"), proves, &g, 50_000_000, 2 * DEPTH);
        first_trade(s, &mut world, &g.pool, &format!("{name}: trade"), proves);
    }
}

/// A trader deposits collateral in Core and buys from the pool of the graduation.
fn first_trade(s: &mut Suite, world: &mut World, p: &Pool, name: &str, proves: &str) {
    let core_ix = |data: Vec<u8>, accounts: Vec<AccountMeta>| Instruction { program_id: core(), accounts, data };
    let user = wallet("dave").pubkey();
    let own = named("trading account of dave");
    world.sim.airdrop(&user, 1_000_000_000);
    world.seed(quote_of("dave"), token_bytes(quote(), user, WALLET_QUOTE));
    let lamports = world.rent(976);
    world.sim.set_account(own, Account { lamports, data: vec![0; 976], owner: core(), executable: false, rent_epoch: 0 });
    let deposit = [&[6][..], &100_000_000u64.to_le_bytes()].concat();
    world.must(&[core_ix(vec![5], vec![w(dex()), w(own), rs(user)]),
        core_ix(deposit, vec![w(dex()), w(own), rs(user), w(quote_of("dave")), r(quote()), w(vault()), r(TOKEN)])], &[&wallet("dave")]);
    let mark = u64_at(&world.data(p.market), 80);
    let matcher = key_at(&world.data(p.portfolio), 112);
    let data = [&[23, 1, 0, 1][..], &1_000u64.to_le_bytes(), &(mark + mark / 20).to_le_bytes()].concat();
    let accounts = vec![w(dex()), w(own), rs(user), w(p.portfolio), r(matcher_program()), w(matcher), w(p.market), r(price_key(p.site.mint, p.unit))];
    s.case(world, name, proves, &[compute_limit(1_400_000), core_ix(data, accounts)], &[&wallet("dave")], Expect::Ok, "");
}

/// GRAD-FREEZE: a quote mint like USDC is the default of the suite. Here are the other kind of mint
/// and what a freeze by the issuer stops (section 19).
fn freeze_cases(s: &mut Suite) {
    s.group = "GRAD-FREEZE";
    let mut world = World::programs_over(&[("VERIFIER", "VERIFIER_NO_FREEZE")], WITHOUT_FREEZE).started(TARGET).full_at(&site_a());
    let g = world.graduation();
    s.graduates(&mut world, "a quote mint without a freeze authority", "A release built for such a mint graduates over a DEX without the freeze setting", &g, 50_000_000, 2 * DEPTH);

    // Core and the DEX of a USDC-like mint, but the Verifier of a release for a mint without the authority.
    let other = |mut world: World| { world.sim.replace_program(verifier(), &elf("VERIFIER_NO_FREEZE")); world };
    let condition = "the DEX has the setting 1, the release was built for 0";
    let world = other(World::ready());
    s.graduation(&world, "setting 1 at a Verifier for 0", &world.graduation(), Expect::Code("Verifier", 1340), condition);
    let world = World::graduated();
    let ix = ix_assert_graduation(&world, &Pool::new(site_a(), 1));
    s.code(&other(world), "the Verifier for 0 on a graduated market with setting 1", ix, &[], 1340, condition);

    let frozen = Expect::Code("Token", 17);
    for (name, account) in [("the vault", vault()), ("the curve's reserve escrow", site_a().escrow()), ("the curve's fee escrow", site_a().fee_escrow())] {
        let mut world = World::ready();
        let g = world.graduation();
        world.freeze(account);
        s.graduation(&world, &format!("the issuer froze {name}"), &g, frozen.clone(), "the Token program moves nothing out of or into a frozen account");
        world.thaw(account);
        s.graduates(&mut world, &format!("the issuer thawed {name}"), "The curve kept its money and graduates after the thaw", &g, 50_000_000, 2 * DEPTH);
    }
    let mut world = World::ready();
    world.freeze(quote_of("alice"));
    let g = world.graduation();
    s.graduates(&mut world, "the issuer froze a holder's quote account", "The accounts of holders take no part in a graduation", &g, 50_000_000, 2 * DEPTH);

    let first = World::graduated();
    let p = Pool::new(site_a(), 1);
    let ix = ix_assert_graduation(&first, &p);
    for (name, account, code) in [("vault", vault(), 1346), ("deposit escrow", p.deposit_escrow, 1530), ("release escrow", p.release_escrow, 1550), ("fee escrow", p.fee_escrow, 1560)] {
        let mut world = first.clone();
        world.freeze(account);
        s.code(&world, &format!("the Verifier with a frozen {name}"), ix.clone(), &[], code, &format!("the {name} is frozen"));
        world.thaw(account);
        s.accepted(&mut world, &format!("the Verifier with a thawed {name}"), "A thaw restores the state", ix.clone(), &[]);
    }
    let mut world = first.full_at(&site_b());
    for account in [p.deposit_escrow, p.release_escrow, p.fee_escrow] { world.freeze(account); }
    let g = world.graduation_of(site_b());
    s.graduates(&mut world, "the issuer froze the escrows of another pool", "One pool is affected, not the release", &g, 50_000_000, 2 * DEPTH);
}

/// GRAD-VAULT: tokens anyone sends to the shared vault, and a vault that holds too little.
fn surplus_cases(s: &mut Suite) {
    s.group = "GRAD-VAULT";
    for (name, amount) in [("one atom", 1), ("more than the reserve", 2 * TARGET)] {
        let mut world = World::ready();
        world.must(&[ix_token_transfer("alice", quote_of("alice"), vault(), amount)], &[&wallet("alice")]);
        let g = world.graduation();
        s.graduates(&mut world, &format!("{name} sent to the vault from outside"), "Nobody can stop graduations by sending tokens to the vault", &g, 50_000_000, 2 * DEPTH);
        let surplus = world.tokens(vault()) - u64_at(&world.data(dex()), 88);
        let ix = ix_assert_graduation(&world, &g.pool);
        s.accepted(&mut world, &format!("the Verifier with {name} of surplus"), "The vault may hold more than the DEX records", ix, &[]).check(surplus == amount, "the surplus is what was sent");
    }
    // An earlier shortfall of the shared vault is not passed on to a new pool.
    let mut world = World::graduated().full_at(&site_b());
    let short = world.with_tokens(vault(), world.tokens(vault()) - 1);
    world.patch(vault(), |a| a.data = short);
    s.graduation(&world, "a vault that was one atom short", &world.graduation_of(site_b()), Expect::Code("Verifier", 1571), "the DEX records one atom more than the vault holds");
}

/// GRAD-SUPPLY: holders burn shares of the full curve.
fn supply_cases(s: &mut Suite) {
    s.group = "GRAD-SUPPLY";
    let burned = |left: u64| {
        let mut world = World::ready();
        let mint = site_a().shares(0);
        let mut excess = world.supply(mint) - left;
        for user in ["alice", "bob", "carol"] {
            let amount = excess.min(world.tokens(shares_of(user, mint)));
            if amount > 0 { world.must(&[ix_token_burn(user, mint, amount)], &[&wallet(user)]); }
            excess -= amount;
        }
        assert_eq!(world.supply(mint), left);
        world
    };
    let mut world = burned(TARGET);
    let g = world.graduation();
    s.graduates(&mut world, "as many share atoms as reserve atoms", "The smallest supply that graduates equals the reserve", &g, 50_000_000, 2 * DEPTH);
    for (name, left, condition) in [("one share atom fewer than reserve atoms", TARGET - 1, "499,999,999 shares stand for 500,000,000 reserve atoms"), ("a single share atom", 1, "one share atom would stand for the whole reserve")] {
        let world = burned(left);
        s.graduation(&world, name, &world.graduation(), Expect::Code("Verifier", 1362), condition);
    }
    let world = burned(0);
    s.graduation(&world, "no share at all", &world.graduation(), Expect::Code("Verifier", 1362), "nobody holds a share");
}

/// GRAD-SIZE: what the transaction can still carry.
fn size_cases(s: &mut Suite) {
    s.group = "GRAD-SIZE";
    let world = World::ready();
    let g = world.graduation();
    let ixs = g.ixs();
    let size = |sim: &Sim, ixs: &[Instruction], signers: &[&Keypair]| wincode::serialize(&transaction(sim, &keeper(), signers, ixs)).unwrap().len();
    let base = size(&world.sim, &ixs, &[]);
    let mut second = ixs.clone();
    second[3].accounts[0] = ws(opener().pubkey());
    let mut last = second[4].clone();
    last.accounts[13] = ws(opener().pubkey());
    second[4] = last;
    let with_second = size(&world.sim, &second, &[&opener()]);
    let mut bare = world.clone();
    bare.sim.forget_lookup_tables();
    let row = s.sequence("size with and without the lookup table", "The transaction fits one packet with one signature, and still with a separate payer; without the table it does not", |steps| {
        steps.check(base <= 1_232, &format!("{base} bytes with one signature"));
        steps.check(with_second <= 1_232, &format!("{with_second} bytes when another wallet pays the fee"));
        steps.check(size(&bare.sim, &ixs, &[]) > 1_232, "above 1,232 bytes without the lookup table");
    });
    row.metric("transactionBytes", base as u64).metric("transactionBytesWithSecondSigner", with_second as u64);
}
