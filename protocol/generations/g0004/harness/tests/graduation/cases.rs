// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

const PRICE: u64 = 50_000_000;
const RESERVE: u64 = 500_000_000;
const BUFFER: u64 = 4_000_000;
const ADDRESS: u32 = 1408;
const RELEASE: u32 = 1409;
const POSITION: u32 = 1405;
const EVIDENCE: u32 = 1433;
const RESERVATION: u32 = 1450;
const CEILING: u32 = 1451;
const CAPACITY: u32 = 1452;

impl World {
    /// The terms of a graduation of mint A in the current slot.
    fn terms(&self, depth: u64) -> Terms { self.terms_of(&site_a(), depth) }
    /// The same for `site`: the capital and the buffer are what its curve pays out.
    fn terms_of(&self, site: &Site, depth: u64) -> Terms {
        let c = self.curve(site);
        let (capital, buffer) = c.pays_out(self.supply(c.key(crv::SHARES)));
        Terms { price: PRICE, depth, capital, buffer, slot: self.now().0 }
    }
    /// The graduation succeeds and leaves exactly these balances and records.
    #[track_caller]
    fn graduates(&mut self, g: &Graduation, depth: u64) -> Outcome {
        let (p, s) = (g.pool, g.pool.site);
        let (market_id, reserved, buffer_before) = (self.word(p.market, 8), self.word(p.market, 248), self.word(p.market, 392));
        let (escrow, fees, vaulted, dex_before) = (self.tokens(s.escrow()), self.tokens(s.fee_escrow()), self.tokens(vault()), self.data(dex()));
        let t = self.terms_of(&s, depth);
        // The supply of a mint is its second field.
        let shares = self.curve(&s).key(crv::SHARES);
        let supply = self.word(shares, 36);
        let out = accepted(self, &g.ixs(), &[]);
        assert_eq!(self.word(shares, 36), supply, "no share is made or burned");
        assert_eq!(self.tokens(s.escrow()), escrow - RESERVE);
        assert_eq!(self.tokens(s.fee_escrow()), fees - (t.capital - RESERVE) - t.buffer);
        assert_eq!(self.tokens(vault()), vaulted + t.capital + t.buffer);
        assert_eq!(self.data(dex()), dex_before, "a graduation does not write the DEX");
        assert_eq!(self.data(p.pool_key()), self.pool_bytes(&p, &t, market_id), "pool record");
        let mut market = self.market_bytes(&p, &t, market_id, reserved);
        put(&mut market, 392, &(buffer_before + t.buffer).to_le_bytes());
        let insurance = self.word(p.market, 368);
        put(&mut market, 368, &insurance.to_le_bytes());
        assert_eq!(self.data(p.market), market, "market");
        assert_eq!(self.data(p.portfolio), self.portfolio_bytes(&p, &t), "portfolio");
        assert_eq!(self.data(p.matcher), self.matcher_bytes(&p, &t, market_id, reserved), "matcher context");
        assert!(!self.exists(p.reserve_receiver), "the receiver is closed");
        for (escrow, mint) in [(p.deposit_escrow, quote()), (p.share_escrow, self.curve(&s).key(crv::SHARES)), (p.release_escrow, quote()), (p.fee_escrow, quote())] {
            assert_eq!(self.data(escrow), token_bytes(mint, p.key, 0));
        }
        assert_eq!(self.curve(&s).phase(), GRADUATED);
        assert!(self.sim.conserves(quote()));
        out
    }
}
impl Pool {
    fn pool_key(&self) -> Address { self.key }
}

/// A buy and the close of the same quantity against the pool.
fn trade_and_close(world: &mut World, g: &Graduation) -> (Outcome, Outcome) {
    let p = g.pool;
    let alice = world.trader("alice", p, 100_000_000);
    let quantity = world.word(p.matcher, 224) / 2;
    assert!(quantity > 0);
    let opened = alice.trades(world, true, false, quantity);
    assert_eq!(world.contracts(&p), (quantity, quantity));
    let ask = world.word(p.matcher, 16);
    assert!(ask > PRICE && ask <= PRICE + PRICE * 75 / 10_000, "a buy pays more than the mark: {ask}");
    let closed = alice.trades(world, false, true, quantity);
    assert_eq!(world.contracts(&p), (0, 0));
    assert!(world.word(p.matcher, 16) < PRICE);
    (opened, closed)
}

fn measured(label: &str, out: &Outcome) {
    let own: Vec<String> = out.units.iter().map(|(program, cu)| format!("{program} {cu}")).collect();
    println!("[measure] {label}: {} CU, {} bytes, depth {}, {}", out.cu, out.bytes, out.max_invoke_depth, own.join(", "));
}

#[test]
fn full_path_from_the_reservation_to_a_closed_trade() {
    let mut world = World::ready();
    let p = Pool::new(site_a(), 7);
    let (tokens, curve, dex_counter) = (world.tokens(vault()), world.data(site_a().key), world.word(dex(), 72));
    let ix = world.ix_reserve(&site_a(), 7);
    let out = accepted(&mut world, &[ix], &[]);
    measured("ReserveMarket", &out);
    let mut changed = out.changed.clone();
    changed.sort();
    let mut expected = vec![keeper().pubkey(), p.market, dex()];
    expected.sort();
    assert_eq!(changed, expected, "a reservation writes the market, the DEX's counter and the payer");
    assert_eq!((world.tokens(vault()), world.data(site_a().key)), (tokens, curve), "no token moved and the curve is as it was");
    assert_eq!(world.word(dex(), 72), dex_counter + 1);
    assert!(!world.exists(p.key));
    let ceiling = world.terms(2 * DEPTH).quantities().ceiling;
    assert_eq!(world.word(p.market, 248), (ceiling * 3).div_ceil(4));
    assert_eq!(world.word(p.market, 280), 0, "unpriced");
    assert_eq!(key_at(&world.data(p.market), 80), p.reward);
    assert_eq!(key_at(&world.data(p.market), 144), p.key, "the pool is the buffer's key");
    assert_eq!(key_at(&world.data(p.market), 176), keeper().pubkey(), "the rent goes back to the payer");

    world.pass(1);
    let g = world.graduation();
    let out = world.graduates(&g, 2 * DEPTH);
    measured("Publish + Graduate + FinalizeHandover", &out);
    assert!(out.bytes <= 1_232, "{}", out.bytes);
    let (opened, closed) = trade_and_close(&mut world, &g);
    measured("first trade", &opened);
    measured("closing it", &closed);
    assert!(world.sim.conserves(quote()));
}

#[test]
fn reservation_beside_the_filling_purchase() {
    let mut world = World::with_head(&[]);
    world.bound(&site_a());
    world.run(|w| step_buy(w, &site_a(), "bob", 5_000_003));
    let fill = step_buy(&mut world, &site_a(), "carol", 2 * RESERVE);
    let ixs = vec![compute_limit(1_400_000), compute_price(1_000), fill.ixs[0].clone(), world.ix_reserve(&site_a(), 7)];
    let signers: Vec<&Keypair> = fill.signers.iter().collect();
    let out = accepted(&mut world, &ixs, &signers);
    measured("filling purchase + ReserveMarket", &out);
    assert!(out.bytes <= 1_232);
}

#[test]
fn a_reservation_refuses_every_other_account() {
    let mut world = World::ready();
    world.bound(&site_b());
    // A second record of the coin's price, at an address that the offer does not name.
    let second = price_key(site_a().mint, 2);
    let record = world.data(price_key(site_a().mint, 1));
    world.put_price(second, record);
    let good = world.ix_reserve(&site_a(), 7);
    let other = world.ix_reserve(&site_b(), 7);
    let at = |i: usize, k: Address| edited(&good, |_, a| a[i].pubkey = k);
    let stranger = wallet("stranger").pubkey();
    for (name, ix, code) in [
        ("another market", at(1, other.accounts[1].pubkey), ADDRESS),
        ("the market of another number", at(1, Pool::new(site_a(), 8).market), ADDRESS),
        ("another DEX", at(2, stranger), POSITION),
        ("another quote mint", at(3, named("mint A")), POSITION),
        ("another price key", at(4, other.accounts[4].pubkey), ADDRESS),
        ("the curve of another mint", at(5, site_b().key), EVIDENCE),
        ("a release account of another size", at(6, config_key()), RELEASE),
        ("the price account of another mint", at(7, price_key(site_b().mint, 1)), EVIDENCE),
        ("another price account of the coin", at(7, second), EVIDENCE),
        ("an account that is no price account", at(7, round_key(site_a().mint)), EVIDENCE),
        ("another Core", at(8, adapter_program()), POSITION),
        ("another system program", at(9, TOKEN), POSITION),
    ] {
        let out = refused(&world, &[ix], &[], "Wrapper", code);
        assert!(out.calls.is_empty(), "{name}: refused before any call");
    }
    let ix = world.ix_reserve(&site_a(), 7);
    accepted(&mut world, &[ix], &[]);
    let again = world.ix_reserve(&site_a(), 7);
    refused(&world, &[again], &[], "Wrapper", ADDRESS);
    let next = world.ix_reserve(&site_a(), 8);
    accepted(&mut world, &[next], &[]);
    let max = world.ix_reserve(&site_a(), u64::MAX);
    accepted(&mut world, &[max], &[]);
}

#[test]
fn a_reservation_needs_a_bound_curve_and_a_ceiling() {
    let mut world = World::with_head(&[]);
    world.run(step_open);
    world.round_at(&site_a(), 5_000_000);
    world.publish(&site_a());
    refused(&world, &[world.ix_reserve(&site_a(), 7)], &[], "Wrapper", RELEASE);
    world.run(|w| step_buy(w, &site_a(), "alice", 10_000_000));
}

#[test]
fn the_second_step_needs_a_later_slot() {
    let mut world = World::ready();
    let reserve = world.ix_reserve(&site_a(), 7);
    let g = world.graduation();
    let both: Vec<Instruction> = [compute_limit(1_400_000), reserve.clone(), g.graduate.clone(), g.finalize.clone()].to_vec();
    let out = send(&mut world.clone(), &[], &both);
    assert!(!out.accepted && out.changed.is_empty(), "one transaction cannot do both steps: {}", out.error);
    accepted(&mut world, &[reserve], &[]);
    let out = refused(&world, &g.ixs(), &[], "Wrapper", RESERVATION);
    assert!(out.calls.iter().all(|c| c == "Price" || c == "Token"), "refused before the Wrapper calls anything: {:?}", out.calls);
    world.pass(1);
    let g = world.graduation();
    world.graduates(&g, 2 * DEPTH);
}

#[test]
fn stale_missing_or_newer_evidence_moves_nothing() {
    let mut world = World::reserved();
    let g = world.graduation();
    let mut without = g.clone();
    // Old: past the slot bound of the policy.
    let mut stale = world.clone();
    // and past its 60 seconds
    for _ in 0..2 { stale.pass(61.max(generation_4_harness::seconds_of(144) + 1)); }
    let out = refused(&stale, &without.ixs(), &[], "Wrapper", EVIDENCE);
    assert!(out.calls.is_empty());
    // Missing: a price account of another mint.
    let mut other = without.clone();
    other.graduate.accounts[18].pubkey = price_key(site_b().mint, 1);
    refused(&world, &other.ixs(), &[], "Wrapper", EVIDENCE);
    // After the refusals the curve still pays a sale once it is reopened.
    world.pass(600);
    world.run(|w| step_reopen(w, &site_a()));
    world.run(|w| step_sell(w, &site_a(), "alice", 1_000_000, false));
}

#[test]
fn strangers_cannot_block_the_graduation() {
    let mut world = World::reserved();
    let p = Pool::new(site_a(), 7);
    // Lamports at every address the graduation creates, and at the reward address.
    for to in [p.key, p.adapter, p.portfolio, p.matcher, p.reserve_receiver, p.deposit_escrow, p.share_escrow, p.release_escrow, p.fee_escrow, p.market, p.reward] {
        world.must(&[ix_lamports(to, 3_000_000)], &[&opener()]);
    }
    // Tokens into the vault and a deposit into the reserved market's buffer and insurance pots.
    world.must(&[ix_token_transfer("bob", quote_of("bob"), vault(), 12_345)], &[&wallet("bob")]);
    for op in [24u8, 8] {
        let pot = Instruction { program_id: core(), data: [&[op][..], &777u64.to_le_bytes()].concat(),
            accounts: vec![r(dex()), w(p.market), rs(wallet("bob").pubkey()), w(quote_of("bob")), r(quote()), w(vault()), r(TOKEN)] };
        world.must(&[pot], &[&wallet("bob")]);
    }
    // Other markets: another pool's reservations.
    world.bound(&site_b());
    for number in [7, 8, 9] {
        world.must(&[ix_lamports(Pool::new(site_b(), number).market, 1_000_000)], &[&opener()]);
        let ix = world.ix_reserve(&site_b(), number);
        world.must(&[ix], &[]);
    }
    world.pass(1);
    world.round_at(&site_a(), 5_000_000);
    let g = world.graduation();
    let mut foreign = g.clone();
    foreign.graduate.accounts[12].pubkey = Pool::new(site_b(), 7).market;
    refused(&world, &foreign.ixs(), &[], "Wrapper", ADDRESS);
    world.graduates(&g, 2 * DEPTH);
    assert_eq!(world.word(p.market, 392), BUFFER + 777, "a stranger's deposit stays apart");
    trade_and_close(&mut world, &g);
}

#[test]
fn a_wound_down_reservation_is_replaced_by_the_next_number() {
    let mut world = World::reserved();
    let (slot, now) = world.now();
    world.clock(slot + 9_001, now + generation_4_harness::seconds_of(9_001));
    let p = Pool::new(site_a(), 7);
    world.must(&[Instruction { program_id: core(), accounts: vec![w(p.market)], data: vec![14] }], &[]);
    world.round_at(&site_a(), 5_000_000);
    refused(&world, &world.graduation().ixs(), &[], "Wrapper", RESERVATION);
    let ix = world.ix_reserve(&site_a(), 8);
    accepted(&mut world, &[ix], &[]);
    world.pass(1);
    let g = world.graduation_of(site_a(), 8);
    world.graduates(&g, 2 * DEPTH);
}

#[test]
fn of_two_reservations_and_two_graduations_one_wins() {
    let mut world = World::reserved();
    let second = world.ix_reserve(&site_a(), 8);
    accepted(&mut world, &[second], &[]);
    world.pass(1);
    let (first, other) = (world.graduation_of(site_a(), 8), world.graduation());
    world.graduates(&first, 2 * DEPTH);
    let out = send(&mut world.clone(), &[], &other.ixs());
    assert!(!out.accepted && out.changed.is_empty(), "the second graduation: {}", out.error);
    assert_eq!(world.word(Pool::new(site_a(), 7).market, 280), 0, "the other reservation stays unpriced");
}

#[test]
fn nobody_graduates_and_a_later_curve_does() {
    let mut world = World::reserved();
    world.pass(600);
    world.run(|w| step_reopen(w, &site_a()));
    for user in ["bob", "carol", "alice"] {
        let shares = world.tokens(shares_of(user, world.curve(&site_a()).key(crv::SHARES)));
        world.run(|w| step_sell(w, &site_a(), user, shares, false));
    }
    assert_eq!(world.curve(&site_a()).u(crv::RESERVE), 0);
    // The curve restarted and is filled again; the old reservation serves while its ceiling fits.
    world.run(|w| step_buy(w, &site_a(), "alice", 10_000_000));
    world.complete(&site_a());
    world.round_at(&site_a(), 5_000_000);
    let g = world.graduation();
    world.graduates(&g, 2 * DEPTH);
}

/// Another price account of the same mint with the same record, and the reserved one while it is not settled.
fn foreign_and_unsettled(world: &World) -> [(World, Graduation); 2] {
    let (reserved, second) = (price_key(site_a().mint, 1), price_key(site_a().mint, 2));
    let mut other = world.clone();
    let data = other.data(reserved);
    other.put_price(second, data);
    let mut foreign = other.graduation();
    foreign.graduate.accounts[18].pubkey = second;
    foreign.finalize.accounts[3].pubkey = second;
    let mut unsettled = world.clone();
    let mut data = unsettled.data(reserved);
    data[296..304].copy_from_slice(&0u64.to_le_bytes());
    unsettled.put_price(reserved, data);
    let g = unsettled.graduation();
    [(other, foreign), (unsettled, g)]
}

#[test]
fn a_market_starts_only_on_the_reserved_and_settled_price() {
    for (world, g) in foreign_and_unsettled(&World::reserved()) {
        refused(&world, &g.ixs(), &[], "Wrapper", EVIDENCE);
    }
}

/// What the Register record copies comes from a market and a portfolio of the program that holds the DEX, each with the
/// length and the mark of its kind, and the unit is the price account's. Each is required on its own, and the Verifier asks
/// for the two at the pool's addresses.
#[test]
fn a_market_starts_only_with_a_market_and_a_portfolio_of_the_dex() {
    let world = World::reserved();
    let g = world.graduation();
    let mut started = world.clone();
    accepted(&mut started, &g.ixs(), &[]);
    let stand_in = named("stand-in");
    for (position, real) in [(17, g.pool.market), (18, g.pool.portfolio)] {
        let good = started.sim.get_account(&real).unwrap();
        let refuses = |change: fn(&mut Account), program: &'static str, code: u32| {
            let (mut other, mut account, mut changed) = (world.clone(), good.clone(), g.clone());
            change(&mut account);
            other.sim.set_constructed(stand_in, account);
            changed.finalize.accounts[position].pubkey = stand_in;
            refused(&other, &changed.ixs(), &[], program, code);
        };
        refuses(|a| a.owner = wrapper(), "Curve", 1195);
        refuses(|a| { a.data.pop(); }, "Curve", 1195);
        refuses(|a| a.data[0] ^= 1, "Curve", 1195);
        refuses(|_| {}, "Verifier", if position == 17 { 1302 } else { 1314 });
    }
    let mut unit = g.clone();
    unit.finalize.data[9] ^= 3;
    refused(&world, &unit.ixs(), &[], "Curve", 1121);
}

#[test]
fn faulty_wrappers_cannot_graduate() {
    for (fault, program, code) in [
        ("risk_high", "Verifier", 1580), ("risk_low", "Verifier", 1580), ("base_high", "Verifier", 1581), ("base_low", "Verifier", 1581),
        ("max_high", "Verifier", 1582), ("max_low", "Verifier", 1582), ("capital", "Wrapper", 1410), ("buffer", "Wrapper", 1410),
    ] {
        let path = changed_build(fault);
        let world = World::reserved_with(&[("WRAPPER", &path)]);
        let out = send(&mut world.clone(), &[], &world.graduation().ixs());
        caught_by_refusal(fault, &out, program, code);
    }
    // Without the Wrapper's own check of the price account the Curve still refuses, and without that of "settled" the Verifier.
    for (fault, which, program, code) in [("price_binding", 0, "Curve", 1121), ("unsettled", 1, "Verifier", 1361)] {
        let path = changed_build(fault);
        let [first, second] = foreign_and_unsettled(&World::reserved_with(&[("WRAPPER", &path)]));
        let (world, g) = if which == 0 { first } else { second };
        caught_by_refusal(fault, &send(&mut world.clone(), &[], &g.ixs()), program, code);
    }
    // The Wrapper's ceiling check widened: the Verifier's own bound still holds.
    let path = changed_build("ceiling");
    let mut world = World::reserved_with(&[("WRAPPER", &path)]);
    world.pass(1);
    // The price has risen so that the ceiling lies under the reserved one.
    world.round_at(&site_a(), 7_000_000);
    caught_by_refusal("ceiling", &send(&mut world.clone(), &[], &world.graduation().ixs()), "Verifier", 1360);
}

/// The record at `key` as a Pyth source leaves it: the age and confidence limits in place of the sampling
/// parameters, no run and no looks.
fn as_pyth(world: &mut World, key: Address, max_age: u64) {
    let mut data = world.data(key);
    data[8] = 2;
    data[12..16].fill(0);
    data[109..117].copy_from_slice(&max_age.to_le_bytes());
    data[117..125].copy_from_slice(&500u64.to_le_bytes());
    data[224..232].fill(0);
    world.put_price(key, data);
}

#[test]
fn a_market_starts_and_trades_on_a_pyth_record() {
    let mut world = World::reserved();
    let key = price_key(site_a().mint, 1);
    as_pyth(&mut world, key, 120);
    let g = world.graduation_of(site_a(), 7);
    let out = send(&mut world, &[], &g.ixs());
    assert!(out.accepted, "{}", out.error);
    let (quantity, p) = (world.word(g.pool.matcher, 224) / 2, g.pool);
    let alice = world.trader("alice", p, 100_000_000);
    alice.trades(&mut world, true, false, quantity);
    assert_eq!(world.contracts(&p), (quantity, quantity));
    alice.trades(&mut world, false, true, quantity);
    assert_eq!(world.contracts(&p), (0, 0));
}

#[test]
fn a_market_does_not_start_on_other_parameters() {
    let key = price_key(site_a().mint, 1);
    let mut sampled = World::reserved();
    let mut data = sampled.data(key);
    data[109] ^= 1;
    sampled.put_price(key, data);
    let mut pyth = World::reserved();
    as_pyth(&mut pyth, key, 121);
    for world in [sampled, pyth] {
        let g = world.graduation_of(site_a(), 7);
        refused(&world, &g.ixs(), &[], "Wrapper", EVIDENCE);
    }
}
