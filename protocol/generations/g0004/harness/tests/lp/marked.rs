// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A fill that adds to the pool's position needs a `CheckMark` of its slot at its mark; a fill that reduces needs none
// after no recent look.

impl World {
    /// Changes one word of the pool's price account, as a later look of the price program would.
    fn set_price_word(&mut self, p: &Pool, at: usize, value: u64) {
        let mut data = self.data(p.price());
        data[at..at + 8].copy_from_slice(&value.to_le_bytes());
        self.put_price(p.price(), data);
    }
    fn packet_of(&mut self, p: &Pool, user: &str, buys: bool, quantity: u64) -> Vec<Instruction> {
        for k in [p.portfolio, portfolio_of(user)] { self.refresh(p, k); }
        [compute_limit(1_400_000)].into_iter().chain(self.checks_mark(p)).chain([self.ix_trade(p, user, buys, false, quantity)]).collect()
    }
    #[track_caller]
    fn not_checked(&self, user: &str, ixs: &[Instruction]) {
        let out = send(&mut self.clone(), &[&wallet(user)], ixs);
        assert!(out.matches(&Expect::Code("Matcher", 1701)), "expected Matcher 1701, got {} from {}", out.error, out.program);
        assert!(out.changed.is_empty(), "a refusal changes nothing");
    }
    /// The price of the matcher's last fill.
    fn filled_at(&self, p: &Pool) -> u64 { self.u(p.matcher, 16) }
    /// The same adding fill on a copy, after `change`; the price it is filled at, or the refusal.
    fn adds(&self, p: &Pool, user: &str, buys: bool, quantity: u64, change: impl FnOnce(&mut World)) -> Result<u64, String> {
        let mut world = self.clone();
        // the change comes after the packet's own look
        let ixs = world.packet_of(p, user, buys, quantity);
        change(&mut world);
        let out = send(&mut world, &[&wallet(user)], &ixs);
        if out.accepted { Ok(world.filled_at(p)) } else { Err(format!("{} {}", out.program, out.error)) }
    }
}

fn marked() -> (World, Pool, u64) {
    let (mut world, p) = World::graduated();
    for user in ["alice", "bob"] { world.trader(user, 100 * USDC); }
    world.pass(4);
    world.priced_round(&p);
    let quantity = world.capacity(&p) / 16;
    (world, p, quantity)
}

#[test]
fn an_adding_fill_needs_the_check_of_its_slot_and_mark() {
    let (mut world, p, quantity) = marked();
    for k in [p.portfolio, portfolio_of("alice")] { world.refresh(&p, k); }
    let alone = [compute_limit(1_400_000), world.ix_trade(&p, "alice", true, false, quantity)];
    world.not_checked("alice", &alone);
    // The check of an earlier slot says nothing about this one.
    let mut late = world.clone();
    let checks = late.checks_mark(&p);
    late.must(&checks, &[]);
    assert_eq!(late.u(p.matcher, 40), late.mark(&p), "the check recorded the mark");
    late.pass(1);
    late.not_checked("alice", &alone);
    // Nor the check of another mark.
    let mut other = world.clone();
    let checks = other.checks_mark(&p);
    other.must(&checks, &[]);
    let mut context = other.data(p.matcher);
    context[40..48].copy_from_slice(&(other.mark(&p) + 1).to_le_bytes());
    let account = Account { lamports: other.lamports(p.matcher), data: context, owner: matcher_program(), executable: false, rent_epoch: 0 };
    other.sim.set_constructed(p.matcher, account);
    other.not_checked("alice", &alone);
    // Two takers of one slot: the check of the first serves the second.
    let ixs = world.packet_of(&p, "alice", true, quantity);
    let out = send(&mut world, &[&wallet("alice")], &ixs);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    println!("[measure] checked adding fill: {} CU, {} bytes", out.cu, out.bytes);
    assert!(out.bytes <= 1_232, "{} bytes", out.bytes);
    for k in [p.portfolio, portfolio_of("bob")] { world.refresh(&p, k); }
    world.must(&[compute_limit(1_400_000), world.ix_trade(&p, "bob", true, false, quantity)], &[&wallet("bob")]);
}

/// A reducing fill asks neither a check of its mark nor a settled record. It waits while the recorded look is at most
/// 150 slots old, and takes the mark after that.
#[test]
fn a_reducing_fill_takes_the_mark_after_the_last_look_has_aged() {
    let (mut world, p, quantity) = marked();
    world.trade(&p, "alice", true, false, quantity);
    world.pass(30);
    // unsettled, never sampled, and the slot of the last look long gone
    for at in [296, 224] { world.set_price_word(&p, at, 0); }
    world.set_price_word(&p, 8, 6 << 16 | 1 << 24);
    for k in [p.portfolio, portfolio_of("alice")] { world.refresh(&p, k); }
    let close = [compute_limit(1_400_000), world.ix_trade(&p, "alice", false, true, quantity)];
    let refused = send(&mut world.clone(), &[&wallet("alice")], &close);
    assert!(!refused.accepted && refused.program == "Matcher", "{} from {}", refused.error, refused.program);
    world.pass(61);
    for k in [p.portfolio, portfolio_of("alice")] { world.refresh(&p, k); }
    world.must(&close, &[&wallet("alice")]);
    assert!(world.position(&p, portfolio_of("alice")).is_none_or(|l| l.raw == 0));
}

#[test]
fn a_record_that_is_not_settled_takes_additions_only_while_it_is_warm() {
    let (world, p, quantity) = marked();
    let run = |n: u64| move |w: &mut World| { w.set_price_word(&p, 296, 0); w.set_price_word(&p, 8, 6 << 16 | 1 << 24 | n << 32) };
    assert!(world.adds(&p, "alice", true, quantity, run(7)).is_err_and(|e| e.starts_with("Matcher")), "warming up");
    assert!(world.adds(&p, "alice", true, quantity, run(8)).is_ok(), "published without a silence");
}

#[test]
fn the_gap_widens_the_spread_of_additions_in_both_directions() {
    let (world, p, quantity) = marked();
    let mark = world.mark(&p);
    for buys in [true, false] {
        let plain = world.adds(&p, "alice", buys, quantity, |_| {}).unwrap();
        // The look was 3% from M.
        let looked = |w: &mut World| { let slot = w.now().0; w.set_price_word(&p, 224, slot << 16 | 300) };
        let mut wider = world.clone();
        // `checks_mark` in the packet writes the look's slot; the distance goes in after it.
        let ixs = wider.packet_of(&p, "alice", buys, quantity);
        looked(&mut wider);
        let out = send(&mut wider, &[&wallet("alice")], &ixs);
        assert!(out.accepted, "{}", out.error);
        let added = wider.filled_at(&p).abs_diff(mark) - plain.abs_diff(mark);
        assert!(added.abs_diff(mark * 300 / 10_000) <= mark / 10_000, "buys {buys}: {plain} {}", wider.filled_at(&p));
        // Wider than Core's band: refused.
        let far = world.adds(&p, "alice", buys, quantity, |w| w.set_price_word(&p, 16, mark * 2));
        assert!(far.is_err_and(|e| e.starts_with("Matcher")), "beyond the band");
    }
}

#[test]
fn the_check_takes_only_the_pools_own_accounts() {
    let (mut world, p, _) = marked();
    let checks = world.checks_mark(&p);
    world.must(&checks[..checks.len() - 1], &[]);
    let good = world.ix_check(&p);
    let other = price_key(site_b().mint, 1);
    let mut data = world.data(p.price());
    data[41..73].copy_from_slice(site_b().mint.as_ref());
    world.put_price(other, data);
    for (name, at, key) in [("another price account", 4, other), ("another market", 2, p.adapter), ("another portfolio", 1, portfolio_of("bob")), ("another Adapter", 3, p.matcher)] {
        let mut ix = good.clone();
        ix.accounts[at].pubkey = key;
        let out = send(&mut world.clone(), &[], &[ix]);
        assert!(!out.accepted && out.changed.is_empty(), "{name}: {}", out.error);
    }
    world.must(&[good], &[]);
}

/// The price falls at once; the record's M follows at 0.5% per sample, as the price program caps it. One taker sells
/// the most the pool takes at the moment that pays best, with the gap in the spread and with a gap of zero.
#[test]
fn replay_of_a_crash() {
    for fall in [500u64, 1_000, 3_000] {
        let (start, p, _) = marked();
        let mark = start.mark(&p);
        let spot = mark - mark * fall / 10_000;
        let quantity = start.capacity(&p);
        let mut paid = [0i128; 2];
        for (with, total) in paid.iter_mut().enumerate() {
            let mut world = start.clone();
            let mut follower = mark;
            for _ in 0..80 {
                world.pass(16);
                follower = (follower - follower * 50 / 10_000).max(spot);
                world.next_round(&p, follower);
                world.crank(&p);
                let now = world.mark(&p);
                let gap = if with == 1 { (follower.abs_diff(spot) * 10_000).div_ceil(follower) } else { 0 };
                // The record of the case without the gap says that spot stands on M.
                let filled = world.adds(&p, "alice", false, quantity, |w| {
                    if with == 0 { w.set_price_word(&p, 16, now) } else { w.set_price_word(&p, 224, w.now().0 << 16 | gap) }
                });
                if let Ok(price) = filled {
                    *total = (*total).max((i128::from(price) - i128::from(spot)) * i128::from(quantity) / 1_000_000);
                }
                if now == spot { break; }
            }
        }
        println!("[replay] fall {fall} bps: the pool overpays at most {} without the gap and {} with it, in quote units; notional {}",
            paid[0], paid[1], u128::from(quantity) * u128::from(mark) / 1_000_000);
        assert!(paid[1] <= 0 && paid[0] > 0, "{paid:?}");
    }
}

/// The client's figure for what an adding fill pays beyond the half-spread is the one that `CheckMark` records, and it
/// gives none where the check records nothing: for the state the check meets, and ahead of the packet's own steps.
#[test]
fn the_clients_gap_is_the_one_the_check_records() {
    let (start, p, quantity) = marked();
    let mark = start.mark(&p);
    // Each case with whether the check records the mark, and the least gap it records then.
    let cases: [(&str, bool, u64); 6] = [("fresh", true, 0), ("disturbed", true, 1), ("pyth", true, 20),
        ("stepped", false, 0), ("old base time", false, 0), ("other slot", false, 0)];
    for (name, records, least) in cases {
        let mut world = start.clone();
        if name == "stepped" {
            // With a position open, a publication further from the mark than one step reaches.
            let open = world.packet_of(&p, "alice", true, quantity / 10);
            world.must(&open, &[&wallet("alice")]);
            world.next_round(&p, mark);
            world.set_price_word(&p, 73, mark + mark / 10);
        }
        let mut checks = world.checks_mark(&p);
        match name {
            "disturbed" => {
                let slot = world.now().0;
                world.set_price_word(&p, 224, slot << 16 | 300);
                world.set_price_word(&p, 16, mark + mark / 1_000 + 7);
            }
            "pyth" => {
                world.set_price_word(&p, 8, 2 | 6 << 16 | 1 << 24);
                world.set_price_word(&p, 296, 1);
            }
            "old base time" => {
                let check = checks.split_off(checks.len() - 1);
                world.must(&checks, &[]);
                let (slot, now) = world.now();
                world.clock(slot, now + 61);
                checks = check;
            }
            "other slot" => {
                let check = checks.split_off(checks.len() - 1);
                world.must(&checks, &[]);
                world.pass(1);
                let slot = world.now().0;
                world.set_price_word(&p, 224, slot << 16);
                checks = check;
            }
            _ => {}
        }
        // Ahead of the packet: only where the packet brings its own price steps.
        let ahead = (checks.len() > 1).then(|| world.told_gap(&p, true));
        world.must(&checks, &[]);
        let recorded = (world.u(p.matcher, 32) == world.now().0).then(|| world.u(p.matcher, 48));
        println!("[measure] {name}: gap {recorded:?} bps");
        assert_eq!(recorded.is_some(), records, "{name}");
        assert!(recorded.unwrap_or(least) >= least, "{name}: {recorded:?}");
        let expected = recorded.map_or("null".to_string(), |gap| gap.to_string());
        assert_eq!(world.told_gap(&p, false), expected, "{name}");
        if let Some(told) = ahead { assert_eq!(told, expected, "{name}: ahead of the price steps"); }
    }
}

impl World {
    /// The client's `additionGap` for the accounts as they stand, with `ahead` behind its `afterPriceSteps`.
    fn told_gap(&self, p: &Pool, ahead: bool) -> String {
        let (slot, now) = self.now();
        let hex = |key| self.data(key).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let script = format!(
            "import {{additionGap, afterPriceSteps, readPriceLook}} from '{client}/matcher.mjs';\
             import {{readAdapter}} from '{client}/adapter-accounts.mjs';\
             import {{readMarket}} from '{client}/core-accounts.mjs';\
             const at = hex => ({{owner: 'p', data: Buffer.from(hex, 'hex')}});\
             const clock = {{slot: {slot}n, now: {now}n}};\
             let state = {{price: readPriceLook(at('{price}').data), adapter: readAdapter(at('{adapter}'), 'p'), market: readMarket(at('{market}'), 'p')}};\
             if ({ahead}) state = afterPriceSteps(state, clock);\
             console.log(String(additionGap(state, clock, {half_spread}n)));",
            client = concat!(env!("CARGO_MANIFEST_DIR"), "/../client"), price = hex(p.price()), adapter = hex(p.adapter),
            market = hex(p.market), half_spread = self.line(p).half_spread);
        let out = std::process::Command::new("node").args(["--input-type=module", "-e", &script]).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }
}
