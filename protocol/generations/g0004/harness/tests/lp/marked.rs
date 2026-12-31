// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A fill that adds to the pool's position needs a `CheckMark` of its slot at its mark; a fill that reduces needs none
// after no recent look.

impl World {
    /// The clock at `slot`, with the seconds that the slots up to it take.
    fn to_slot(&mut self, slot: u64) {
        let (at, now) = self.now();
        self.clock(slot, now + generation_4_harness::seconds_of(slot - at));
    }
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

fn marked() -> (World, Pool, u64) { marked_with(&[]) }

fn marked_with(replaced: &[(&str, &str)]) -> (World, Pool, u64) {
    let (mut world, p) = World::graduated_with(replaced);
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
fn a_recorded_price_beyond_the_mark_widens_additions_in_both_directions() {
    let (world, p, quantity) = marked();
    let mark = world.mark(&p);
    for buys in [true, false] {
        let plain = world.adds(&p, "alice", buys, quantity, |_| {}).unwrap();
        // 3% against the taker: the last look's price (216), or the follower (16).
        let away = if buys { mark + mark * 3 / 100 } else { mark - mark * 3 / 100 };
        for at in [216, 16] {
            let wider = world.adds(&p, "alice", buys, quantity, |w| w.set_price_word(&p, at, away)).unwrap();
            let added = wider.abs_diff(mark) - plain.abs_diff(mark);
            assert!(added.abs_diff(mark * 3 / 100) <= mark / 10_000, "buys {buys}, word {at}: {plain} {wider}");
        }
        // Wider than Core's band: refused.
        let far = if buys { mark * 2 } else { mark / 2 };
        for at in [216, 16] {
            let refused = world.adds(&p, "alice", buys, quantity, |w| w.set_price_word(&p, at, far));
            assert!(refused.is_err_and(|e| e.starts_with("Matcher")), "beyond the band");
        }
    }
}

/// One look far above the mark, recorded by a check: buys that add pay the band until its bucket and the next have passed,
/// sales are not touched and no fill is refused. A silent window counts for nothing.
#[test]
fn a_look_widens_additions_until_its_bucket_and_the_next_have_passed() {
    let (mut world, p, quantity) = marked();
    let mark = world.mark(&p);
    // early in a bucket
    world.to_slot((world.now().0 / 32 + 1) * 32);
    let paid = |world: &World, buys: bool| world.adds(&p, "alice", buys, quantity, |_| {}).unwrap().abs_diff(mark);
    let plain = [paid(&world, true), paid(&world, false)];
    let shown = world.u(p.price(), 216);
    world.set_price_word(&p, 216, 2 * mark);
    world.checked(&p);
    world.set_price_word(&p, 216, shown);
    let kept = world.u(p.matcher, 112);
    assert_eq!(kept, 2 * mark, "the check recorded the look");
    let wide = paid(&world, true);
    assert!(wide > plain[0] + mark / 10, "{wide}");
    assert_eq!(paid(&world, false), plain[1], "the other side");
    // the last slot of its bucket, the first and the last of the next one
    let bucket = world.u(p.matcher, 96) / 32;
    for slot in [32 * bucket + 31, 32 * bucket + 32, 32 * bucket + 63] {
        world.to_slot(slot);
        assert_eq!(paid(&world, true), wide, "slot {slot}");
    }
    // the one after that
    world.to_slot(32 * bucket + 64);
    assert_eq!(paid(&world, true), plain[0]);
    // a silent window: a look far above, then no check for two buckets
    world.set_price_word(&p, 216, 2 * mark);
    world.checked(&p);
    world.set_price_word(&p, 216, shown);
    world.to_slot(world.now().0 + 64);
    assert_eq!(paid(&world, true), plain[0]);
}

/// Checks that are sent one after the other in one world, over several buckets of 32 slots, with one adding fill in the
/// second. After each: the window's highest and lowest, those of the bucket before, the follower and the record's
/// follower. Returns these and the fill's distance from the mark.
fn windows(replaced: &[(&str, &str)]) -> (Vec<[u64; 6]>, u64, u64) {
    let (mut world, p, quantity) = marked_with(replaced);
    let mark = world.mark(&p);
    // two buckets after any earlier check
    let start = (world.now().0 / 32 + 3) * 32;
    let (mut seen, mut paid) = (vec![], 0);
    for (after, look) in [(0, 2 * mark), (1, mark / 2), (32, mark), (33, 3 * mark / 2), (64, mark), (128, mark)] {
        world.to_slot(start + after);
        let ixs = world.checks_mark(&p);
        world.set_price_word(&p, 216, look);
        world.must(&ixs, &[]);
        let word = |at| world.u(p.matcher, at);
        seen.push([word(112), word(120), word(128), word(136), word(104), world.u(p.price(), 16)]);
        if after == 32 {
            let ixs = world.packet_of(&p, "alice", true, quantity);
            world.must(&ixs, &[&wallet("alice")]);
            paid = world.filled_at(&p) - world.mark(&p);
        }
    }
    (seen, mark, paid)
}

#[test]
fn the_window_moves_on_from_one_check_to_the_next() {
    let (seen, mark, paid) = windows(&[]);
    let (low, high) = (mark / 2, 2 * mark);
    let kept: Vec<[u64; 4]> = seen.iter().map(|w| [w[0], w[1], w[2], w[3]]).collect();
    assert_eq!(kept, [[high, high, 0, 0], [high, low, 0, 0], [mark, mark, high, low], [3 * mark / 2, mark, high, low],
        [mark, mark, 3 * mark / 2, mark], [mark, mark, 0, 0]]);
    assert!(seen.iter().all(|w| w[4] == w[5] && w[4] != 0), "{seen:?}");
    // the look of the bucket before still widens the fill to the band
    assert!(paid > mark / 10, "{paid}");
}

/// Matchers that keep the window or the follower otherwise: each leaves another context than the built one.
#[test]
fn faulty_windows_are_caught() {
    let words = |replaced: &[(&str, &str)]| windows(replaced).0;
    let right = words(&[]);
    for name in ["window_same", "window_roll", "check_follower"] {
        println!("[changed build] {name}");
        let path = format!("{}/fault_{name}.so", std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory"));
        assert_ne!(words(&[("MATCHER", path.as_str())]), right, "{name}");
        println!("[caught] {name}");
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
/// the most the pool takes at the moment that pays best, with M and the look recorded as they are, and with both
/// standing on the mark.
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
                let (m, look) = if with == 1 { (follower, spot) } else { (now, now) };
                let filled = world.adds(&p, "alice", false, quantity, |w| {
                    w.set_price_word(&p, 16, m);
                    w.set_price_word(&p, 216, look);
                });
                if let Ok(price) = filled {
                    *total = (*total).max((i128::from(price) - i128::from(spot)) * i128::from(quantity) / 1_000_000);
                }
                if now == spot { break; }
            }
        }
        println!("[replay] fall {fall} bps: the pool overpays at most {} on the mark alone and {} on the three prices, in quote units; notional {}",
            paid[0], paid[1], u128::from(quantity) * u128::from(mark) / 1_000_000);
        assert!(paid[1] <= 0 && paid[0] > 0, "{paid:?}");
    }
}

/// What the client says a `CheckMark` records for an adding fill is what it records, and it gives nothing where the check
/// accepts no mark: for the state the check meets, and ahead of the packet's own steps.
#[test]
fn the_clients_record_is_the_one_the_check_makes() {
    let (start, p, quantity) = marked();
    let mark = start.mark(&p);
    // Each case with whether the check accepts the mark.
    let cases = [("fresh", true), ("disturbed", true), ("pyth", true), ("stepped", false), ("old base time", false),
        ("other slot", false)];
    for (name, records) in cases {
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
        let ahead = (checks.len() > 1).then(|| world.told_record(&p, true));
        world.must(&checks, &[]);
        // the Pyth addition, the follower, the look's price and its slot, and what counts of the window in that slot
        let recorded = (world.u(p.matcher, 32) == world.now().0).then(|| {
            let word = |at| world.u(p.matcher, at);
            let low = [word(120), word(136)].into_iter().filter(|w| *w != 0).min().unwrap_or(0);
            [word(48), word(104), word(88), word(96), word(112).max(word(128)), low]
        });
        println!("[measure] {name}: record {recorded:?}");
        assert_eq!(recorded.is_some(), records, "{name}");
        match (name, recorded) {
            ("pyth", Some(r)) => assert_eq!(r, [20, 0, 0, 0, 0, 0]),
            (_, Some(r)) => assert!(r[0] == 0 && r[1] != 0 && r[2] != 0 && r[3] == world.now().0 && r[4] >= r[2] && r[5] <= r[2] && r[5] != 0,
                "{name}: {r:?}"),
            _ => {}
        }
        let expected = recorded.map_or("null".to_string(), |r| r.map(|v| v.to_string()).join(" "));
        assert_eq!(world.told_record(&p, false), expected, "{name}");
        if let Some(told) = ahead { assert_eq!(told, expected, "{name}: ahead of the price steps"); }
    }
}

impl World {
    /// The client's `additionRecord` for the accounts as they stand, with `ahead` behind its `afterPriceSteps`.
    fn told_record(&self, p: &Pool, ahead: bool) -> String {
        let (slot, now) = self.now();
        let hex = |key| self.data(key).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let script = format!(
            "import {{additionRecord, afterPriceSteps, readPriceLook}} from '{client}/matcher.mjs';\
             import {{readAdapter}} from '{client}/adapter-accounts.mjs';\
             import {{readMarket}} from '{client}/core-accounts.mjs';\
             import {{readContext}} from '{client}/matcher.mjs';\
             const at = hex => ({{owner: 'p', data: Buffer.from(hex, 'hex')}});\
             const clock = {{slot: {slot}n, now: {now}n}};\
             let state = {{price: readPriceLook(at('{price}').data), adapter: readAdapter(at('{adapter}'), 'p'), market: readMarket(at('{market}'), 'p'), context: readContext(at('{context}').data)}};\
             if ({ahead}) state = afterPriceSteps(state, clock);\
             const r = additionRecord(state, clock, {half_spread}n);\
             console.log(r ? [r.gapBps, r.follower, r.lookPrice, r.lookSlot, r.high, r.low].join(' ') : 'null');",
            client = concat!(env!("CARGO_MANIFEST_DIR"), "/../client"), price = hex(p.price()), adapter = hex(p.adapter),
            market = hex(p.market), context = hex(p.matcher), half_spread = self.line(p).half_spread);
        let out = std::process::Command::new("node").args(["--input-type=module", "-e", &script]).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }
}
