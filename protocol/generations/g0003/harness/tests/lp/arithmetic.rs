// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP-ARITHMETIC: LpMath and LpRules as compiled, against the reference and against tables written
// from the specification. Each case runs one function on fixed-seed inputs of every length.

/// Runs one function of the test program. The answer is three words.
fn compute(world: &mut World, which: u8, words: &[u64]) -> ([u64; 3], u64) {
    let mut data = vec![which];
    for i in 0..7 { data.extend(words.get(i).unwrap_or(&0).to_le_bytes()); }
    let ix = Instruction { program_id: arithmetic(), accounts: vec![AccountMeta::new(answer(), false)], data };
    let out = send(world, &[], &[ix]);
    assert!(out.accepted, "function {which} of {words:?}: {}", out.error);
    let bytes = world.data(answer());
    ([0, 8, 16].map(|at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())), out.own_cu)
}

type Vector = (Vec<u64>, [u64; 3]);

impl Suite {
    fn vectors(&mut self, world: &mut World, name: &str, proves: &str, which: u8, vectors: Vec<Vector>) {
        let (mut wrong, mut most, count) = (vec![], 0, vectors.len());
        for (words, expected) in vectors {
            let (got, units) = compute(world, which, &words);
            most = most.max(units);
            if got != expected { wrong.push(format!("{words:?}: {got:?} instead of {expected:?}")); }
        }
        let row = self.sequence(name, proves, |steps| {
            steps.check(count > 0 && wrong.is_empty(), &format!("{count} inputs, {} differ {}", wrong.len(), wrong.first().map_or("", |w| w)).trim_end().to_string());
        });
        row.metric("inputs", count as u64).metric("mostComputeUnits", most);
    }
}

fn arithmetic_cases(s: &mut Suite) {
    s.group = "LP-ARITHMETIC";
    let world = &mut World::with_arithmetic();
    let mut numbers = Numbers(5);

    let mut vectors = vec![];
    while vectors.len() < 3_000 {
        let mut pool = numbers.pool();
        // Every second pool has a profit near the 5 % limit.
        if vectors.len() % 2 == 0 { pool.r = (pool.e / 19).saturating_add(numbers.word() % 3).saturating_sub(1); }
        let Some(value) = pool.e.checked_add(pool.r) else { continue };
        if numbers.word() % 50 == 0 { (pool.a, pool.l) = (0, 0); }
        let (amount, min_out) = (numbers.next(), if numbers.word() % 2 == 0 { 0 } else { numbers.next() });
        let expected = match pool.deposit(amount, min_out) { LpOutcome::Deposited { minted, cost } => [minted, cost, 0], _ => [0; 3] };
        vectors.push((vec![amount, min_out, pool.total(), value, pool.r], expected));
        // The same deposit with the minimum exactly at the shares, and one above.
        if expected[0] > 0 {
            vectors.push((vec![amount, expected[0], pool.total(), value, pool.r], expected));
            if let Some(above) = expected[0].checked_add(1) { vectors.push((vec![amount, above, pool.total(), value, pool.r], [0; 3])); }
        }
    }
    s.vectors(world, "shares and cost of a deposit", "mintedShares and depositCost give the table of 11.2, oversized results returned", 0, vectors);

    let mut vectors = vec![(vec![5, 100, 0, 50, 150, 0, 0], [1, 1, 0])];
    for _ in 0..3_000 {
        let pool = numbers.pool();
        let shares = numbers.up_to(pool.a);
        let paid = pool.paid_shares(shares);
        let part = |of: u64| floor(&[paid, of], &[pool.total()]).small().unwrap();
        vectors.push((vec![shares, pool.a, pool.l, pool.f, pool.e, pool.i, pool.r], [paid, part(pool.e), part(pool.r)]));
    }
    s.vectors(world, "paid shares, payment and forfeited profit of a redemption", "payableShares and shareOf give the quotients of 11.2, those beyond 128 bits included", 1, vectors);

    let mut vectors = vec![];
    for _ in 0..1_500 {
        let (total, payment) = (numbers.next().max(1), numbers.next());
        let start = numbers.up_to(total - 1);
        let lock = numbers.up_to(total - start);
        vectors.push((vec![start, lock, total, payment], [lot_part(start, lock, total, payment), 0, 0]));
    }
    s.vectors(world, "payment of a lot", "lotPayment gives the formula of 11.5", 2, vectors);

    let edges = [(0, 0), (0, 9_999), (1, 1_999), (1, 2_000), (4, 9_999), (5, 0), (MAX, 0), (MAX, 9_999)];
    let incomes: Vec<(u64, u64)> = edges.into_iter().chain((0..1_500).map(|_| (numbers.next(), numbers.word() % 10_000))).collect();
    let vectors = incomes.into_iter().map(|(income, carry)| { let (lp, treasury, next) = split_fees(income, carry); (vec![income, carry], [lp, treasury, next]) }).collect();
    s.vectors(world, "fee split", "lpFee, treasuryFee and nextCarry give the formula of 11.6", 3, vectors);

    // The table of 11.3, one line per state.
    let mut vectors = vec![];
    for bits in 0..32u64 {
        let [active, qualifies, interrupted, owner, armed] = [0, 1, 2, 3, 4].map(|i| bits >> i & 1);
        for age in [0, CANCEL_AFTER_SLOTS - 1, CANCEL_AFTER_SLOTS, RETURN_AFTER_SLOTS - 1, RETURN_AFTER_SLOTS, 9_000, EXPIRY - 1, EXPIRY, MAX] {
            let for_the_owner = if owner == 1 { 0 } else { 1437 };
            let code = match (active, qualifies, age) {
                (0, ..) => for_the_owner,
                (_, 1, EXPIRY..) => for_the_owner,
                (_, 1, OUTAGE_AFTER_SLOTS..) if interrupted == 1 => for_the_owner,
                (_, 1, _) => 1435,
                (_, _, 0..CANCEL_AFTER_SLOTS) => 1434,
                (_, _, CANCEL_AFTER_SLOTS..RETURN_AFTER_SLOTS) => if owner == 0 { 1437 } else if armed == 1 { 1438 } else { 0 },
                _ => 0,
            };
            vectors.push((vec![active, qualifies, interrupted, owner, armed, age], [code, u64::from(active == 1 && age < EXPIRY), 0]));
        }
    }
    s.vectors(world, "table of cancellations", "cancelCode gives every line of 11.3 at its boundaries, executesPriced the expiry", 4, vectors);

    let mut vectors = vec![];
    for (history, armed) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        let (now, last) = (5_000, 5_000 - OUTAGE_AFTER_SLOTS);
        for (slot, posted, candidate) in [(now, last, last), (now, last + 1, 0), (now, last, last + 1), (now, 0, now), (OUTAGE_AFTER_SLOTS - 1, 0, 0), (OUTAGE_AFTER_SLOTS, 0, 0), (10, 20, 0), (MAX, MAX - OUTAGE_AFTER_SLOTS, 0), (now, 0, 6_000)] {
            let quiet = |last: u64| u128::from(slot) >= u128::from(last) + u128::from(OUTAGE_AFTER_SLOTS);
            vectors.push((vec![history, slot, posted, armed, candidate], [u64::from(history == 1 && quiet(posted) && (armed == 0 || quiet(candidate))), 0, 0]));
        }
    }
    s.vectors(world, "publication outages", "outage gives conditions 3 and 4 of 11.3 at their boundaries", 8, vectors);

    let mut vectors = vec![];
    for (status, refused_always) in [(0, false), (1, true), (2, false), (3, true)] {
        for (slot, last, limit) in [(9_000, 0, 9_000), (9_001, 0, 9_000), (5, 10, 0), (10, 10, 0), (11, 10, 0), (MAX, 0, MAX), (MAX, 1, MAX - 2), (MAX, 0, 9_000), (SETTLE_AGE_SLOTS, 0, 9_000), (SETTLE_AGE_SLOTS + 1, 0, 9_000), (SETTLE_AGE_SLOTS + 1, 0, MAX), (100, 0, 99)] {
            let older = |limit: u64| status == 0 && u128::from(slot) > u128::from(last) + u128::from(limit);
            vectors.push((vec![status, slot, last, limit], [if refused_always || older(limit) { 1413 } else if older(SETTLE_AGE_SLOTS) { 1471 } else { 0 }, 0, 0]));
        }
    }
    s.vectors(world, "market states of a settlement", "settleCode refuses in wind-down, while the wind-down could start, and one slot beyond the age limit of the last update", 5, vectors);

    clock_vectors(s, world, &mut numbers);

    let mut vectors = vec![];
    for unit in [-9i64, -1, 0, 9, 18] {
        for distance in -2i64..=10 {
            let limit = if (0..=8).contains(&distance) { 1_000_000_000_000 / 10u64.pow(distance as u32) } else { 1 };
            for price in [1, limit, limit + 1, MAX] {
                let shown = (0..=8).contains(&distance) && price <= limit;
                vectors.push((vec![price, (unit + 128) as u64, (unit + distance + 128) as u64], [u64::from(shown), 0, 0]));
            }
        }
    }
    s.vectors(world, "references that can be shown", "showable gives the condition of 11.2 for a cancellation", 6, vectors);

    let mut vectors = vec![];
    for bits in 0..64u64 {
        let of = |bit: u64, a: u64, b: u64| if bits >> bit & 1 == 1 { a } else { b };
        let (pay, lock, forfeit, min_out, most) = (of(0, 7, 0), of(1, 3, 0), of(2, 9, 8), of(3, 7, 0), of(4, 9, 8));
        for flags in [0, 1, 4, 5] {
            let flags = flags * of(5, 1, 0);
            let back = pay < min_out || (pay == 0 && flags & 1 == 0) || forfeit > most || (lock > 0 && flags & 4 != 0);
            vectors.push((vec![pay, lock, forfeit, min_out, most, flags], [u64::from(back), 0, 0]));
        }
    }
    s.vectors(world, "redemptions that return the shares", "redemptionReturns gives the conditions of 11.2", 7, vectors);
}

/// LP-CLOCK and LP-SIGNED: slot and time zero, and the ends of the signed and the unsigned range. The
/// runner's first slot is one, so slot zero is shown here and not by an instruction.
fn clock_vectors(s: &mut Suite, world: &mut World, numbers: &mut Numbers) {
    let times = [i64::MIN, i64::MIN + 1, -61, -60, -31, -1, 0, 1, 30, 31, 60, 61, i64::MAX - 60, i64::MAX];
    let slots = [0, 1, EVIDENCE_AGE_SLOTS, EVIDENCE_AGE_SLOTS + 1, MAX - EVIDENCE_AGE_SLOTS, MAX - 1, MAX];
    let mut vectors = vec![];
    for time in times {
        for now in times {
            for (signed, slot) in [(0, 0), (0, EVIDENCE_AGE_SLOTS), (0, EVIDENCE_AGE_SLOTS + 1), (1, 0), (MAX, MAX), (MAX - EVIDENCE_AGE_SLOTS, MAX), (MAX - EVIDENCE_AGE_SLOTS - 1, MAX), (MAX, 0), (numbers.next(), numbers.next())] {
                let (age, behind) = (i128::from(now) - i128::from(time), i128::from(slot) - i128::from(signed));
                vectors.push((vec![time as u64, now as u64, signed, slot], [u64::from((-30..=60).contains(&age)), u64::from((0..=i128::from(EVIDENCE_AGE_SLOTS)).contains(&behind)), 0]));
            }
        }
    }
    s.vectors(world, "age of evidence", "timeUsable takes signed times, slotUsable slots from zero on", 9, vectors);

    let mut vectors = vec![];
    for (posted, asked) in slots.into_iter().flat_map(|a| slots.map(|b| (a, b))) {
        for (time, since) in times.into_iter().flat_map(|a| times.map(|b| (a, b))) {
            vectors.push((vec![posted, time as u64, asked, since as u64], [u64::from(posted > asked && time > since), posted.saturating_sub(asked), 0]));
        }
    }
    s.vectors(world, "rounds newer than a request", "priceQualifies compares slots unsigned and times signed; a record of a later slot has the age zero", 10, vectors);

    let mut vectors = vec![];
    for armed in [0, 1, 2] {
        for (since, now) in times.into_iter().flat_map(|a| times.map(|b| (a, b))).chain([(-1, 1_198), (-1, 1_199), (0, 1_199), (0, 1_200), (5, 1_204), (5, 1_205)]) {
            let age = i128::from(now) - i128::from(since);
            vectors.push((vec![armed, since as u64, now as u64], [u64::from(armed == 1 && (0..1_200).contains(&age)), 0, 0]));
        }
    }
    s.vectors(world, "the arming window", "limitArmed counts the 1,200 seconds between signed times", 11, vectors);
}
