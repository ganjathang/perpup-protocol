// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A full curve that was opened again starts its market once it is full again. Whoever pays the last purchase can put it
// and the start into one transaction, so that no sale comes between them.

/// A few share atoms are sold from the full curve. The start alone is refused; with Bob's purchase in front it goes
/// through, and Bob pays for both.
#[test]
fn a_reopened_curve_starts_with_the_purchase_in_the_same_transaction() {
    let site = site_a();
    let mut world = World::reserved();
    world.pass(600);
    world.round_at(&site, 5_000_000, DEPTH);
    let ixs = [ix_reopen(&site), ix_sell(&world, &site, "alice", 1 << 20, false)];
    world.must(&ixs, &[&wallet("alice")]);
    let g = world.graduation();
    let alone = send(&mut world.clone(), &[], &g.ixs());
    assert!(!alone.accepted, "the curve is below its target");
    // What the purchase takes and gives, and one atom inside and outside of each signed limit.
    const SPEND: u64 = 5_586;
    const SHARES: u64 = 1_048_420;
    let reopened = world.clone();
    let packet = |most, least| {
        let buy = Buy { most, least, ..Buy::now(&reopened, &site, 1_000_000) };
        let mut ixs = g.ixs();
        ixs.insert(ixs.len() - 2, ix_buy_as(&reopened, &site, "bob", &buy));
        for ix in &mut ixs { for account in &mut ix.accounts { if account.pubkey == keeper().pubkey() { account.pubkey = wallet("bob").pubkey(); } } }
        ixs
    };
    for (most, least) in [(SPEND - 1, SHARES), (SPEND, SHARES + 1)] {
        let refused = send_by(&mut world.clone(), &wallet("bob"), &[], &packet(most, least));
        assert!(!refused.accepted, "{most} {least}");
    }
    for (most, least) in [(SPEND, SHARES), (SPEND + 1, SHARES - 1)] {
        let taken = send_by(&mut world.clone(), &wallet("bob"), &[], &packet(most, least));
        assert!(taken.accepted, "{most} {least}: {} {}", taken.error, taken.program);
    }
    let mint = world.curve(&site).key(crv::SHARES);
    let held = |w: &World| if w.exists(shares_of("bob", mint)) { w.tokens(shares_of("bob", mint)) } else { 0 };
    let before: Vec<u64> = ["alice", "bob"].map(|u| world.tokens(quote_of(u))).to_vec();
    let shares = held(&world);
    let out = send_by(&mut world, &wallet("bob"), &[], &packet(SPEND, SHARES));
    assert!(out.accepted, "{} {}", out.error, out.program);
    let after: Vec<u64> = ["alice", "bob"].map(|u| world.tokens(quote_of(u))).to_vec();
    assert_eq!((before[1] - after[1], held(&world) - shares), (SPEND, SHARES));
    println!("[measure] purchase and start: {} bytes, {} CU", out.bytes, out.cu);
    println!("[balances] purchase and start: Alice {}, Bob {}", after[0] as i64 - before[0] as i64, after[1] as i64 - before[1] as i64);
    assert!(out.bytes <= 1_232, "{}", out.bytes);
    assert_eq!(after[0], before[0]);
}
