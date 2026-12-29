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
    let mut ixs = g.ixs();
    ixs.insert(ixs.len() - 2, ix_buy(&world, &site, "bob", 1_000_000));
    for ix in &mut ixs { for account in &mut ix.accounts { if account.pubkey == keeper().pubkey() { account.pubkey = wallet("bob").pubkey(); } } }
    let before: Vec<u64> = ["alice", "bob"].map(|u| world.tokens(quote_of(u))).to_vec();
    let out = send_by(&mut world, &wallet("bob"), &[], &ixs);
    assert!(out.accepted, "{} {}", out.error, out.program);
    let after: Vec<u64> = ["alice", "bob"].map(|u| world.tokens(quote_of(u))).to_vec();
    println!("[measure] purchase and start: {} bytes, {} CU", out.bytes, out.cu);
    println!("[balances] purchase and start: Alice {}, Bob {}", after[0] as i64 - before[0] as i64, after[1] as i64 - before[1] as i64);
    assert!(out.bytes <= 1_232, "{}", out.bytes);
    assert!(after[0] == before[0] && after[1] < before[1]);
}
