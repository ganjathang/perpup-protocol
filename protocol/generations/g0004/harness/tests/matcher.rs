// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The pool's matcher: the compiled program against the client's rule on many inputs, and in trades of the pinned
//! Core.
//!
//! PERPUP_CORE_ELF and PERPUP_MATCHER_ELF name the two programs. The cases come from `node client/quote-cases.mjs`.

#[allow(dead_code)]
#[path = "agreement/lean.rs"]
mod lean;
#[path = "matcher/cases.rs"]
mod cases;
#[path = "matcher/adding.rs"]
mod adding;
#[path = "matcher/exits.rs"]
mod exits;
#[path = "matcher/funding.rs"]
mod funding;
#[path = "matcher/limits.rs"]
mod limits;
// The comparison reads only a part of each.
#[allow(dead_code)]
#[path = "wallet/model.rs"]
mod model;
#[path = "matcher/compiled.rs"]
mod compiled;
#[path = "matcher/settlement.rs"]
mod settlement;
#[path = "matcher/splits.rs"]
mod splits;
#[path = "matcher/wallet.rs"]
mod wallet;
#[path = "matcher/world.rs"]
mod world;

/// Matchers with one branch of the rule for reducing fills changed (`sources/testing/faults.mjs`): each gives for one
/// look what `exits::a_reducing_fill_takes_the_look_of_its_slot` expects another answer to.
#[test]
fn faulty_reducing_rules_are_caught() {
    use world::{World, MARK, MATCHER};
    // (the change, the look's price, its age, the sale's price on the changed build)
    for (name, look, ago, wrong) in [
        ("look_wait", MARK - 5_000, 1, MARK - 3_000),
        ("look_worse", MARK - 5_000, 0, MARK - 3_000),
        ("look_window", MARK - 5_000, 150, MARK - 3_000),
        ("look_slot", MARK - 5_000, 1, MARK - 8_000),
    ] {
        println!("[changed build] {name}");
        let path = format!("{}/fault_{name}.so", std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory"));
        let (mut w, ann) = World::with_a_position();
        w.look(look, ago);
        let right = w.closing_price(&ann);
        assert_ne!(right.as_ref().ok(), Some(&wrong), "{name}: the scenario does not tell the two apart");
        w.svm.add_program(MATCHER, &std::fs::read(path).unwrap()).unwrap();
        assert_eq!(w.closing_price(&ann), Ok(wrong), "{name}");
        println!("[caught] {name}");
    }
}

/// Matchers that price a fill that adds by another rule: each answers one quote otherwise than the built one.
#[test]
fn faulty_adding_rules_are_caught() {
    use world::{buy, sell, Ask, World, MARK, MATCHER, ONE, WORKING};
    const FAR: u64 = 5_000;
    // so high that Core's band ends above the highest price
    const HIGH: u64 = 900_000_000_000;
    // (the change, the market's mark, what stands in for the check, the fill)
    type Case = (&'static str, u64, fn(&mut World), Ask);
    let cases: [Case; 6] = [
        ("adding_follower", MARK, |w| { w.follow(MARK + FAR); w.look(MARK, 0) }, buy(10 * ONE)),
        ("adding_look", MARK, |w| w.look(MARK + FAR, 0), buy(10 * ONE)),
        ("adding_window", MARK, |w| { w.look(MARK, 0); w.window(MARK + FAR, MARK) }, buy(10 * ONE)),
        ("window_side", MARK, |w| { w.look(MARK, 0); w.window(MARK, MARK - FAR) }, sell(10 * ONE)),
        ("window_expiry", MARK, |w| { w.look(MARK, 100); w.window(MARK + FAR, MARK) }, buy(10 * ONE)),
        ("window_room", HIGH, |w| { w.look(HIGH, 0); w.window(HIGH + HIGH / 10, HIGH) }, buy(100)),
    ];
    for (name, mark, set, ask) in cases {
        println!("[changed build] {name}");
        let path = format!("{}/fault_{name}.so", std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory"));
        let mut w = World::at(mark, 1_500 * ONE, WORKING);
        let ann = w.owner(5_000 * ONE);
        set(&mut w);
        let right = w.quoted(&ann, ask.clone());
        assert!(right.is_ok(), "{name}: {right:?}");
        w.svm.add_program(MATCHER, &std::fs::read(path).unwrap()).unwrap();
        assert_ne!(w.quoted(&ann, ask), right, "{name}");
        println!("[caught] {name}");
    }
}

/// The seven data bytes behind `Init`'s op are zero: a context is not set up beside any other value there.
#[test]
fn an_init_with_a_byte_behind_the_op_is_refused() {
    use solana_instruction::{AccountMeta, Instruction};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use world::{init_data, World, MATCHER, ONE, WORKING};
    let mut w = World::new(1_500 * ONE, WORKING);
    let portfolio = solana_address::Address::new_unique();
    let start = w.svm.clone();
    let init = |w: &mut World, at: usize| {
        let context = Keypair::new();
        let create = w.create(context.pubkey(), 232, MATCHER);
        let mut data = init_data(portfolio, 7, WORKING);
        data[at] ^= 1;
        let init = Instruction { program_id: MATCHER, accounts: vec![AccountMeta::new(context.pubkey(), true)], data };
        w.send(&[create, init], &[&context])
    };
    for at in 1..8 {
        let error = init(&mut w, at).expect_err("a byte behind the op is not zero");
        assert!(error.contains("InvalidInstructionData"), "byte {at}: {error}");
    }
    println!("[changed build] init_head");
    let path = format!("{}/fault_init_head.so", std::env::var("HARNESS_FAULTS").expect("HARNESS_FAULTS names no directory"));
    w.svm = start;
    w.svm.add_program(MATCHER, &std::fs::read(path).unwrap()).unwrap();
    init(&mut w, 7).expect("the changed build takes it");
    println!("[caught] init_head");
}
