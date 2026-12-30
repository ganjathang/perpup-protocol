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
