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
