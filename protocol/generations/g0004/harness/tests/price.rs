// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The pool price program, compiled, in the simulator: real accounts, a big-integer model, every refusal, the
//! sampling rules, the real Adapter and Core, and replays. `PERPUP_PRICE_ELF` names it.

mod price {
    #[allow(dead_code)]
    #[path = "../agreement/lean.rs"]
    mod lean;
    pub mod world;
    mod arithmetic;
    mod client;
    mod clmm;
    mod dammv2;
    mod cpmm;
    mod identity;
    mod history;
    mod init;
    mod market;
    mod depth;
    mod dlmm;
    mod pyth;
    mod replay;
    mod rules;
    mod pump;
    mod whirl;
}

include!("price/faults.rs");
