// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The pool price program, compiled, in the simulator: real accounts, a big-integer model, every refusal, the
//! sampling rules. `PERPUP_PRICE_ELF` names it.

mod price {
    pub mod world;
    mod arithmetic;
    mod init;
    mod pyth;
    mod rules;
}
