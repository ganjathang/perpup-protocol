// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Simulator, provenance tracking and transaction measurement shared by the test suite and tools.

mod sim;
pub mod tx_size;

pub use sim::{runtime, Sim};
