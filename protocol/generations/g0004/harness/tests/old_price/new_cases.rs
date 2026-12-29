// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The steps of cases.rs that only this line's harness needs.

const BACK_FLAGS: u8 = ACCEPT_ZERO;

impl World {
    /// Tom has a position in the pool's market. Nothing is locked on this line.
    fn before_the_requests(&mut self, p: &Pool) -> u64 {
        self.trades(p, "tom");
        self.priced(p);
        0
    }
    fn before_the_last_shares(&mut self, _: &Pool) {}
    fn line_acts(&self, _: &Pool, _: u64) -> Vec<Act> { vec![] }
}
