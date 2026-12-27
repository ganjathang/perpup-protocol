// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The matcher's rule as these suites compute it, without the program or the client: capacity, the price line and
//! Core's money for one fill. Money in millionths, contracts in millionths.

const UNIT: u128 = 1_000_000;

/// The settings that `Init` wrote, read from the matcher's account.
#[derive(Clone, Copy)]
pub struct Line {
    pub depth: u64,
    pub half_spread: u64,
    pub skew: u64,
    pub slope: u64,
    pub max_oi: u64,
    pub base: u64,
}

impl Line {
    pub fn read(context: &[u8]) -> Self {
        let at = |o: usize| u64::from_le_bytes(context[o..o + 8].try_into().unwrap());
        Line { depth: at(184), half_spread: at(192), skew: at(200), slope: at(208), max_oi: at(216), base: at(224) }
    }

    /// Contracts whose notional is a fifteenth of the pool's money or of the depth risk.
    pub fn capacity(&self, money: u64, mark: u64) -> u64 {
        u64::try_from(u128::from(money.min(self.depth)) * UNIT / (15 * u128::from(mark))).unwrap()
    }

    /// How far fills that add may take the pool that has `money`.
    pub fn limit(&self, money: u64, mark: u64) -> u64 { (2 * self.capacity(money, mark)).min(self.max_oi) }

    /// Up to where its price line rises gently.
    pub fn knee(&self, money: u64, mark: u64) -> u64 { self.capacity(money, mark).min(self.max_oi / 2) }

    /// The distance from the mark of a fill that takes the pool from `held` to `held + size`, rounded up once.
    pub fn distance(&self, mark: u64, knee: u64, held: u64, size: u64) -> u64 {
        let [c, w, h, n] = [knee, knee.max(self.base), held, size].map(u128::from);
        let [spread, skew, slope] = [self.half_spread, self.skew, self.slope].map(u128::from);
        let (from, to) = (h.min(c), (h + n).min(c));
        let (above0, above1) = (h - from, h + n - to);
        let low = 2 * c * spread * (to - from) + skew * (to * to - from * from);
        let high = 2 * w * (spread + skew) * (above1 - above0) + slope * (above1 * above1 - above0 * above0);
        let number = u128::from(mark) * (low * w + high * c);
        u64::try_from(number.div_ceil(2 * c * w * n * 10_000)).unwrap()
    }
}

/// What the taker of a fill pays for a price away from the mark.
pub fn difference(quantity: u64, price: u64, mark: u64) -> u64 {
    u64::try_from((u128::from(quantity) * u128::from(price.abs_diff(mark))).div_ceil(UNIT)).unwrap()
}

/// Core's trading fee on contracts that are opened or taken over.
pub fn fee(quantity: u64, mark: u64, bps: u64) -> u64 {
    let value = (u128::from(quantity) * u128::from(mark)).div_ceil(UNIT);
    u64::try_from((value * u128::from(bps)).div_ceil(10_000)).unwrap()
}
