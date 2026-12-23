// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP arithmetic a second time, written from INTERFACE.md sections 11, 11.2, 11.5 and 11.6 and not
// from the program: exact integers of any length, one long division, no 64-bit shortcut. Later LP
// cases take their expected amounts from here.

/// Unsigned integer, least significant word first, without leading zero words.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Big(Vec<u32>);

impl Big {
    fn of(value: u64) -> Self { Self(vec![value as u32, (value >> 32) as u32]).trimmed() }
    fn trimmed(mut self) -> Self {
        while self.0.last() == Some(&0) { self.0.pop(); }
        self
    }
    fn plus(&self, other: &Self) -> Self {
        let mut carry = 0;
        let mut out = vec![];
        for i in 0..=self.0.len().max(other.0.len()) {
            let sum = carry + u64::from(*self.0.get(i).unwrap_or(&0)) + u64::from(*other.0.get(i).unwrap_or(&0));
            out.push(sum as u32);
            carry = sum >> 32;
        }
        Self(out).trimmed()
    }
    fn times(&self, other: &Self) -> Self {
        let mut out = vec![0u32; self.0.len() + other.0.len() + 1];
        for (i, a) in self.0.iter().enumerate() {
            let mut carry = 0;
            for j in 0..=other.0.len() {
                let sum = u64::from(out[i + j]) + u64::from(*a) * u64::from(*other.0.get(j).unwrap_or(&0)) + carry;
                out[i + j] = sum as u32;
                carry = sum >> 32;
            }
        }
        Self(out).trimmed()
    }
    fn at_least(&self, other: &Self) -> bool {
        (self.0.len(), self.0.iter().rev().collect::<Vec<_>>()) >= (other.0.len(), other.0.iter().rev().collect::<Vec<_>>())
    }
    fn minus(&self, other: &Self) -> Self {
        assert!(self.at_least(other));
        let mut borrow = 0;
        let out = self.0.iter().enumerate().map(|(i, a)| {
            let difference = i64::from(*a) - i64::from(*other.0.get(i).unwrap_or(&0)) - borrow;
            borrow = i64::from(difference < 0);
            difference as u32
        }).collect();
        Self(out).trimmed()
    }
    /// Quotient and remainder, one binary digit at a time.
    fn divided(&self, by: &Self) -> (Self, Self) {
        assert!(!by.0.is_empty(), "division by zero");
        let (mut quotient, mut rest) = (Self(vec![]), Self(vec![]));
        for bit in (0..self.0.len() * 32).rev() {
            let digit = Self::of(u64::from(self.0[bit / 32] >> (bit % 32) & 1));
            rest = rest.plus(&rest).plus(&digit);
            quotient = quotient.plus(&quotient);
            if rest.at_least(by) {
                rest = rest.minus(by);
                quotient = quotient.plus(&Self::of(1));
            }
        }
        (quotient, rest)
    }
    /// `None` when the value does not fit 64 bits.
    fn small(&self) -> Option<u64> {
        (self.0.len() <= 2).then(|| self.0.iter().rev().fold(0, |value, word| value << 32 | u64::from(*word)))
    }
}

fn product(factors: &[u64]) -> Big { factors.iter().fold(Big::of(1), |value, factor| value.times(&Big::of(*factor))) }
/// `floor(product of a / product of b)`.
fn floor(a: &[u64], b: &[u64]) -> Big { product(a).divided(&product(b)).0 }
fn ceil(a: &[u64], b: &[u64]) -> Big {
    let (quotient, rest) = product(a).divided(&product(b));
    if rest.0.is_empty() { quotient } else { quotient.plus(&Big::of(1)) }
}

/// Pool values after the fee settlement, named as in section 11: `a` ordinary supply, `l` locked
/// shares, `f` free capital, `e` equity, `i` initial margin, `r` pending profit.
#[derive(Clone, Copy, Debug)]
struct PoolValues { a: u64, l: u64, f: u64, e: u64, i: u64, r: u64 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LpOutcome {
    /// The asset goes back unchanged.
    Returned,
    Deposited { minted: u64, cost: u64 },
    Redeemed { pay: u64, lock: u64, forfeit: u64 },
}

const ACCEPT_ZERO: u8 = 1;
const NO_LOCK: u8 = 4;

impl PoolValues {
    fn total(&self) -> u64 { self.a.checked_add(self.l).expect("supply and locked shares fit") }
    fn available(&self) -> u64 {
        if self.i > self.e / 5 { 0 } else { self.f.min(self.e - 5 * self.i) }
    }
    /// 11.2, the table of a deposit.
    fn deposit(&self, amount: u64, min_out: u64) -> LpOutcome {
        let value = Big::of(self.e).plus(&Big::of(self.r));
        let total = Big::of(self.total());
        // R above 5 % of E + R, without a rounded limit.
        let too_much_profit = !value.at_least(&product(&[20, self.r]));
        if total.0.is_empty() || value.0.is_empty() || too_much_profit { return LpOutcome::Returned; }
        let (minted, _) = Big::of(amount).times(&total).divided(&value);
        let Some(shares) = minted.small().filter(|_| minted.plus(&total).small().is_some()) else { return LpOutcome::Returned };
        if shares == 0 || shares < min_out { return LpOutcome::Returned; }
        let (cost, rest) = minted.times(&value).divided(&total);
        let cost = cost.small().expect("the cost is at most the amount") + u64::from(!rest.0.is_empty());
        LpOutcome::Deposited { minted: shares, cost }
    }
    fn paid_shares(&self, shares: u64) -> u64 {
        if self.e == 0 { return shares; }
        floor(&[shares, self.available(), self.total()], &[self.a, self.e]).small().map_or(shares, |paid| paid.min(shares))
    }
    /// 11.2, a redemption.
    fn redeem(&self, shares: u64, min_out: u64, max_forfeit: u64, flags: u8) -> LpOutcome {
        let paid = self.paid_shares(shares);
        let part = |of: u64| floor(&[paid, of], &[self.total()]).small().expect("a part fits");
        let (pay, lock, forfeit) = (part(self.e), shares - paid, part(self.r));
        let refused = pay < min_out || (pay == 0 && flags & ACCEPT_ZERO == 0) || forfeit > max_forfeit || (lock > 0 && flags & NO_LOCK != 0);
        if refused { LpOutcome::Returned } else { LpOutcome::Redeemed { pay, lock, forfeit } }
    }
    /// 11.5: the payment of the locked cohort, or the code that refuses it.
    fn settle_locked(&self) -> Result<u64, u32> {
        if self.l == 0 { return Err(1441); }
        let part = |of: u64| floor(&[self.l, of], &[self.total()]).small().expect("a part fits");
        if part(self.r) != 0 { return Err(1442); }
        if part(self.e) > self.available() { Err(1443) } else { Ok(part(self.e)) }
    }
}

/// 11.5: the part of `payment` that belongs to the shares `start .. start + lock` of `total`.
fn lot_part(start: u64, lock: u64, total: u64, payment: u64) -> u64 {
    let up_to = |shares: u64| floor(&[payment, shares], &[total]).small().expect("a part fits");
    up_to(start.checked_add(lock).expect("a lot lies in its cohort")) - up_to(start)
}

/// 11.6: LP part, treasury part and next carry of one fee settlement.
fn split_fees(income: u64, carry: u64) -> (u64, u64, u64) {
    let (lp, rest) = product(&[income, 8_000]).plus(&Big::of(carry)).divided(&Big::of(10_000));
    let lp = lp.small().expect("the LP part is at most the income");
    (lp, income - lp, rest.small().unwrap())
}
