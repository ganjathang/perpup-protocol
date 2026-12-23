// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

const MAX: u64 = u64::MAX;

/// Numbers of every length, among them the edges of 32 and 64 bits. The seed is fixed.
struct Numbers(u64);
impl Numbers {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mixed = (mixed ^ mixed >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ mixed >> 31
    }
    fn next(&mut self) -> u64 {
        const EDGES: [u64; 8] = [0, 1, 2, u32::MAX as u64, 1 << 32, MAX / 2, MAX - 1, MAX];
        match self.word() % 8 {
            0 => EDGES[(self.word() % 8) as usize],
            _ => self.word() >> (self.word() % 64),
        }
    }
    fn up_to(&mut self, limit: u64) -> u64 { if limit == MAX { self.next() } else { self.next() % (limit + 1) } }
    fn pool(&mut self) -> PoolValues {
        let a = self.next().max(1);
        let e = self.next();
        let (l, f) = (self.up_to(MAX - a), self.up_to(e));
        let i = self.up_to(e - f);
        PoolValues { a, l, f, e, i, r: self.next() }
    }
}

#[test]
fn long_division_inverts_the_product() {
    let mut numbers = Numbers(1);
    for _ in 0..5_000 {
        let (a, b, c, d) = (numbers.next(), numbers.next(), numbers.next(), numbers.next().max(1));
        let (quotient, rest) = product(&[a, b, c]).divided(&Big::of(d));
        assert!(!rest.at_least(&Big::of(d)));
        assert_eq!(quotient.times(&Big::of(d)).plus(&rest), product(&[a, b, c]));
        let native = u128::from(a) * u128::from(b);
        assert_eq!(floor(&[a, b], &[d]).small().map(u128::from), Some(native / u128::from(d)).filter(|q| *q <= u128::from(MAX)));
        assert_eq!(ceil(&[a, b], &[d]).small().map(u128::from), Some(native.div_ceil(u128::from(d))).filter(|q| *q <= u128::from(MAX)));
    }
}

#[test]
fn the_example_of_the_specification() {
    // Section 11.2: A = T = 100, E = 150, Q = 50, x = 5.
    let pool = PoolValues { a: 100, l: 0, f: 50, e: 150, i: 0, r: 0 };
    assert_eq!((pool.available(), pool.paid_shares(5)), (50, 1));
    assert_eq!(pool.redeem(5, 0, 0, 0), LpOutcome::Redeemed { pay: 1, lock: 4, forfeit: 0 });
    assert_eq!(pool.redeem(5, 0, 0, NO_LOCK), LpOutcome::Returned);
    assert_eq!(pool.redeem(5, 2, 0, 0), LpOutcome::Returned);
}

#[test]
fn settlement_examples_of_the_specification() {
    // Section 11.5: 500 USDC, a buffer of 4, half the shares locked; and equity 101 with two equal cohorts.
    let usdc = 1_000_000;
    let pool = |e: u64| PoolValues { a: 100 * usdc, l: 100 * usdc, f: e, e, i: 0, r: 0 };
    assert_eq!(pool(500 * usdc).settle_locked(), Ok(250 * usdc));
    assert_eq!(pool(504 * usdc).settle_locked(), Ok(252 * usdc));
    assert_eq!(pool(101).settle_locked(), Ok(50));
    assert_eq!(PoolValues { l: 0, ..pool(101) }.settle_locked(), Err(1441));
    assert_eq!(PoolValues { r: 2, ..pool(101) }.settle_locked(), Err(1442));
    assert_eq!(PoolValues { r: 1, ..pool(101) }.settle_locked(), Ok(50));
    assert_eq!(PoolValues { f: 49, ..pool(101) }.settle_locked(), Err(1443));
}

#[test]
fn deposit_boundaries() {
    let pool = PoolValues { a: 1_000, l: 0, f: 950, e: 950, i: 0, r: 50 };
    assert_eq!(pool.deposit(100, 100), LpOutcome::Deposited { minted: 100, cost: 100 });
    assert_eq!(PoolValues { r: 51, ..pool }.deposit(100, 0), LpOutcome::Returned);
    assert_eq!(pool.deposit(100, 101), LpOutcome::Returned);
    assert_eq!(PoolValues { a: 0, ..pool }.deposit(100, 0), LpOutcome::Returned);
    assert_eq!(PoolValues { e: 0, f: 0, r: 0, ..pool }.deposit(100, 0), LpOutcome::Returned);
    // Shares that fit 64 bits on their own but not together with the supply, and shares that do not fit.
    let cheap = PoolValues { a: MAX / 2, l: 0, f: 1, e: 1, i: 0, r: 0 };
    assert_eq!(cheap.deposit(1, 0), LpOutcome::Deposited { minted: MAX / 2, cost: 1 });
    assert_eq!(PoolValues { a: MAX / 2 + 1, ..cheap }.deposit(1, 0), LpOutcome::Returned);
    assert_eq!(cheap.deposit(MAX, 0), LpOutcome::Returned);
    // Rounding: 7 atoms buy floor(7 x 3 / 10) = 2 shares, which cost ceil(2 x 10 / 3) = 7.
    let coarse = PoolValues { a: 3, l: 0, f: 10, e: 10, i: 0, r: 0 };
    assert_eq!(coarse.deposit(7, 0), LpOutcome::Deposited { minted: 2, cost: 7 });
    assert_eq!(coarse.deposit(9, 0), LpOutcome::Deposited { minted: 2, cost: 7 });
    assert_eq!(coarse.deposit(3, 0), LpOutcome::Returned);
}

#[test]
fn outcomes_keep_their_bounds() {
    let mut numbers = Numbers(2);
    let (mut deposited, mut redeemed, mut settled) = (0, 0, 0);
    for _ in 0..20_000 {
        let pool = numbers.pool();
        let amount = numbers.next();
        if let LpOutcome::Deposited { minted, cost } = pool.deposit(amount, 0) {
            assert!(cost > 0 && cost <= amount);
            deposited += 1;
            // Never dilutes: cost / minted is at least the value of a share.
            let value = Big::of(pool.e).plus(&Big::of(pool.r));
            assert!(product(&[cost, pool.total()]).at_least(&Big::of(minted).times(&value)));
        }
        let (shares, limit) = (numbers.up_to(pool.a).max(1), numbers.next());
        if let LpOutcome::Redeemed { pay, lock, forfeit } = pool.redeem(shares, 0, limit, ACCEPT_ZERO) {
            redeemed += 1;
            assert!(pay <= pool.available() && lock <= shares && forfeit <= limit);
        }
        if let Ok(payment) = pool.settle_locked() {
            settled += 1;
            assert!(payment <= pool.available());
        }
    }
    assert!(deposited > 1_000 && redeemed > 1_000 && settled > 1_000, "{deposited} {redeemed} {settled}");
}

#[test]
fn lots_share_a_payment_without_remainder() {
    let mut numbers = Numbers(3);
    for _ in 0..2_000 {
        let (total, payment) = (numbers.next().max(1), numbers.next());
        let (mut start, mut sum) = (0, 0u128);
        while start < total {
            let lock = numbers.up_to(total - start).max(1);
            sum += u128::from(lot_part(start, lock, total, payment));
            start += lock;
            // At most a dozen lots: the last takes the rest.
            if numbers.word() % 12 == 0 && start < total {
                sum += u128::from(lot_part(start, total - start, total, payment));
                start = total;
            }
        }
        assert_eq!(sum, u128::from(payment));
    }
}

#[test]
fn fees_split_the_same_in_every_partition() {
    let mut numbers = Numbers(4);
    for _ in 0..500 {
        let income = numbers.word() % 5_000;
        let (whole, _, last) = split_fees(income, 0);
        // Atom by atom, and in random parts.
        let (mut lp, mut carry) = (0, 0);
        for _ in 0..income { let (part, _, next) = split_fees(1, carry); lp += part; carry = next; }
        assert_eq!((lp, carry), (whole, last));
        let (mut left, mut lp, mut carry) = (income, 0, 0);
        while left > 0 { let part = numbers.word() % (left + 1); let (l, _, next) = split_fees(part, carry); left -= part; lp += l; carry = next; }
        assert_eq!((lp, carry), (whole, last));
    }
    assert_eq!(split_fees(MAX, 9_999), (14_757_395_258_967_641_292, 3_689_348_814_741_910_323, 9_999));
}
