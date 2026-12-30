// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Price records of the price program, written straight into their accounts: the suites of the consumers need any
// price at any time, which the program's sampling does not give them. Each field is what a publication leaves there.
// The program itself has its own suite (`price.rs`), and `marked.rs` runs the consumers against it.

/// What a source showed at a slot and time: the quote for `10^unit` whole tokens.
#[derive(Clone, Copy)]
struct Round { mint: Address, unit: i8, price: u64, conf: u64, slot: u64, time: i64 }

/// Half of the depth `D` that the opener's size stands for, ten targets of the curve: the cases name a depth per half.
const DEPTH: u64 = 5 * TARGET;
const PRICE_SIZE: usize = 304;
/// `restSlots` 16, `restSeconds` 4, `gapSlots` 150, `capBps` 50.
const PRICE_TIMING: [u16; 4] = [16, 4, 150, 50];
/// `nMin` 4, `nInit` 90, confidence floor 5 and cap 500.
const PRICE_COUNTS: [u16; 4] = [4, 90, 5, 500];

thread_local! {
    /// Price accounts that the program itself opened in this test (`lp/real.rs`); they stand in place of the written ones.
    static OPENED: std::cell::RefCell<Vec<(Address, i8, Address)>> = const { std::cell::RefCell::new(Vec::new()) };
}
/// The mint's price account in `unit`. The program takes a keypair account; any address serves here.
fn price_key(mint: Address, unit: i8) -> Address {
    OPENED.with_borrow(|opened| opened.iter().find(|(m, u, _)| (*m, *u) == (mint, unit)).map(|(_, _, key)| *key))
        .unwrap_or_else(|| Address::new_from_array(sha(&[b"price account", mint.as_ref(), &[unit as u8]])))
}
/// Where the last round of the mint is kept until it is published. No program reads it.
fn round_key(mint: Address) -> Address { Address::new_from_array(sha(&[b"last round", mint.as_ref()])) }
/// The reservation number `n` of the pool made with `price`: the number names the price account.
fn numbered(price: Address, n: u8) -> u64 {
    u64::from_le_bytes(price.as_ref()[..8].try_into().unwrap()) & !0xff | u64::from(n)
}

/// A record of a pool source as the program leaves it after a publication of `price` for `10^unit` tokens.
fn price_record(mint: Address, unit: i8, price: u64, conf: u64, signed: u64, posted: u64, time: i64) -> Vec<u8> {
    let mut d = vec![0u8; PRICE_SIZE];
    let word = |d: &mut Vec<u8>, at: usize, v: u64| d[at..at + 8].copy_from_slice(&v.to_le_bytes());
    word(&mut d, 0, 0xcdf4_7e9d_6323_f122);
    // one pool, 6 decimals, seeded, a long run
    word(&mut d, 8, 6 << 16 | 1 << 24 | 1_000 << 32);
    word(&mut d, 16, price);
    word(&mut d, 24, price);
    word(&mut d, 32, posted);
    d[40] = 1;
    d[41..73].copy_from_slice(mint.as_ref());
    word(&mut d, 73, price);
    word(&mut d, 81, conf);
    d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    word(&mut d, 93, time as u64);
    word(&mut d, 101, time as u64);
    for (at, half) in [(109, PRICE_TIMING), (117, PRICE_COUNTS)] {
        for (i, v) in half.iter().enumerate() { d[at + 2 * i..at + 2 * i + 2].copy_from_slice(&v.to_le_bytes()); }
    }
    word(&mut d, 125, posted);
    d[136..168].copy_from_slice(&sha(&[b"pool of", mint.as_ref()]));
    word(&mut d, 200, posted);
    word(&mut d, 208, signed);
    word(&mut d, 216, price);
    word(&mut d, 224, posted << 16);
    d[232] = unit as u8;
    word(&mut d, 280, 8);
    word(&mut d, 288, 3);
    word(&mut d, 296, 1);
    d
}

impl World {
    fn put_price(&mut self, at: Address, data: Vec<u8>) {
        // The record is an input of these suites, not state that their programs made.
        self.sim.set_constructed(at, Account { lamports: self.rent(data.len()), data, owner: feed(), executable: false, rent_epoch: 0 });
    }
    /// What a curve opens on: a finished record in the mint's price account in unit 1. One that is there stays.
    fn source(&mut self, mint: Address) {
        let at = price_key(mint, 1);
        if !self.data(at).is_empty() { return; }
        let (slot, time) = self.now();
        self.put_price(at, price_record(mint, 1, 1_000_000, 1_000, slot, slot, time));
    }
    /// A round observed now, with a confidence of 0.1 %.
    fn round(&self, mint: Address, unit: i8, price: u64) -> Round {
        let (slot, time) = self.now();
        Round { mint, unit, price, conf: price / 1_000, slot, time }
    }
    /// The source shows the round; a price account takes it with `publish_round`.
    fn deliver(&mut self, round: &Round) {
        let data = [&[round.unit as u8][..], &round.price.to_le_bytes(), &round.conf.to_le_bytes(), &round.slot.to_le_bytes(), &round.time.to_le_bytes()].concat();
        self.put_price(round_key(round.mint), data);
    }
    /// The price account of `mint` in `unit` publishes the last round.
    #[track_caller]
    fn publish_round(&mut self, mint: Address, unit: i8) {
        let d = self.data(round_key(mint));
        let factor = 10u64.pow(u32::try_from(unit - d[0] as i8).expect("the round's unit is not above the account's"));
        let (price, conf) = (u64_at(&d, 1) * factor, u64_at(&d, 9) * factor);
        let posted = self.now().0;
        self.put_price(price_key(mint, unit), price_record(mint, unit, price, conf, u64_at(&d, 17), posted, u64_at(&d, 25) as i64));
    }
}
