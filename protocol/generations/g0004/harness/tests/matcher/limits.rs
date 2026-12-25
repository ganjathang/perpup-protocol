// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! What the capacity is read from, how far openings add up, and what a trade costs in compute.

use solana_address::Address;
use solana_instruction::AccountMeta;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::world::{buy, sell, Owner, Quote, Settings, World, CORE, ONE, WORKING};

/// The capacity at a mark of 1 for this money.
fn capacity(money: u64) -> u64 {
    money / 15
}

/// The second fill of one transaction is quoted on the money and the position that the first one left.
#[test]
fn two_fills_in_one_transaction() {
    let mut alone = World::new(1_500 * ONE, WORKING);
    let ann = alone.owner(1_000 * ONE);
    assert_eq!(alone.fill(&ann, buy(60 * ONE)).unwrap().qty, 60 * ONE);
    let booked = alone.money(alone.pool.portfolio);
    assert!(booked > 1_500 * ONE, "the spread is booked at once");

    let mut w = World::new(1_500 * ONE, WORKING);
    let (ann, bob) = (w.owner(1_000 * ONE), w.owner(1_000 * ONE));
    let both = [w.fill_ix(&ann, buy(60 * ONE)), w.fill_ix(&bob, buy(60 * ONE))];
    w.send(&both, &[&ann.key, &bob.key]).unwrap();
    assert_eq!(w.answer().qty, capacity(booked) - 60 * ONE);
    assert_eq!(w.position(w.pool.portfolio), -(capacity(booked) as i64));
}

/// A repeatable source of choices.
struct Choices(u64);

impl Choices {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

/// Many fills of several takers in both directions, with money coming and going and the mark moving: an opening never
/// takes the pool past the capacity that the matcher read, and one fill never takes it through flat.
#[test]
fn openings_add_up_to_the_capacity_only() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let takers: Vec<Owner> = (0..4).map(|_| w.owner(5_000 * ONE)).collect();
    let mut r = Choices(7);
    let (mut fills, mut openings, mut refused, mut at_capacity) = (0, 0, 0, 0);
    for step in 0..400 {
        match r.below(10) {
            0 => {
                let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
                w.deposit(&pool, (1 + r.below(200)) * ONE);
            }
            1 => {
                let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
                if w.position(pool.portfolio) == 0 && w.money(pool.portfolio) > 500 * ONE {
                    w.withdraw(&pool, (1 + r.below(300)) * ONE);
                }
            }
            2 => w.move_to(970_000 + r.below(60_000)),
            _ => {
                let taker = &takers[r.below(4) as usize];
                let units = (1 + r.below(90)) * ONE;
                let ask = if r.below(2) == 0 { buy(units) } else { sell(units) };
                let pool = w.pool.portfolio;
                for p in [taker.portfolio, pool] {
                    if !w.held(p).is_empty() {
                        w.refresh(p);
                    }
                }
                let before = w.position(pool);
                let cap = (w.money(pool).min(u64::MAX) as u128 * ONE as u128 / (15 * w.mark()) as u128) as u64;
                match w.fill(taker, ask) {
                    Ok(Quote { qty, .. }) => {
                        let after = w.position(pool);
                        assert_eq!(after, before + if ask.buys { -(qty as i64) } else { qty as i64 }, "step {step}");
                        fills += 1;
                        let adds = before == 0 || (before < 0) == ask.buys;
                        if adds {
                            openings += 1;
                            assert!(after.unsigned_abs() <= cap, "step {step}: {after} past {cap}");
                            at_capacity += u32::from(after.unsigned_abs() == cap);
                        } else {
                            assert!(after == 0 || (after < 0) == (before < 0), "step {step}: through flat");
                        }
                    }
                    Err(error) => {
                        assert!(error.contains("Custom("), "step {step}: {error}");
                        refused += 1;
                    }
                }
            }
        }
    }
    println!("{fills} fills ({openings} openings, {at_capacity} ending at the capacity), {refused} refused");
    assert!(openings > 50 && at_capacity > 5, "{openings} openings, {at_capacity} at the capacity");
}

/// Money for the market's pots is not the pool's; the capacity moves only with what stays in the pool's portfolio; and
/// no other portfolio can stand in for it.
#[test]
fn only_the_pools_own_money_counts() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(5_000 * ONE);
    let pool = Owner { key: w.pool.key.insecure_clone(), ..w.pool };
    let settings = w.data(w.context)[144..].to_vec();
    let largest = |w: &mut World| {
        let q = w.fill(&ann, buy(1_000 * ONE)).unwrap();
        let held = w.position(w.pool.portfolio).unsigned_abs();
        w.fill(&ann, sell(held)).unwrap();
        q.qty
    };
    let first = largest(&mut w);
    assert_eq!(first, capacity(1_500 * ONE));

    let donor = w.owner(1_000 * ONE);
    for op in [8u8, 24] {
        let before = w.money(pool.portfolio);
        w.donate(op, &donor, 100 * ONE);
        assert_eq!(w.money(pool.portfolio), before);
    }
    let money = w.money(pool.portfolio);
    assert_eq!(largest(&mut w), capacity(money));

    w.deposit(&pool, 1_500 * ONE);
    let money = w.money(pool.portfolio);
    assert_eq!(largest(&mut w), capacity(money).min(WORKING.max_oi));
    w.withdraw(&pool, 2_000 * ONE);
    let money = w.money(pool.portfolio);
    assert_eq!(largest(&mut w), capacity(money));

    // a richer portfolio of somebody else, named as the maker of this matcher account
    let rich = w.owner(100_000 * ONE);
    let ix = w.fill_with(&ann, rich.portfolio, w.context, buy(ONE));
    w.send(&[ix], &[&ann.key]).unwrap_err();
    let data = request(w.number(0));
    let error = w.direct(w.context, rich.portfolio, data).unwrap_err();
    assert!(error.contains("Custom(111)"), "{error}");
    assert_eq!(w.data(w.context)[144..], settings[..], "the settings stay");
}

/// A request for one buy of one contract at a mark of 1.
fn request(market_id: u64) -> Vec<u8> {
    let mut data = vec![2, 1, 0, 0, 0, 0, 0, 0];
    for word in [1, 1, market_id, ONE, ONE, 1_667, 0] {
        data.extend_from_slice(&u64::to_le_bytes(word));
    }
    data
}

/// `Init` needs a fresh account and its signature, and no instruction writes the settings again.
#[test]
fn init_writes_once() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let before = w.data(w.context);
    let again = |w: &World, account: Address, signs: bool| solana_instruction::Instruction {
        program_id: crate::world::MATCHER,
        accounts: vec![AccountMeta { pubkey: account, is_signer: signs, is_writable: true }],
        data: crate::world::init_data(Address::new_unique(), w.number(0), WORKING),
    };
    let unsigned = again(&w, w.context, false);
    w.send(&[unsigned], &[]).unwrap_err();
    assert_eq!(w.data(w.context), before);

    let other = Keypair::new();
    let create = w.create(other.pubkey(), 232, crate::world::MATCHER);
    let bad = solana_instruction::Instruction {
        data: crate::world::init_data(w.pool.portfolio, w.number(0), crate::world::Settings { slope: 0, ..WORKING }),
        ..again(&w, other.pubkey(), true)
    };
    let error = w.send(&[create.clone(), bad], &[&other]).unwrap_err();
    assert!(error.contains("Custom(103)"), "{error}");
    let without = crate::world::Settings { base_capacity: 0, ..WORKING };
    let bad = solana_instruction::Instruction {
        data: crate::world::init_data(w.pool.portfolio, w.number(0), without),
        ..again(&w, other.pubkey(), true)
    };
    let error = w.send(&[create.clone(), bad], &[&other]).unwrap_err();
    assert!(error.contains("Custom(103)"), "{error}");
    w.send(&[create, again(&w, other.pubkey(), true)], &[&other]).unwrap();
    let error = w.send(&[again(&w, other.pubkey(), true)], &[&other]).unwrap_err();
    assert!(error.contains("AccountAlreadyInitialized"), "{error}");
    let _ = CORE;
}

/// Compute of a trade with the pool: one market, and a taker with eight.
#[test]
fn compute_of_a_trade() {
    let mut w = World::new(1_500 * ONE, WORKING);
    let ann = w.owner(5_000 * ONE);
    let other = w.owner(5_000 * ONE);
    let mut lines = vec![];
    let mut measure = |w: &mut World, label: &str, ask| {
        let ix = w.fill_ix(&ann, ask);
        for p in [ann.portfolio, w.pool.portfolio] {
            if !w.held(p).is_empty() {
                w.refresh(p);
            }
        }
        let total = w.send(&[ix], &[&ann.key]).unwrap();
        lines.push(format!("{label}: [23] {total} CU, of that the matcher {}", w.matcher_units()[0]));
    };
    measure(&mut w, "open a flat pool", buy(40 * ONE));
    measure(&mut w, "add up to the capacity", buy(60 * ONE));
    measure(&mut w, "a close above the capacity", sell(60 * ONE));
    for _ in 0..7 {
        let market = w.market();
        let ix = w.trade_in(market, &ann, &other, ONE);
        w.send(&[ix], &[&ann.key, &other.key]).unwrap();
    }
    w.price(w.markets[0], w.mark());
    for market in w.held(ann.portfolio) {
        w.wait(1);
        w.price(market, crate::world::MARK);
    }
    measure(&mut w, "a taker with 8 markets", buy(ONE));
    measure(&mut w, "the same, held to reducing", sell(ONE).closing());
    println!("{}", lines.join("\n"));
}

/// Core's highest price.
const MAX_PRICE: u64 = 1_000_000_000_000;

/// A tenth of a capacity of `base` position atoms from a flat pool at `mark`, quoted on 20.15 bps on average.
fn opening(mark: u64, base: u64, buys: bool) -> Result<Quote, String> {
    let settings = Settings { base_capacity: base, max_oi: 2 * base, ..WORKING };
    let money = (15 * u128::from(base) * u128::from(mark)).div_ceil(u128::from(ONE)) as u64;
    let mut w = World::at(mark, money, settings);
    let ann = w.owner(100 * money);
    w.fill(&ann, if buys { buy(base / 10) } else { sell(base / 10) })
}

fn refused(got: Result<Quote, String>) {
    let error = got.expect_err("the opening must be refused");
    assert!(error.contains("Custom(130)"), "{error}");
}

#[test]
fn the_last_marks_at_which_an_opening_is_quoted() {
    let last = (u128::from(MAX_PRICE) * 1_000_000 / 1_002_015) as u64;
    let distance = (u128::from(last) * 2_015).div_ceil(1_000_000) as u64;
    assert_eq!(opening(last, 1_000, true).unwrap().price, last + distance);
    refused(opening(last + 1, 1_000, true));
    refused(opening(MAX_PRICE, 1_000, true));
    assert!(opening(MAX_PRICE, 1_000, false).unwrap().price < MAX_PRICE);
    // at a mark of 6 the band is one price tick, below it none
    for buys in [false, true] {
        assert_eq!(opening(6, 1_000 * ONE, buys).unwrap().price, if buys { 7 } else { 5 });
        refused(opening(5, 1_000 * ONE, buys));
        refused(opening(1, 1_000 * ONE, buys));
    }
}

/// A taker who only reduces stays quoted at the cut-off price. At the highest mark that is the mark for a buy, and the
/// pool takes the position for nothing: it loses its trading fee, 10 bps here, 1,000 of money per contract.
#[test]
fn a_close_at_the_cut_off_price_costs_the_pool_its_fee() {
    let settings = Settings { base_capacity: ONE, max_oi: 2 * ONE, ..WORKING };
    let money = 15 * MAX_PRICE;
    let mut w = World::at(MAX_PRICE, money, settings);
    let (ann, bob) = (w.owner(10 * money), w.owner(10 * money));
    let pair = w.trade_ix(&bob, &ann, ONE);
    w.send(&[pair], &[&bob.key, &ann.key]).unwrap();
    let before = w.money(w.pool.portfolio);
    assert_eq!(w.fill(&ann, buy(ONE).closing()).unwrap(), Quote { price: MAX_PRICE, qty: ONE });
    assert_eq!(before - w.money(w.pool.portfolio), 1_000 * ONE);
}
