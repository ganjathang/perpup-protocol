// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! Closes where units are not contracts, because a liquidation cut the holder's side, at an old price and in
//! a market that winds down; and closes of one position among up to eight. The plain key and the wallet that is a program
//! start from the same accounts and have to end with the same ones, or with the same refusal by the same program.

use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_signer::Signer;

use generation_4_harness::more_fee;

use crate::lean;
use crate::compiled;
use crate::wallet::{profile, through_wallet};
use crate::world::{beside, buy, put, sell, word, Ask, Owner, Quote, World, CORE, MARK, MATCHER, ONE, STALENESS, WORKING};

const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const MONEY: u64 = 1_500 * ONE;
const RICH: u64 = 5_000 * ONE;
const OLD_PRICE: &str = "Custom(106)";
const NOT_A_CLOSE: &str = "InvalidArgument";
/// The status of a market.
const ACTIVE: u64 = 0;
const WINDS_DOWN: u64 = 1;

type Answer = Result<Quote, (String, Address)>;

fn world() -> World {
    World::under(&profile(), MARK, MONEY, WORKING)
}

/// The wallet's address owns the trading account from now on.
fn hand_to_wallet(w: &mut World, holder: &Owner) {
    let mut data = w.data(holder.portfolio);
    data[lean::offset("portfolio", "owner")..][..32].copy_from_slice(compiled::vault(&holder.key.pubkey()).0.as_ref());
    put(&mut w.svm, holder.portfolio, CORE, data);
}

/// The largest compute limit, and a refresh of each portfolio that holds something.
fn refreshes(w: &World, portfolios: [Address; 2]) -> Vec<Instruction> {
    let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
    let held = portfolios.into_iter().filter(|p| !w.held(*p).is_empty()).map(|p| w.refresh_ix(p));
    std::iter::once(limit).chain(held).collect()
}

/// What stands in the accounts after a trade, without the recorded owner.
fn records(w: &World, holder: Address, pool: Address, context: Address) -> Vec<Vec<u8>> {
    let mut mine = w.data(holder);
    mine[lean::offset("portfolio", "owner")..][..32].fill(0);
    // without the words of the check, which the stand-in writes ahead of every transaction
    let mut answer = w.data(context);
    answer[32..48].fill(0);
    let mut all = vec![mine, w.data(pool), answer];
    all.extend(w.markets.iter().map(|m| w.data(*m)));
    all
}

/// The program that refused the last transaction.
fn refused_by(w: &World) -> Address {
    w.logs.iter().find_map(|l| {
        let (id, tail) = l.strip_prefix("Program ")?.split_once(' ')?;
        tail.starts_with("failed").then(|| id.parse().unwrap())
    }).expect("a program that refused")
}

/// `trade` of `holder` with the pool of `context`, by the plain key and by the wallet, each from the state as it is and
/// behind the refreshes. The state stays; the answer and the records are those of both.
#[track_caller]
fn by_both(w: &mut World, label: &str, holder: &Owner, pool: Address, context: Address, trade: &Instruction) -> (Answer, Vec<Vec<u8>>) {
    let start = w.svm.clone();
    let [key, wallet] = [false, true].map(|by_wallet| {
        w.svm = start.clone();
        let mut all = refreshes(w, [holder.portfolio, pool]);
        if by_wallet {
            hand_to_wallet(w, holder);
            all.push(through_wallet(trade.clone(), holder));
        } else {
            all.push(trade.clone());
        }
        let before = records(w, holder.portfolio, pool, context);
        // the holder's key signs both: as the owner, or as the wallet's authority
        let sent = w.send(&all, &[&holder.key]);
        let cost = sent.as_ref().ok().map(|units| w.cost(*units));
        let after = records(w, holder.portfolio, pool, context);
        let answer = match sent {
            Ok(_) => { let data = w.data(context); Ok(Quote { price: word(&data, 16), qty: word(&data, 24) }) }
            Err(error) => {
                assert!(before == after, "{label}: a refusal changes nothing");
                assert!(error.starts_with(&format!("InstructionError({}, ", all.len() - 1)), "{label}: {error} is not of the close");
                Err((error, refused_by(w)))
            }
        };
        ((answer, after), cost)
    });
    w.svm = start;
    let ((key, key_cost), (wallet, wallet_cost)) = (key, wallet);
    if let (Some(a), Some(b)) = (key_cost, wallet_cost) {
        beside(label, a, b);
    }
    assert!(key == wallet, "{label}: the key {:?}, the wallet {:?}", key.0, wallet.0);
    key
}

fn pair(w: &mut World, long: &Owner, short: &Owner, units: u64) {
    let ix = w.trade_ix(long, short, units);
    w.send(&[ix], &[&long.key, &short.key]).unwrap();
}

/// The units that the holder's record says, and the contracts that they are worth by the market's sums of the side.
fn units_and_contracts(w: &World, portfolio: Address) -> (u64, u64) {
    let position = w.position(portfolio);
    let (units, contracts) = if position > 0 { ("rawBasisLong", "oiLong") } else { ("rawBasisShort", "oiShort") };
    let (units, contracts, own) = (w.of_market(units), w.of_market(contracts), position.unsigned_abs());
    let worth = if units <= contracts { own } else { (u128::from(own) * u128::from(contracts) / u128::from(units)) as u64 };
    (own, worth)
}

/// The holder's close by both, and the contracts that it leaves. The state stays.
#[track_caller]
fn by_key_and_wallet(w: &mut World, label: &str, holder: &Owner, ask: Ask) -> (Answer, u64) {
    let fill = w.fill_ix(holder, ask.closing());
    let (pool, context) = (w.pool.portfolio, w.context);
    let (answer, after) = by_both(w, label, holder, pool, context, &fill);
    // the contracts are read from the accounts as the close left them
    let start = w.svm.clone();
    put(&mut w.svm, holder.portfolio, CORE, after[0].clone());
    put(&mut w.svm, w.markets[0], CORE, after[3].clone());
    let left = units_and_contracts(w, holder.portfolio).1;
    w.svm = start;
    println!("[settlement] {label}: {answer:?}, {left} contracts left");
    (answer, left)
}

/// The close is the last instruction behind the settlements of the portfolios that hold something.
fn refused(w: &World, holder: &Owner, code: &str, by: Address) -> Answer {
    let place = refreshes(w, [holder.portfolio, w.pool.portfolio]).len();
    Err((format!("InstructionError({place}, {code})"), by))
}

/// `asks` in the direction that closes the holder's position.
fn closing(w: &World, holder: &Owner, units: u64) -> Ask {
    if w.position(holder.portfolio) < 0 { buy(units) } else { sell(units) }
}

/// The holder is short `held` beside another short of `others`. The long against both has little money and is liquidated
/// after a fall: the shorts give up its contracts and keep their units. Without a `buffer` for its
/// debt the market ends instead. `long` has the pool long before, so that the
/// close reduces it.
fn cut(held: u64, others: u64, stays: u64, long: bool, buffer: bool) -> (World, Owner) {
    let mut w = world();
    let (holder, other, stayer) = (w.owner(RICH), w.owner(RICH), w.owner(RICH));
    if buffer { w.donate(24, &stayer, 100 * ONE); }
    let opens = held + others - stays;
    let poor = w.owner(opens * 35 / 100 + more_fee(opens));
    pair(&mut w, &poor, &holder, held);
    if others > stays { pair(&mut w, &poor, &other, others - stays); }
    if stays > 0 { pair(&mut w, &stayer, &other, stays); }
    if long {
        let seller = w.owner(RICH);
        w.fill(&seller, sell(60 * ONE)).unwrap();
    }
    w.move_to(MARK * 60 / 100);
    let liquidate = w.core(vec![12], vec![AccountMeta::new_readonly(w.dex, false), AccountMeta::new(poor.portfolio, false),
        AccountMeta::new(w.markets[0], false)]);
    w.send(&[liquidate], &[]).unwrap();
    assert_eq!(w.position(poor.portfolio), 0);
    (w, holder)
}

#[test]
fn a_close_on_a_cut_side() {
    for long in [false, true] {
        let (mut w, holder) = cut(40 * ONE, 40 * ONE, 20 * ONE, long, true);
        let (units, worth) = units_and_contracts(&w, holder.portfolio);
        assert!(units == 40 * ONE && 0 < worth && worth < units, "{worth} of {units}");
        for (name, size) in [("one contract", ONE), ("half", worth / 2), ("all but the smallest unit", worth - 1), ("all", worth)] {
            let ask = closing(&w, &holder, size);
            let (answer, left) = by_key_and_wallet(&mut w, &format!("cut side, pool long {long}, {name}"), &holder, ask);
            assert_eq!(answer.unwrap().qty, size);
            // what stays is worth the rest, up to the rounding of the units taken
            assert!(left <= worth - size && left + 2 >= worth - size, "{left} of {worth} less {size}");
            assert!(size < worth || left == 0);
        }
        // the units of the record are no measure: what is worth less cannot be sold as them
        for size in [worth + 1, units] {
            let ask = closing(&w, &holder, size);
            let want = refused(&w, &holder, NOT_A_CLOSE, CORE);
            assert_eq!(by_key_and_wallet(&mut w, &format!("cut side, pool long {long}, {size} of {worth}"), &holder, ask).0, want);
        }
    }
}

/// The smallest position on a cut side is worth no contract: there is nothing to sell, and it is cleared instead.
#[test]
fn a_close_of_a_position_that_is_worth_nothing() {
    let (mut w, holder) = cut(1, 80 * ONE, 20 * ONE, false, true);
    assert_eq!((w.of_market("status"), units_and_contracts(&w, holder.portfolio)), (ACTIVE, (1, 0)));
    for size in [1, ONE] {
        let want = refused(&w, &holder, NOT_A_CLOSE, CORE);
        assert_eq!(by_key_and_wallet(&mut w, &format!("worth nothing, {size}"), &holder, buy(size)).0, want);
    }
}

/// The only long is liquidated: the short side is reset, with units and without a contract.
#[test]
fn a_close_on_a_reset_side() {
    let (mut w, holder) = cut(40 * ONE, 0, 0, false, true);
    assert_eq!((w.of_market("status"), units_and_contracts(&w, holder.portfolio)), (ACTIVE, (40 * ONE, 0)));
    for size in [1, ONE, 40 * ONE] {
        let want = refused(&w, &holder, NOT_A_CLOSE, CORE);
        assert_eq!(by_key_and_wallet(&mut w, &format!("reset side, {size}"), &holder, buy(size)).0, want);
    }
}

/// The same without a buffer: the market winds down at a young price, and the side keeps its contracts.
#[test]
fn a_close_after_a_debt_that_ended_the_market() {
    for long in [false, true] {
        let (mut w, holder) = cut(40 * ONE, 0, 0, long, false);
        assert_eq!((w.of_market("status"), units_and_contracts(&w, holder.portfolio)), (WINDS_DOWN, (40 * ONE, 40 * ONE)));
        for size in [ONE, 40 * ONE] {
            let want = refused(&w, &holder, OLD_PRICE, MATCHER);
            let answer = by_key_and_wallet(&mut w, &format!("ended by a debt, pool long {long}, {size}"), &holder, buy(size)).0;
            assert_eq!(answer, if long { Ok(Quote { price: MARK * 60 / 100, qty: size }) } else { want });
        }
    }
}

/// A holder with 40, long or short, and a pool that is flat or holds the other side.
fn held(buys: bool, against: bool) -> (World, Owner) {
    let mut w = world();
    let (holder, other) = (w.owner(RICH), w.owner(RICH));
    if buys { pair(&mut w, &other, &holder, 40 * ONE) } else { pair(&mut w, &holder, &other, 40 * ONE) }
    if against {
        // the pool takes the side that the close reduces
        w.fill(&other, if buys { sell(60 * ONE) } else { buy(60 * ONE) }).unwrap();
    }
    (w, holder)
}

fn wind_down(w: &mut World) {
    let ix = w.core(vec![14], vec![AccountMeta::new(w.markets[0], false)]);
    w.send(&[ix], &[]).unwrap();
}

/// At an old price and in a wind-down the pool pays the mark for what reduces it and takes nothing that adds to it.
#[test]
fn a_close_at_an_old_price_and_in_a_wind_down() {
    for buys in [false, true] {
        for against in [false, true] {
            for (state, slots, ends) in [("the oldest young price", STALENESS, false), ("an old price", STALENESS + 1, false),
                ("a wind-down", STALENESS + 1, true)] {
                let (mut w, holder) = held(buys, against);
                w.wait(slots);
                if ends { wind_down(&mut w) }
                for size in [ONE, 40 * ONE] {
                    let label = format!("{state}, buys {buys}, the pool is against it {against}, {size}");
                    let ask = closing(&w, &holder, size);
                    let (answer, left) = by_key_and_wallet(&mut w, &label, &holder, ask);
                    if slots > STALENESS && !against {
                        assert_eq!(answer, refused(&w, &holder, OLD_PRICE, MATCHER), "{label}");
                        continue;
                    }
                    let quote = answer.unwrap();
                    assert_eq!((quote.qty, left), (size, 40 * ONE - size), "{label}");
                    assert_eq!(quote.price == MARK, slots > STALENESS, "{label}");
                }
                let ask = closing(&w, &holder, 40 * ONE + 1);
                let (code, by) = if slots > STALENESS && !against { (OLD_PRICE, MATCHER) } else { (NOT_A_CLOSE, CORE) };
                let want = refused(&w, &holder, code, by);
                assert_eq!(by_key_and_wallet(&mut w, &format!("{state}, one unit too many"), &holder, ask).0, want);
            }
        }
    }
}

/// A holder with a position in each of 1 to 8 markets closes the one in the pool's market, at each place that it can
/// have among them: filled while the pool has room, refused by the matcher once it is full.
#[test]
fn closes_with_positions_in_other_markets() {
    for (count, place) in (1..=8).flat_map(|count| (0..count).map(move |place| (count, place))) {
        let mut w = world();
        while w.markets.len() < count {
            w.market();
        }
        let (a, b, c) = (w.owner(10 * RICH), w.owner(10 * RICH), w.owner(10 * RICH));
        let pool = w.owner(MONEY);
        let context = w.matcher_account(WORKING, pool.portfolio, w.number(place));
        let set = w.core(vec![22], vec![AccountMeta::new(pool.portfolio, false),
            AccountMeta::new_readonly(pool.key.pubkey(), true), AccountMeta::new_readonly(context, false)]);
        w.send(&[set], &[&pool.key]).unwrap();
        let target = w.markets[place];
        // one order in the target market, with every market that the taker holds
        let trade = |w: &World, taker: &Owner, ask: Ask| {
            let mut ix = w.fill_with(taker, pool.portfolio, context, ask);
            let held = w.held(taker.portfolio);
            ix.accounts.truncate(7);
            ix.data.truncate(1);
            for m in w.markets.iter().filter(|m| **m == target || held.contains(m)) {
                ix.accounts.push(AccountMeta::new(*m, false));
                let asked = *m == target;
                ix.data.extend([u8::from(asked && ask.only_reduces), u8::from(ask.buys)]);
                ix.data.extend((if asked { ask.units } else { 0 }).to_le_bytes());
                ix.data.extend((if ask.buys { 1_000_000_000_000u64 } else { 1 }).to_le_bytes());
            }
            ix
        };
        for m in w.markets.clone() {
            let mut ixs = refreshes(&w, [a.portfolio, b.portfolio]);
            ixs.push(w.trade_in(m, &a, &b, 50 * ONE));
            w.send(&ixs, &[&a.key, &b.key]).unwrap();
        }
        assert_eq!(w.held(a.portfolio).len(), count);
        let load = |w: &mut World, units: u64| {
            let mut ixs = refreshes(w, [c.portfolio, pool.portfolio]);
            ixs.push(trade(w, &c, sell(units)));
            w.send(&ixs, &[&c.key])
        };

        load(&mut w, 40 * ONE).unwrap();
        let close = trade(&w, &a, sell(50 * ONE).closing());
        let label = format!("{count} markets, closes number {place}");
        let (answer, after) = by_both(&mut w, &label, &a, pool.portfolio, context, &close);
        assert_eq!(answer.unwrap().qty, 50 * ONE, "{label}");
        let start = w.svm.clone();
        put(&mut w.svm, a.portfolio, CORE, after[0].clone());
        assert!(w.places(a.portfolio, target).is_none() && w.held(a.portfolio).len() == count - 1, "{label}: closed");
        w.svm = start;

        while load(&mut w, 200 * ONE).is_ok() {}
        let (answer, _) = by_both(&mut w, &label, &a, pool.portfolio, context, &close);
        let place = refreshes(&w, [a.portfolio, pool.portfolio]).len();
        assert_eq!(answer, Err((format!("InstructionError({place}, Custom(114))"), MATCHER)), "{label}: full");
    }
}
