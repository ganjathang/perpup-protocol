// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! One market state, copied: the same trade with the pool sent by a plain key and by a wallet that is a program. The
//! wallet's address owns the trading account and signs by its seeds through CPI; the plain key's copy differs only in
//! the owner that the trading account records.
//!
//! Every row's result comes from the rule and Core's money as this file and `wallet/model.rs` compute them.

use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
use solana_signer::Signer;

use crate::lean;
use crate::model::{difference, fee, Line};
use crate::program::{self, ProgramWallet};
use crate::world::{put, Ask, Owner, Settings, World, CORE, MARK, MATCHER, MINT, ONE, TOKEN, WORKING};

/// **The switch.** `false` records today's matcher: behind a wallet program a close gets the room and the price of an
/// opening. `true` asks for the same result as from the plain key in every row. A change that needs instructions beside
/// the wallet's own adds them in `State::transaction`.
const EQUAL_CLOSE: bool = false;

const WALLET_ID: u8 = 1;
const TRADE_FEE_BPS: u64 = 10;
/// Core's band, the initial margin less the maintenance margin of the harness's market.
const BAND_BPS: u64 = 1_667;
const MAX_PRICE: u64 = 1_000_000_000_000;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { Key, Program }

/// What the holder has before the trade, seen from the trade's direction.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Holds { Against, Nothing, Along }

/// The pool's position, on the side that the trade adds to.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Pool {
    Flat,
    /// A tenth of the capacity at `Init` is left.
    Room,
    /// Openings have filled it until one is refused.
    Full,
    /// Full, and half a capacity more handed over by a close.
    Between,
    /// Full, and closes until one is refused.
    Twice,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Limit {
    Any,
    /// The price that the plain key gets.
    Direct,
    /// One tick better than that.
    Tighter,
}

#[derive(Clone, Copy)]
struct Terms { mark: u64, capacity: u64, size: u64 }

/// A mark of 1, a capacity of 100 contracts and a holder's position of 25.
const USUAL: Terms = Terms { mark: MARK, capacity: 100 * ONE, size: 25 * ONE };

struct State {
    w: World,
    /// The holder with the plain key's address in the place of the wallet's.
    holder: Owner,
    terms: Terms,
    buys: bool,
}

/// The accounts that a trade with the pool may change.
#[derive(PartialEq, Debug)]
struct Records { market: Vec<u8>, pool: Vec<u8>, context: Vec<u8>, holder: Vec<u8> }

fn money_for(terms: Terms) -> u64 {
    u64::try_from((15 * u128::from(terms.capacity) * u128::from(terms.mark)).div_ceil(u128::from(ONE))).unwrap()
}

fn asks(buys: bool, units: u64) -> Ask {
    Ask { buys, units, only_reduces: false }
}

/// A refusal: the instruction that failed, the program in which it began and the error.
#[track_caller]
fn refused(w: &World, error: &str, index: usize, code: &str, label: &str) {
    assert_eq!(error, format!("InstructionError({index}, {code})"), "{label}");
    // the matcher's own errors, and Core's two checks of its quote
    let program = if code.starts_with("Custom(") { MATCHER } else { CORE };
    let first = w.logs.iter().find_map(|l| {
        let (id, tail) = l.strip_prefix("Program ")?.split_once(' ')?;
        tail.starts_with("failed").then_some(id)
    });
    assert_eq!(first, Some(program.to_string().as_str()), "{label}: {}", w.logs.join("\n"));
    // Core's checks come behind the quote: in the failed instruction the matcher was called, and it returned
    // successfully exactly if the refusal is not its own
    let mut instructions: Vec<Vec<&str>> = vec![];
    for line in &w.logs {
        if line.ends_with(" invoke [1]") {
            instructions.push(vec![]);
        }
        instructions.last_mut().expect("an invocation comes first").push(line);
    }
    assert_eq!(instructions.len(), index + 1, "{label}: the failed instruction is the last one");
    let outcome = if program == MATCHER { format!("Program {MATCHER} failed") } else { format!("Program {MATCHER} success") };
    let prefix = format!("Program {MATCHER} ");
    let calls: Vec<&&str> = instructions[index].iter()
        .filter(|l| l.starts_with(&prefix) && !l.starts_with(&format!("{prefix}consumed"))).collect();
    assert!(calls.len() == 2 && calls[0].contains(" invoke [") && calls[1].starts_with(&outcome),
        "{label}: {}", w.logs.join("\n"));
}

/// `ix` with the wallet's address where the holder's plain key stands, sent by the wallet.
fn through_wallet(mut ix: Instruction, holder: &Owner) -> Instruction {
    for meta in &mut ix.accounts {
        if meta.pubkey == holder.key.pubkey() {
            meta.pubkey = program::vault(WALLET_ID).0;
        }
    }
    program::wrap(WALLET_ID, ix)
}

impl State {
    /// A market in which the wallet's address holds `holds` of the trade's direction, and the pool stands at `pool`.
    fn new(profile: &str, terms: Terms, buys: bool, holds: Holds, pool: Pool) -> Self {
        let settings = Settings { base_capacity: terms.capacity, max_oi: 2 * terms.capacity, ..WORKING };
        let mut w = World::under(profile, terms.mark, money_for(terms), settings);
        w.svm.add_builtin(program::WALLET, ProgramWallet::register);
        let rich = 10 * money_for(terms);
        let vault = program::vault(WALLET_ID).0;

        let portfolio = Keypair::new();
        let holder = Owner { key: Keypair::new(), portfolio: portfolio.pubkey(), token: Address::new_unique() };
        let mut data = vec![0; lean::size("tokenAccount")];
        data[lean::offset("tokenAccount", "mint")..][..32].copy_from_slice(MINT.as_ref());
        data[lean::offset("tokenAccount", "owner")..][..32].copy_from_slice(vault.as_ref());
        data[lean::offset("tokenAccount", "amount")..][..8].copy_from_slice(&(1u64 << 50).to_le_bytes());
        data[lean::offset("tokenAccount", "state")] = 1;
        put(&mut w.svm, holder.token, TOKEN, data);
        let create = w.create(portfolio.pubkey(), lean::constant("portfolio", "accountSize") as usize, CORE);
        let init = w.core(vec![5], vec![
            AccountMeta::new_readonly(w.dex, false), AccountMeta::new(portfolio.pubkey(), true),
            AccountMeta::new_readonly(holder.key.pubkey(), true),
        ]);
        w.send(&[create, through_wallet(init, &holder)], &[&portfolio]).unwrap();
        let deposit = w.core([&[6u8][..], &rich.to_le_bytes()].concat(), w.token_accounts(&holder));
        w.send(&[through_wallet(deposit, &holder)], &[]).unwrap();

        if holds != Holds::Nothing {
            let other = w.owner(rich);
            // the holder is long where the trade sells against it, or buys along with it
            let long = (holds == Holds::Against) != buys;
            let ix = if long {
                w.trade_ix(&holder, &other, terms.size)
            } else {
                w.trade_ix(&other, &holder, terms.size)
            };
            w.send(&[through_wallet(ix, &holder)], &[&other.key]).unwrap();
        }
        let mut state = State { w, holder, terms, buys };
        state.load(pool, rich);
        state
    }

    /// Brings the pool to `pool` by trades of plain keys in the trade's direction.
    fn load(&mut self, pool: Pool, rich: u64) {
        let (buys, capacity) = (self.buys, self.terms.capacity);
        let w = &mut self.w;
        if pool == Pool::Flat {
            return;
        }
        let trader = w.owner(rich);
        // a fill comes after the refreshes of the portfolios that hold a position
        let after = |w: &World, taker: &Owner| {
            [taker.portfolio, w.pool.portfolio].into_iter().filter(|p| !w.held(*p).is_empty()).count()
        };
        if pool == Pool::Room {
            w.fill(&trader, asks(buys, capacity - capacity / 10)).unwrap();
            return;
        }
        loop {
            let index = after(w, &trader);
            if let Err(error) = w.fill(&trader, asks(buys, 10 * capacity)) {
                refused(w, &error, index, "Custom(114)", "filling the pool");
                break;
            }
        }
        if pool == Pool::Full {
            return;
        }
        let (a, b) = (w.owner(rich), w.owner(rich));
        let units = if pool == Pool::Between { capacity / 2 } else { 3 * capacity };
        let pair = if buys { w.trade_ix(&b, &a, units) } else { w.trade_ix(&a, &b, units) };
        w.send(&[pair], &[&a.key, &b.key]).unwrap();
        loop {
            let index = after(w, &a);
            match w.fill(&a, asks(buys, units).closing()) {
                Ok(_) if pool == Pool::Between => return,
                Ok(_) => {}
                Err(error) => {
                    assert_eq!(pool, Pool::Twice, "{error}");
                    refused(w, &error, index, "Custom(114)", "closing into the pool");
                    return;
                }
            }
        }
    }

    fn held(&self) -> Vec<Instruction> {
        [self.holder.portfolio, self.w.pool.portfolio].into_iter().filter(|p| !self.w.held(*p).is_empty())
            .map(|p| self.w.refresh_ix(p)).collect()
    }

    /// The trade as `kind` sends it, with both portfolios settled before.
    fn transaction(&mut self, kind: Kind, ask: Ask, limit: u64) -> (usize, Result<u64, String>) {
        let mut instructions = self.held();
        let index = instructions.len();
        let mut fill = self.w.fill_ix(&self.holder, ask);
        assert_eq!(fill.data.len(), 19, "one order: op, flags, quantity, limit");
        fill.data[11..].copy_from_slice(&limit.to_le_bytes());
        let sent = match kind {
            Kind::Key => {
                instructions.push(fill);
                let key = self.holder.key.insecure_clone();
                self.w.send(&instructions, &[&key])
            }
            Kind::Program => {
                instructions.push(through_wallet(fill, &self.holder));
                self.w.send(&instructions, &[])
            }
        };
        (index, sent)
    }

    /// The trading account records the plain key in the place of the wallet's address.
    fn hand_to_key(&mut self) {
        let at = lean::offset("portfolio", "owner");
        let mut account: Account = self.w.svm.get_account(&self.holder.portfolio).unwrap();
        let mut wanted = account.clone();
        assert_eq!(account.data[at..at + 32], *program::vault(WALLET_ID).0.as_ref());
        account.data[at..at + 32].copy_from_slice(self.holder.key.pubkey().as_ref());
        self.w.svm.set_account(self.holder.portfolio, account).unwrap();
        // nothing but the recorded owner differs, the account's lamports, program and rent epoch included
        wanted.data[at..at + 32].copy_from_slice(self.holder.key.pubkey().as_ref());
        assert_eq!(self.w.svm.get_account(&self.holder.portfolio), Some(wanted));
    }

    fn records(&self) -> Records {
        let mut holder = self.w.data(self.holder.portfolio);
        let at = lean::offset("portfolio", "owner");
        holder[at..at + 32].fill(0);
        Records {
            market: self.w.data(self.w.markets[0]), pool: self.w.data(self.w.pool.portfolio),
            context: self.w.data(self.w.context), holder,
        }
    }
}

/// The price and quantity of a fill, or the error of the refusal.
type Filled = Result<(u64, u64), &'static str>;

/// What the pool's money and position are when the matcher is asked.
#[derive(Clone, Copy)]
struct Seen { line: Line, money: u64, held: u64, position: i64 }

/// The rule of the matcher and then Core's two checks of a quote: "only reduce" and the price limit.
fn expected(seen: Seen, terms: Terms, ask: Ask, closes: bool, limit: u64) -> Filled {
    let Seen { line, money, held, position } = seen;
    let mark = terms.mark;
    let capacity = line.capacity(money, mark);
    let open = capacity.min(line.max_oi);
    let most = if closes { open + open.min(line.max_oi - open) } else { open };
    if held >= most {
        return Err("Custom(114)");
    }
    let size = ask.units.min(most - held);
    let band = u64::try_from(u128::from(mark) * u128::from(BAND_BPS) / 10_000).unwrap();
    let room = if ask.buys { MAX_PRICE - mark } else { mark - 1 };
    let whole = line.distance(mark, capacity, held, size);
    let distance = if closes {
        if band.min(room) == 0 { 0 } else { whole }
    } else {
        if band == 0 || whole > room {
            return Err("Custom(130)");
        }
        whole
    };
    assert!(distance <= band, "the rows stay inside the band");
    let price = if ask.buys { mark + distance } else { mark - distance };
    let reducible = if ask.buys { (-position).max(0) } else { position.max(0) } as u64;
    let worse = if ask.buys { price > limit } else { price < limit };
    if (ask.only_reduces && size > reducible) || worse {
        return Err("InvalidArgument");
    }
    Ok((price, size))
}

#[derive(Clone, Copy)]
struct Order { name: &'static str, units: u64, only_reduces: bool, limit: Limit }

fn order(name: &'static str, units: u64, only_reduces: bool) -> Order {
    Order { name, units, only_reduces, limit: Limit::Any }
}

/// Runs one order from one state as both, checks each against `expected`, and returns the two results.
fn row(state: &mut State, label: &str, order: Order) -> [Filled; 2] {
    let saved = state.w.svm.clone();
    for ix in state.held() {
        state.w.send(&[ix], &[]).unwrap();
    }
    let pool = state.w.pool.portfolio;
    let seen = Seen {
        line: Line::read(&state.w.data(state.w.context)),
        money: state.w.money(pool),
        held: state.w.position(pool).unsigned_abs(),
        position: state.w.position(state.holder.portfolio),
    };
    let pool_position = state.w.position(pool);
    let money = state.w.money(state.holder.portfolio);
    let ask = Ask { buys: state.buys, units: order.units, only_reduces: order.only_reduces };
    let unlimited = if ask.buys { MAX_PRICE } else { 1 };
    let direct_price = expected(seen, state.terms, ask, ask.only_reduces, unlimited).map(|(price, _)| price);
    let limit = match (order.limit, direct_price) {
        (Limit::Any, _) => unlimited,
        (Limit::Direct, Ok(price)) => price,
        (Limit::Tighter, Ok(price)) => if ask.buys { price - 1 } else { price + 1 },
        (_, Err(error)) => panic!("{label}: no price to limit at, {error}"),
    };

    let results = [Kind::Key, Kind::Program].map(|kind| {
        state.w.svm = saved.clone();
        if kind == Kind::Key {
            state.hand_to_key();
        }
        let before = state.records();
        let closes = ask.only_reduces && (kind == Kind::Key || EQUAL_CLOSE);
        let want = expected(seen, state.terms, ask, closes, limit);
        let (index, got) = state.transaction(kind, ask, limit);
        match (&got, want) {
            (Ok(_), Ok((price, qty))) => {
                let answer = state.w.answer();
                assert_eq!((answer.price, answer.qty), (price, qty), "{label}, {kind:?}: the quote");
                let signed = if ask.buys { qty as i64 } else { -(qty as i64) };
                assert_eq!(state.w.position(state.holder.portfolio), seen.position + signed, "{label}, {kind:?}");
                assert_eq!(state.w.position(pool), pool_position - signed, "{label}, {kind:?}: the pool");
                let reduces = if ask.buys { seen.position < 0 } else { seen.position > 0 };
                let paid = difference(qty, price, state.terms.mark)
                    + if reduces { 0 } else { fee(qty, state.terms.mark, TRADE_FEE_BPS) };
                assert_eq!(money - state.w.money(state.holder.portfolio), paid, "{label}, {kind:?}: money");
            }
            (Err(error), Err(code)) => {
                refused(&state.w, error, index, code, &format!("{label}, {kind:?}"));
                assert_eq!(state.records(), before, "{label}, {kind:?}: a refusal changes nothing");
            }
            _ => panic!("{label}, {kind:?}: {got:?}, expected {want:?}\n{}", state.w.logs.join("\n")),
        }
        (want, state.records(), got.ok())
    });
    state.w.svm = saved;
    let [(key, key_records, key_units), (wallet, wallet_records, wallet_units)] = results;
    if key == wallet {
        assert!(key_records == wallet_records, "{label}: the two end with other records");
    }
    let shown = |r: Filled, units: Option<u64>| match r {
        Ok((price, qty)) => format!("{qty} at {price} ({} CU)", units.unwrap()),
        Err(error) => error.to_string(),
    };
    println!("[close] {label} | {} | key: {} | wallet: {}{}", order.name, shown(key, key_units), shown(wallet, wallet_units),
        if key == wallet { "" } else { " | DIFFERS" });
    [key, wallet]
}

fn profile() -> String {
    std::env::var("HARNESS_PROFILE").unwrap_or_else(|_| "baseline".into())
}

/// Closes: a full pool and a pool between one and two capacities, both directions, a part, the whole and more than the
/// whole, and price limits at and one tick inside the direct price.
#[test]
fn closes_by_a_program_wallet_and_by_a_plain_key() {
    let size = USUAL.size;
    let orders = [
        order("close a fifth", size / 5, true),
        order("close all", size, true),
        order("close twice the position", 2 * size, true),
        Order { name: "close all at the direct price", units: size, only_reduces: true, limit: Limit::Direct },
        Order { name: "close all one tick inside it", units: size, only_reduces: true, limit: Limit::Tighter },
    ];
    let (mut rows, mut differ) = (0, 0);
    for buys in [false, true] {
        for pool in [Pool::Flat, Pool::Room, Pool::Full, Pool::Between, Pool::Twice] {
            let mut state = State::new(&profile(), USUAL, buys, Holds::Against, pool);
            let held = state.w.position(state.w.pool.portfolio).unsigned_abs();
            let label = format!("{} a {}, pool {pool:?} {held}", if buys { "buy" } else { "sell" },
                if buys { "short" } else { "long" });
            for o in orders {
                // above twice the capacity the plain key has no price either
                if pool == Pool::Twice && o.limit != Limit::Any {
                    continue;
                }
                let [key, wallet] = row(&mut state, &label, o);
                rows += 1;
                differ += u32::from(key != wallet);
            }
        }
    }
    println!("[close] {rows} rows, {differ} differ");
    assert_eq!(differ == 0, EQUAL_CLOSE, "{differ} of {rows} rows differ");
}

/// Marks at which the line's price does not fit: a close keeps the cut-off price, an opening is refused. At a mark of 6
/// the band is one tick and both fit.
#[test]
fn closes_where_the_price_is_cut_off() {
    let mut differ = vec![];
    for (mark, capacity) in [(5, 1_000 * ONE), (6, 1_000 * ONE), (MAX_PRICE, ONE)] {
        let terms = Terms { mark, capacity, size: capacity / 10 };
        for buys in [false, true] {
            let mut state = State::new(&profile(), terms, buys, Holds::Against, Pool::Flat);
            let label = format!("{} at a mark of {mark}, pool flat", if buys { "buy" } else { "sell" });
            for o in [order("close a fifth", terms.size / 5, true), order("close all", terms.size, true)] {
                let [key, wallet] = row(&mut state, &label, o);
                if key != wallet {
                    differ.push((mark, buys));
                }
            }
        }
    }
    let today = vec![(5, false), (5, false), (5, true), (5, true), (MAX_PRICE, true), (MAX_PRICE, true)];
    assert_eq!(differ, if EQUAL_CLOSE { vec![] } else { today });
}

/// Openings and increases through the wallet get the room of an opening, as from a plain key, and a claim of "only
/// reduce" that is not true fills nothing. These rows hold whatever the switch says.
#[test]
fn an_opening_or_an_increase_never_gets_the_room_of_a_close() {
    let size = USUAL.size;
    for buys in [false, true] {
        for holds in [Holds::Nothing, Holds::Along] {
            for pool in [Pool::Room, Pool::Full, Pool::Between] {
                let mut state = State::new(&profile(), USUAL, buys, holds, pool);
                let held = state.w.position(state.w.pool.portfolio).unsigned_abs();
                let label = format!("{} holding {holds:?}, pool {pool:?} {held}", if buys { "buy" } else { "sell" });
                let [key, wallet] = row(&mut state, &label, order("open or add", size, false));
                assert_eq!(key, wallet, "{label}");
                if pool == Pool::Room {
                    assert!(matches!(wallet, Ok((_, qty)) if qty < size), "{label}: {wallet:?}");
                } else {
                    assert_eq!(wallet, Err("Custom(114)"), "{label}");
                }
                let [key, wallet] = row(&mut state, &label, order("claim to reduce", size, true));
                assert!(key.is_err() && wallet.is_err(), "{label}: {key:?} {wallet:?}");
            }
        }
    }
}
