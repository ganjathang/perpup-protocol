// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A deposit signs the most that leaving at once may cost. The program takes it only within that figure; otherwise the
// whole amount goes back. The figure covers the market's buffer, the pool's unpaid gain and the exit fee.

use generation_4_harness::TRADING_FEE_BPS;

/// What leaving at once with `minted` shares, bought for `cost`, loses in a pool that had `total` shares and the money `m`,
/// at the worse of the mark and the look.
fn lost_on_leaving(total: u64, m: Money, minted: u64, cost: u64) -> u64 {
    let gross = part(minted, m.worth_with(m.equity() + cost), total + minted);
    cost - (gross - u64::try_from((u128::from(gross) * EXIT_FEE_BPS).div_ceil(10_000)).unwrap())
}

impl World {
    /// The shares a deposit of `amount` executed now buys, what they cost and what leaving at once would lose.
    fn figure(&self, p: &Pool, amount: u64) -> (u64, u64, u64) {
        let m = self.expected_money(p).expect("a refresh");
        let (total, base) = (self.total(p), m.price());
        let minted = part(amount, total, base);
        let cost = u64::try_from((u128::from(minted) * u128::from(base)).div_ceil(u128::from(total))).unwrap();
        (minted, cost, lost_on_leaving(total, m, minted, cost))
    }
    /// A curve of `target` of Alice's own coin that she buys alone, and its market. Returns the world before it too.
    fn market_of(target: u64) -> (World, World, Pool) {
        let site = Site::with(named("mint A"), Offer { target, ..OFFER }, 0);
        let mut world = World::with_head(&[]);
        let fresh = world.clone();
        world.run(|w| step_open_at(w, &site));
        world.run(|w| step_buy(w, &site, "alice", 2 * target));
        world.round_at(&site, 5_000_000);
        world.must(&[world.ix_reserve(&site, 7)], &[]);
        world.pass(1);
        let g = world.graduation_of(site, 7);
        world.must(&g.ixs(), &[]);
        (fresh, world, g.pool)
    }
    /// Money of `user` in the token account and in Core.
    fn money_of(&self, user: &str) -> i128 {
        let k = portfolio_of(user);
        let core = if self.exists(k) { self.u(k, pfl::CAPITAL) + self.u(k, pfl::LOCKED) } else { 0 };
        i128::from(self.tokens(quote_of(user)) + core)
    }
    /// Prints what each of `users` has gained in money since `before`.
    fn gains(&self, label: &str, before: &World, users: &[&str]) -> Vec<i128> {
        let gains: Vec<i128> = users.iter().map(|u| self.money_of(u) - before.money_of(u)).collect();
        println!("[balances] {label}: {}", users.iter().zip(&gains).map(|(u, g)| format!("{u} {g}")).collect::<Vec<_>>().join(", "));
        gains
    }
    /// A deposit, executed at the next round.
    fn joins_with(&mut self, p: &Pool, d: &Deposit) -> u64 {
        let held = if self.exists(self.shares(p, d.user)) { self.held(p, d.user) } else { 0 };
        let request = self.requests_deposit(p, d);
        self.priced_round(p);
        self.executes(p, request);
        assert!(!self.exists(request));
        self.held(p, d.user) - held
    }
    /// A redemption of everything that takes what is free, executed at the next round.
    fn leaves(&mut self, p: &Pool, user: &'static str, nonce: u32) {
        let request = self.requests_redemption(p, &Redemption { nonce, ..redemption(user, self.held(p, user)) });
        self.priced_round(p);
        self.executes(p, request);
    }
    /// Winds the market down, resolves it and pays every share.
    fn ends_for(&mut self, p: &Pool, traders: &[&str], holders: &[&str]) {
        self.wind_down(p);
        self.resolve(p, traders);
        for user in traders { if self.position(p, portfolio_of(user)).is_some() { self.claim(p, portfolio_of(user)); } }
        for user in holders {
            if !self.exists(self.shares(p, user)) || self.held(p, user) == 0 { continue; }
            self.ok("RedeemResolved", self.ix_redeem_resolved(p, user, self.held(p, user)), &[&wallet(user)]);
        }
    }
}

/// Target of the pool, what is paid into the buffer on top, and the deposit, in USDC.
const POOLS: [(u64, u64, u64); 6] = [(500, 0, 10), (500, 0, 100), (500, 0, 1_000), (500, 5_000, 1_000), (20, 100_000, 1_000), (20, 900_000, 100_000)];

#[test]
fn a_deposit_is_taken_at_its_figure_and_returned_below_it() {
    for (target, added, amount) in POOLS {
        let (_, mut world, p) = World::market_of(target * USDC);
        if added > 0 { world.donate(&p, "alice", true, added * USDC); }
        let request = |world: &mut World, max_loss| {
            let request = world.requests_deposit(&p, &Deposit { max_loss, ..deposit("bob", amount * USDC) });
            world.priced_round(&p);
            request
        };
        let (minted, cost, loss) = world.figure(&p, amount * USDC);
        println!("[figure] pool {target}, added {added}, deposit {amount}: loses {loss} of {cost}");
        for max_loss in [loss - 1, 0, loss] {
            let mut pool = world.clone();
            let before = pool.clone();
            let request = request(&mut pool, max_loss);
            let state = (pool.capital(&p), pool.total(&p));
            pool.executes(&p, request);
            if max_loss < loss {
                assert_eq!((pool.money_of("bob"), pool.held(&p, "bob"), (pool.capital(&p), pool.total(&p))), (before.money_of("bob"), 0, state), "{max_loss}");
            } else {
                assert_eq!(pool.held(&p, "bob"), minted);
                pool.leaves(&p, "bob", 2);
                assert_eq!(before.money_of("bob") - pool.money_of("bob"), i128::from(loss), "leaving at once loses the figure");
            }
        }
    }
}

/// The depositor signs what a normal pool costs, one percent. Alice owns the pool and has paid far more into the buffer:
/// the deposit comes back whole, and when the market has ended everybody has what they had.
#[test]
fn a_large_buffer_gets_nothing_from_a_deposit_that_signed_a_normal_loss() {
    for (target, added, amount) in &POOLS[3..] {
        let (fresh, mut world, p) = World::market_of(target * USDC);
        world.donate(&p, "alice", true, added * USDC);
        let before = world.clone();
        assert_eq!(world.joins_with(&p, &Deposit { max_loss: amount * USDC / 100, ..deposit("bob", amount * USDC) }), 0);
        assert_eq!(world.gains("after the deposit", &before, &["alice", "bob"]), [0, 0]);
        world.ends_for(&p, &[], &["alice", "bob"]);
        let [alice, bob]: [i128; 2] = world.gains(&format!("pool {target}, added {added}, deposit {amount}: market ended"), &fresh, &["alice", "bob"]).try_into().unwrap();
        assert!(alice <= 0 && bob == 0, "{alice} {bob}");
    }
}

/// The figure is that of the execution: money added after the signature counts.
#[test]
fn money_added_after_the_signature_returns_the_deposit() {
    let (_, mut world, p) = World::market_of(500 * USDC);
    let amount = 1_000 * USDC;
    let (_, _, loss) = world.figure(&p, amount);
    let before = world.clone();
    let request = world.requests_deposit(&p, &Deposit { max_loss: loss + amount / 200, ..deposit("bob", amount) });
    world.donate(&p, "alice", true, 5_000 * USDC);
    world.priced_round(&p);
    world.executes(&p, request);
    assert_eq!((world.held(&p, "bob"), world.gains("added after signing", &before, &["bob"])), (0, vec![0]));
}

/// The signed limit is for each deposit; two of them lose no more than both figures together, and no more once the
/// buffer is gone. The last holder pays no exit fee.
#[test]
fn leaving_loses_no_more_than_was_signed() {
    let (_, mut world, p) = World::market_of(500 * USDC);
    world.donate(&p, "alice", true, 5_000 * USDC);
    let before = world.clone();
    let amount = 100 * USDC;
    let mut signed = 0;
    for nonce in [1, 2] {
        world.priced_round(&p);
        let (_, _, loss) = world.figure(&p, amount);
        signed += loss;
        assert!(world.joins_with(&p, &Deposit { nonce, max_loss: loss, ..deposit("bob", amount) }) > 0);
    }
    for (what, drained, alone) in [("as it is", false, false), ("the buffer gone", true, false), ("the last holder", false, true)] {
        let mut pool = world.clone();
        if drained { pool.patch_u64(p.market, mkt::BUFFER, 0); }
        if alone { pool.leaves(&p, "alice", 3); }
        pool.leaves(&p, "bob", 4);
        assert_eq!(pool.held(&p, "bob"), 0);
        let [lost]: [i128; 1] = pool.gains(what, &before, &["bob"]).try_into().unwrap();
        assert!(-lost <= i128::from(signed), "{what}: {lost} of {signed}");
    }
}

/// Alice opposes two accounts of her own in the running market, and the buffer pays what the losing one lacks. A deposit
/// that signed a normal loss is not in the pool.
/// The notional of a position follows the pool's ceiling, so larger positions take a larger market.
#[test]
fn a_buffer_paid_out_through_own_positions_takes_nothing_from_a_returned_deposit() {
    for (target, sizes) in [(500, [50, 40, 30, 20, 10, 5]), (20_000, [1_000, 800, 600, 400, 200, 100]),
        (500_000, [40_000, 30_000, 20_000, 10_000, 5_000, 2_000])] {
        own_positions_against_a_returned_deposit(target * USDC, sizes);
    }
}

fn own_positions_against_a_returned_deposit(target: u64, sizes: [u64; 6]) {
    let (fresh, mut world, p) = World::market_of(target);
    world.donate(&p, "alice", true, 10_000 * USDC);
    assert_eq!(world.joins_with(&p, &Deposit { max_loss: 100 * USDC, ..deposit("bob", 10_000 * USDC) }), 0);
    let names = ["l0", "s0", "l1", "s1", "l2", "s2"];
    let mut rounds = 0;
    for pair in names.chunks(2) {
        let (long, short) = (pair[0], pair[1]);
        world.priced_round(&p);
        let mark = world.mark(&p);
        let found = sizes.into_iter().find_map(|value| {
            let mut probe = world.clone();
            let fee = value * USDC * TRADING_FEE_BPS / 10_000;
            probe.trader(long, value * USDC * 34 / 100 + fee);
            probe.trader(short, value * USDC + fee);
            let quantity = part(value * USDC, 1_000_000, mark);
            let ix = core_ix([&[11, 0, 0][..], &quantity.to_le_bytes(), &0u64.to_le_bytes()].concat(),
                vec![r(dex()), w(portfolio_of(long)), w(portfolio_of(short)), rs(at(long)), rs(at(short)), w(p.market)]);
            send(&mut probe, &[&wallet(long), &wallet(short)], &[compute_limit(1_400_000), ix]).accepted.then_some(probe)
        });
        let Some(next) = found else { break };
        world = next;
        println!("[coverage] own positions of a market of {target}: round {rounds} opened");
        world.mark_to(&p, mark / 5 * 2);
        world.must(&[core_ix(vec![12], vec![r(dex()), w(portfolio_of(long)), w(p.market)]), world.ix_refresh(&p, portfolio_of(short))], &[]);
        rounds += 1;
    }
    assert!(rounds > 0, "{target}");
    world.priced_round(&p);
    world.ends_for(&p, &names[..2 * rounds], &["alice", "bob"]);
    let own: i128 = names[..2 * rounds].iter().map(|u| world.money_of(u) - i128::from(WALLET_QUOTE)).sum();
    let [alice, bob]: [i128; 2] = world.gains("own positions", &fresh, &["alice", "bob"]).try_into().unwrap();
    println!("[balances] own positions, market of {target}: Alice with her {} accounts {}", 2 * rounds, alice + own);
    assert!(alice + own <= 0 && bob == 0, "{alice} {own} {bob}");
}

/// The instruction without the signed loss is no instruction of this program.
#[test]
fn a_deposit_without_a_signed_loss_is_refused() {
    let (mut world, p) = World::graduated();
    world.share_account("bob", world.share_mint(&p));
    let mut ix = world.ix_request_deposit(&p, &deposit("bob", 10 * USDC));
    ix.data.truncate(29);
    world.refused("29 bytes", ix, &[&wallet("bob")], "Wrapper", ERR_MALFORMED);
}

/// The model of `../../model/deposit.mjs` against the program: each committed vector is written into the accounts of a
/// pool between the request and the execution.
#[test]
fn the_program_takes_what_the_deposit_vectors_say() {
    let cases: serde_json::Value = serde_json::from_str(include_str!("../../../model/deposit-vectors.json")).unwrap();
    let cases = cases.as_array().unwrap();
    let (flat, p) = World::graduated();
    let (mut taken, mut returned) = (0, 0);
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let word = |field: &str| case[field].as_u64().unwrap_or_else(|| panic!("{name}: {field}"));
        let [supply, equity, buffer, amount, max_loss] = ["supply", "equity", "buffer", "amount", "maxLoss"].map(word);
        let mut world = flat.clone();
        world.seed(quote_of("bob"), token_bytes(quote(), at("bob"), amount));
        let mint = world.share_mint(&p);
        let request = world.requests_deposit(&p, &Deposit { max_loss, ..deposit("bob", amount) });
        world.priced_round(&p);
        world.patch_u64(mint, 36, supply);
        world.patch_u64(p.portfolio, pfl::CAPITAL, equity);
        world.patch_u64(p.market, mkt::BUFFER, buffer);
        world.patch_u64(p.market, mkt::REWARD, 0);
        world.patch_u64(p.key, pol::FEE_CARRY, 0);
        world.patch_u64(vault(), 64, 1_000_000_000 * USDC);
        let had = world.held(&p, "bob");
        world.executes(&p, request);
        let told = &case["expected"];
        let number = |field: &str| told[field].as_u64().unwrap();
        let (minted, cost) = if told["returned"].is_null() { taken += 1; (number("minted"), number("cost")) } else { returned += 1; (0, 0) };
        assert_eq!((world.held(&p, "bob") - had, world.tokens(quote_of("bob")), world.total(&p)), (minted, amount - cost, supply + minted), "{name}");
    }
    println!("[coverage] deposit vectors: {taken} taken, {returned} returned");
    assert!(taken > 20 && returned > 20);
}
