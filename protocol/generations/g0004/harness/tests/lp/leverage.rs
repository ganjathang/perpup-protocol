// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A market of each leverage an offer can name, from its curve to the last share: the largest opening, the liquidation
// at the maintenance margin, the close and the redemptions.

/// The fee of a takeover, in basis points of the value taken.
const TAKEOVER_FEE_BPS: u64 = 50;
/// The smallest step of a price that the venues show here.
const PRICE_STEP: u64 = 10;
/// The trader's collateral.
const COLLATERAL: u64 = 5 * USDC;

fn value_of(contracts: u64, mark: u64) -> u64 { u64::try_from((u128::from(contracts) * u128::from(mark)).div_ceil(u128::from(CONTRACT))).unwrap() }
fn rate_of(amount: u64, bps: u64) -> u64 { u64::try_from((u128::from(amount) * u128::from(bps)).div_ceil(10_000)).unwrap() }

impl World {
    /// A market of `leverage`, from the opening of its curve.
    fn with_leverage(leverage: u8) -> (Self, Pool) {
        let site = Site::with(named("mint A"), Offer { leverage, ..OFFER }, 0);
        let mut world = Self::reserved_for(&site, &[]);
        let g = world.graduation_of(site, 7);
        world.must(&g.ixs(), &[]);
        world.priced_round(&g.pool);
        (world, g.pool)
    }
    /// The margin of `contracts` at the mark and the market's rate at `rate`.
    fn margin_of(&self, p: &Pool, contracts: u64, rate: usize) -> u64 {
        if contracts == 0 { return 0; }
        rate_of(value_of(contracts, self.mark(p)), self.u(p.market, rate)).max(self.u(p.market, core_at::MIN_MM))
    }
    /// The client's preview of an opening of `contracts` for a buyer with `money`: the matcher's price by the client's
    /// rule, the trading fee and the initial margin.
    fn preview_fits(&self, p: &Pool, money: u64, contracts: u64) -> bool {
        let mut world = self.clone();
        world.checked(p);
        world.refresh(p, p.portfolio);
        let spread = value_of(contracts, client_price(&world, p, true, contracts) - world.mark(p));
        let fee = rate_of(value_of(contracts, world.mark(p)), world.u(p.market, core_at::FEE_BPS));
        money >= spread + fee + world.margin_of(p, contracts, core_at::IM_BPS)
    }
    /// What Core answers to one opening, or nothing where it takes it.
    fn opening(&mut self, p: &Pool, user: &str, contracts: u64) -> Option<String> {
        let mut world = self.clone();
        world.checked(p);
        world.refresh(p, p.portfolio);
        let trade = world.ix_trade(p, user, true, false, contracts);
        let out = send(&mut world, &[&wallet(user)], &[compute_limit(1_400_000), trade]);
        if out.accepted { *self = world; return None; }
        Some(format!("{} {}", out.program, out.error))
    }
    /// Free and locked money of a portfolio.
    fn money_in(&self, k: Address) -> u64 { self.u(k, pfl::CAPITAL) + self.u(k, pfl::LOCKED) }
    /// Everything that the margin of its positions does not hold leaves the portfolio of `user`.
    fn takes_out(&mut self, p: &Pool, user: &str) -> u64 {
        let k = portfolio_of(user);
        self.refresh(p, k);
        let amount = self.money_in(k) - self.u(k, pfl::IM);
        let mut accounts = vec![r(dex()), w(k), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)];
        if self.position(p, k).is_some() { accounts.push(r(p.market)); }
        let before = self.tokens(quote_of(user));
        self.must(&[core_ix([&[7][..], &amount.to_le_bytes()].concat(), accounts)], &[&wallet(user)]);
        assert_eq!(self.tokens(quote_of(user)) - before, amount);
        amount
    }
}

/// The whole way of one market of `leverage`.
fn a_market_from_its_curve_to_the_end(leverage: u8, margins: (u64, u64)) {
    let (mut world, p) = World::with_leverage(leverage);
    assert_eq!((world.u(p.market, core_at::IM_BPS), world.u(p.market, core_at::MM_BPS)), margins);
    for user in ["tom", "una"] { world.trader(user, if user == "tom" { COLLATERAL } else { 500 * USDC }); }
    let (tom, una) = (portfolio_of("tom"), portfolio_of("una"));

    // 1. The largest opening, found on the chain, is the one that the preview gives; one atom more is refused.
    let (mut fits, mut fails) = (0, world.capacity(&p));
    assert!(world.clone().opening(&p, "tom", fails).is_some(), "one fill can hold more than the collateral carries");
    while fails - fits > 1 {
        let middle = fits + (fails - fits) / 2;
        if world.clone().opening(&p, "tom", middle).is_none() { fits = middle; } else { fails = middle; }
    }
    let largest = fits;
    assert!(world.preview_fits(&p, COLLATERAL, largest), "{leverage}x: the preview refuses {largest}");
    assert!(!world.preview_fits(&p, COLLATERAL, largest + 1), "{leverage}x: the preview takes {}", largest + 1);
    let refusal = world.clone().opening(&p, "tom", largest + 1).expect("one more is refused");
    assert!(refusal.starts_with("Core ") && refusal.contains(&format!("Custom({NO_MONEY})")), "{refusal}");
    assert_eq!(world.opening(&p, "tom", largest), None);
    assert_eq!(world.stands_for(&p, tom), largest);
    let mark = world.mark(&p);
    println!("[measure] {leverage}x: largest {largest} contracts, worth {}, with {COLLATERAL} at {mark}", value_of(largest, mark));

    // 2. Holders of the pool take what the reserve leaves while the position is open.
    for (nonce, user) in (1..).zip(HOLDERS) {
        let shares = world.held(&p, user);
        let request = world.requests_redemption(&p, &Redemption { nonce, ..redemption(user, shares) });
        world.priced_round(&p);
        world.executes(&p, request);
    }
    let left = world.money(&p);
    assert!(world.total(&p) > 0 && left.equity() >= left.reserve() && left.equity() - left.reserve() <= 1 + left.reserve() / 100, "{leverage}x: {left:?}");

    // 3. The liquidation price: the highest price step at which the money is below the maintenance margin.
    world.refresh(&p, tom);
    let money = world.money_in(tom);
    let least = world.u(p.market, core_at::MIN_MM);
    let below = |price: u64| money < value_of(largest, mark - price) + rate_of(value_of(largest, price), margins.1).max(least);
    let (mut low, mut high) = (mark / 3 / PRICE_STEP, mark / PRICE_STEP);
    assert!(below(low * PRICE_STEP) && !below(high * PRICE_STEP));
    while high - low > 1 {
        let middle = (low + high) / 2;
        if below(middle * PRICE_STEP) { low = middle; } else { high = middle; }
    }
    let liquidation = low * PRICE_STEP;
    assert!(rate_of(value_of(largest, liquidation), margins.1) > least, "{leverage}x: the rate decides, not the market's least margin");
    println!("[measure] {leverage}x: liquidation at {liquidation}, {} basis points under the entry", (mark - liquidation) * 10_000 / mark);
    let take = |world: &World| world.ix_take(&p, "tom", "una");
    let mut above = world.clone();
    above.mark_to(&p, liquidation + PRICE_STEP);
    let ixs = take(&above);
    let out = send(&mut above, &[&wallet("una")], &ixs);
    assert!(out.matches(&Expect::Code("Core", HEALTHY)), "{leverage}x above the price: {} {}", out.program, out.error);

    world.mark_to(&p, liquidation);
    for k in [tom, p.portfolio] { world.refresh(&p, k); }
    let equity = world.money_in(tom);
    assert_eq!(equity, money - value_of(largest, mark - liquidation), "{leverage}x: the loss");
    let (pool_before, fees_before, takers) = (world.money_in(p.portfolio), world.u(p.market, core_at::REWARD), world.money_in(una));
    let pool_position = world.stands_for(&p, p.portfolio);
    let ixs = take(&world);
    world.must(&ixs, &[&wallet("una")]);
    let (rest, taken) = (world.stands_for(&p, tom), world.stands_for(&p, una));
    assert_eq!(rest + taken, largest);
    let fee = u64::try_from(u128::from(taken) * u128::from(liquidation) / u128::from(CONTRACT) * u128::from(TAKEOVER_FEE_BPS) / 10_000).unwrap();
    assert!(taken > 0 && fee > 0);
    assert_eq!((world.money_in(tom), world.money_in(una)), (equity - fee, takers + fee), "{leverage}x: the fee goes to the taker");
    assert!(world.money_in(tom) >= world.margin_of(&p, rest, core_at::MM_BPS), "{leverage}x: what is left is covered");
    assert_eq!((world.money_in(p.portfolio), world.u(p.market, core_at::REWARD), world.stands_for(&p, p.portfolio)),
        (pool_before, fees_before, pool_position), "{leverage}x: the pool and its fees stay");

    // 4. Both close, their money leaves, and the holders take everything.
    for user in ["tom", "una"] {
        let quantity = world.stands_for(&p, portfolio_of(user));
        if quantity > 0 { world.trade(&p, user, false, true, quantity); }
        assert_eq!(world.stands_for(&p, portfolio_of(user)), 0);
        assert!(world.takes_out(&p, user) > 0);
        assert_eq!(world.money_in(portfolio_of(user)), 0);
    }
    for (nonce, user) in (10..).zip(HOLDERS) {
        let shares = world.held(&p, user);
        if shares == 0 { continue; }
        let request = world.requests_redemption(&p, &Redemption { nonce, ..redemption(user, shares) });
        world.priced_round(&p);
        world.executes(&p, request);
    }
    assert_eq!((world.total(&p), world.capital(&p)), (0, 0), "{leverage}x: nothing stays in the pool");
}

#[test]
fn a_market_of_leverage_two_runs_from_its_curve_to_the_last_share() { a_market_from_its_curve_to_the_end(2, (5_000, 2_500)); }

#[test]
fn a_market_of_leverage_three_runs_from_its_curve_to_the_last_share() { a_market_from_its_curve_to_the_end(3, (3_334, 1_667)); }
