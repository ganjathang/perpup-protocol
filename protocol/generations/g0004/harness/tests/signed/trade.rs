// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The price limit of a trade through Core and the pool's matcher: buying and selling, opening and closing a part. The
// price comes from the client's rule (`client/matcher.mjs`, in exact fractions), and the amounts that the fill moves
// are worked out here. The taker holds a position in a second market, which every packet names.

/// Fields of Core's market, portfolio and leg (`client/core-accounts.mjs`).
mod core_at {
    pub const MARKET_ID: usize = 8; pub const IM_BPS: usize = 208; pub const MM_BPS: usize = 216; pub const FEE_BPS: usize = 232;
    pub const MIN_MM: usize = 256; pub const MARK: usize = 280; pub const PREMIUM: usize = 296; pub const K_LONG: usize = 304;
    pub const K_SHORT: usize = 312; pub const OI_LONG: usize = 320; pub const OI_SHORT: usize = 328; pub const RAW_LONG: usize = 336;
    pub const RAW_SHORT: usize = 344; pub const ACTIVE_LEGS: usize = 352; pub const REWARD: usize = 400; pub const PREMIUM_SLOT: usize = 440;
    pub const FUNDING_OWED: usize = 448;
    pub const CAPITAL: usize = 104; pub const LOCKED: usize = 112; pub const TOTAL_MM: usize = 120; pub const TOTAL_IM: usize = 128;
    pub const LEGS: usize = 136; pub const LEG_SIZE: usize = 96;
}

/// Contracts are in millionths, prices too.
const CONTRACT: u64 = 1_000_000;

/// The record of the position of `portfolio` in `market`, as it is stored.
fn leg_of(world: &World, portfolio: Address, market: Address) -> Option<Vec<u8>> {
    let data = world.data(portfolio);
    data[core_at::LEGS..].chunks(core_at::LEG_SIZE).find(|leg| leg[0] != 0 && key_at(leg, 16) == market).map(<[u8]>::to_vec)
}

/// The price of the pool's matcher for `quantity`, by the client's rule, from the accounts as they are.
fn client_price(world: &World, p: &Pool, buys: bool, closes: bool, quantity: u64) -> u64 {
    let market = |at| world.u(p.market, at);
    let context = |at| world.u(p.matcher, at);
    let leg = leg_of(world, p.portfolio, p.market);
    let side = leg.as_ref().map_or(0, |leg| u64::from(leg[1]));
    let held = leg.as_ref().map_or(0, |leg| u64_at(leg, 48));
    let money = world.u(p.portfolio, core_at::CAPITAL) + world.u(p.portfolio, core_at::LOCKED);
    let script = r#"
        const [client, money, depth, halfSpread, skew, slope, maxOi, baseCapacity, buys, side, held, qty, mark, band, closes] =
          process.argv.slice(1);
        const {quote} = await import(`${client}/matcher.mjs`);
        const answer = quote({money: BigInt(money), depth: BigInt(depth), halfSpread: BigInt(halfSpread), skew: BigInt(skew),
            slope: BigInt(slope), maxOi: BigInt(maxOi), baseCapacity: BigInt(baseCapacity)},
          {takerBuys: BigInt(buys), oldPrice: 0n, makerSide: BigInt(side), qty: BigInt(qty), mark: BigInt(mark), bandBps: BigInt(band),
            makerContracts: BigInt(held)}, closes === 'true');
        if (answer.error !== undefined || answer.qty !== BigInt(qty)) process.exit(1);
        console.log(`${answer.price}`);
    "#;
    let numbers = [money, context(184), context(192), context(200), context(208), context(216), context(224), u64::from(buys), side, held,
        quantity, market(core_at::MARK), market(core_at::IM_BPS) - market(core_at::MM_BPS)];
    let out = std::process::Command::new("node").args(["--input-type=module", "-e", script])
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../client"))
        .args(numbers.map(|n| n.to_string())).arg(closes.to_string()).output().expect("node");
    assert!(out.status.success(), "no quote for {quantity}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().parse().unwrap()
}

/// The margin at the rate at `rate` of the market for `contracts`.
fn margin(world: &World, p: &Pool, contracts: u64, rate: usize) -> u64 {
    if contracts == 0 { return 0; }
    let value = ceil_of(contracts, world.u(p.market, core_at::MARK), CONTRACT);
    ceil_of(value, world.u(p.market, rate), 10_000).max(world.u(p.market, core_at::MIN_MM))
}

#[derive(Clone)]
struct Venue { world: World, p: Pool, other: Pool }

/// One fill of the taker against the pool of the first market, with their position in the second left alone.
fn order(v: &Venue, buys: bool, only_reduces: bool, quantity: u64, limit: u64) -> Instruction {
    let of = |only_reduces: bool, quantity: u64, limit: u64| {
        [&[u8::from(only_reduces), u8::from(buys)][..], &quantity.to_le_bytes(), &limit.to_le_bytes()].concat()
    };
    let data = [vec![23], of(only_reduces, quantity, limit), of(false, 0, 0)].concat();
    core_ix(data, vec![r(dex()), w(portfolio_of("tom")), rs(at("tom")), w(v.p.portfolio), r(matcher_program()), w(v.p.matcher),
        r(INSTRUCTIONS), w(v.p.market), w(v.other.market)])
}

/// The two markets with their pools, and tom with a long in the second. Prices are young and positions settled.
fn venue() -> Venue {
    let (mut world, p, other) = two_markets();
    world.trader("tom", 1_000 * USDC);
    world.priced_round(&p);
    world.priced_round(&other);
    let second = world.capacity(&other) / 8;
    world.trade(&other, "tom", true, false, second);
    assert!(leg_of(&world, portfolio_of("tom"), other.market).is_some());
    Venue { world, p, other }
}

/// Fills `quantity` for tom at the price that the client's rule gives: refused with a limit one tick tighter, accepted
/// with that price as limit, and both portfolios and the market hold what is worked out here. `held` is what tom has in
/// this market before.
fn fill_at_the_limit(v: &mut Venue, label: &str, buys: bool, closes: bool, quantity: u64, held: u64) {
    let (p, tom) = (v.p, portfolio_of("tom"));
    v.world.refresh(&p, p.portfolio);
    let price = client_price(&v.world, &p, buys, closes, quantity);
    let mark = v.world.u(p.market, core_at::MARK);
    assert!(if buys { price > mark } else { price < mark }, "{label}: the price is away from the mark: {price} and {mark}");
    let second = leg_of(&v.world, tom, v.other.market).expect("the second position");
    let second_market = v.world.data(v.other.market);
    let signer = wallet("tom");
    let tighter = if buys { price - 1 } else { price + 1 };
    v.world.refused_untouched(&format!("{label}, one tick tighter"), &[compute_limit(1_400_000), order(v, buys, closes, quantity, tighter)], &[&signer],
        Expect::Runtime("Core", "InvalidArgument"));
    assert_eq!(leg_of(&v.world, tom, v.other.market).as_ref(), Some(&second), "{label}: the second position after the refusal");

    let before = v.world.clone();
    v.world.takes(&format!("{label}, at the limit"), &[compute_limit(1_400_000), order(v, buys, closes, quantity, price)], &[&signer]);
    let world = &v.world;
    let after = |k, at| world.u(k, at);
    let was = |k, at| before.u(k, at);

    // The difference to the mark goes from one side to the other. A fee is taken for what a side opens.
    let difference = ceil_of(quantity, price.abs_diff(mark), CONTRACT);
    let fee = if closes { 0 } else { ceil_of(ceil_of(quantity, mark, CONTRACT), was(p.market, core_at::FEE_BPS), 10_000) };
    assert!(difference > 0 && (closes || fee > 0), "{label}: {difference} and {fee}");
    let left = if closes { held - quantity } else { held + quantity };
    let mm = |contracts| margin(&before, &p, contracts, core_at::MM_BPS);
    let im = |contracts| margin(&before, &p, contracts, core_at::IM_BPS);
    for (name, portfolio, pays, gets, side) in [
        ("tom", tom, difference + fee, 0, if buys != closes { 1 } else { 2 }),
        ("the pool", p.portfolio, fee, difference, if buys != closes { 2 } else { 1 }),
    ] {
        let capital = was(portfolio, core_at::CAPITAL) + gets - pays + mm(held) - mm(left);
        assert_eq!(after(portfolio, core_at::CAPITAL), capital, "{label}: free money of {name}");
        for (word, now, then) in [(core_at::LOCKED, mm(left), mm(held)), (core_at::TOTAL_MM, mm(left), mm(held)), (core_at::TOTAL_IM, im(left), im(held))] {
            assert_eq!(after(portfolio, word), was(portfolio, word) + now - then, "{label}: word {word} of {name}");
        }
        let leg = leg_of(world, portfolio, p.market);
        if left == 0 {
            assert!(leg.is_none(), "{label}: {name}");
            continue;
        }
        let leg = leg.unwrap_or_else(|| panic!("{label}: no position of {name}"));
        let entry = was(p.market, if side == 1 { core_at::K_LONG } else { core_at::K_SHORT });
        assert_eq!((leg[1], u64_at(&leg, 8), u64_at(&leg, 48), u64_at(&leg, 56), u64_at(&leg, 64)),
            (side, was(p.market, core_at::MARKET_ID), left, entry, 0), "{label}: position of {name}");
        assert_eq!((u64_at(&leg, 72), u64_at(&leg, 80), u64_at(&leg, 88)), (mm(left), im(left), mm(left)), "{label}: margins of {name}");
    }

    // Of the market only these words change, and what Funding keeps.
    let mut market = before.data(p.market);
    for word in [core_at::OI_LONG, core_at::OI_SHORT, core_at::RAW_LONG, core_at::RAW_SHORT] { put(&mut market, word, &left.to_le_bytes()); }
    let legs = was(p.market, core_at::ACTIVE_LEGS) + if held == 0 { 2 } else { 0 };
    put(&mut market, core_at::ACTIVE_LEGS, &legs.to_le_bytes());
    put(&mut market, core_at::REWARD, &(was(p.market, core_at::REWARD) + 2 * fee).to_le_bytes());
    let mut got = world.data(p.market);
    for word in [core_at::PREMIUM, core_at::PREMIUM_SLOT, core_at::FUNDING_OWED] { got[word..word + 8].copy_from_slice(&market[word..word + 8]); }
    assert_eq!(got, market, "{label}: the market");

    assert_eq!(world.tokens(vault()), before.tokens(vault()), "{label}: no token moves");
    assert_eq!(leg_of(world, tom, v.other.market), Some(second), "{label}: the second position");
    assert_eq!(world.data(v.other.market), second_market, "{label}: the second market");
}

#[test]
fn the_price_limit_of_a_buy_and_of_a_partial_close_of_it() {
    let mut v = venue();
    let quantity = v.world.capacity(&v.p) / 4;
    fill_at_the_limit(&mut v, "opening a long", true, false, quantity, 0);
    fill_at_the_limit(&mut v, "closing a part of a long", false, true, quantity / 3, quantity);
}

#[test]
fn the_price_limit_of_a_sale_and_of_a_partial_close_of_it() {
    let mut v = venue();
    let quantity = v.world.capacity(&v.p) / 4;
    fill_at_the_limit(&mut v, "opening a short", false, false, quantity, 0);
    fill_at_the_limit(&mut v, "closing a part of a short", true, true, quantity / 3, quantity);
}
