// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the client's rule quotes for a fill, from the accounts as they are.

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
fn client_price(world: &World, p: &Pool, buys: bool, quantity: u64) -> u64 {
    let market = |at| world.u(p.market, at);
    let context = |at| world.u(p.matcher, at);
    let leg = leg_of(world, p.portfolio, p.market);
    let side = leg.as_ref().map_or(0, |leg| u64::from(leg[1]));
    let held = leg.as_ref().map_or(0, |leg| u64_at(leg, 48));
    let money = world.u(p.portfolio, core_at::CAPITAL) + world.u(p.portfolio, core_at::LOCKED);
    let script = r#"
        const [client, money, depth, halfSpread, skew, slope, maxOi, baseCapacity, buys, side, held, qty, mark, band] =
          process.argv.slice(1);
        const {quote} = await import(`${client}/matcher.mjs`);
        const answer = quote({money: BigInt(money), depth: BigInt(depth), halfSpread: BigInt(halfSpread), skew: BigInt(skew),
            slope: BigInt(slope), maxOi: BigInt(maxOi), baseCapacity: BigInt(baseCapacity)},
          {takerBuys: BigInt(buys), oldPrice: 0n, makerSide: BigInt(side), qty: BigInt(qty), mark: BigInt(mark), bandBps: BigInt(band),
            makerContracts: BigInt(held)});
        if (answer.error !== undefined || answer.qty !== BigInt(qty)) process.exit(1);
        console.log(`${answer.price}`);
    "#;
    let numbers = [money, context(184), context(192), context(200), context(208), context(216), context(224), u64::from(buys), side, held,
        quantity, market(core_at::MARK), market(core_at::IM_BPS) - market(core_at::MM_BPS)];
    let out = std::process::Command::new("node").args(["--input-type=module", "-e", script])
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../client"))
        .args(numbers.map(|n| n.to_string())).output().expect("node");
    assert!(out.status.success(), "no quote for {quantity}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().parse().unwrap()
}
