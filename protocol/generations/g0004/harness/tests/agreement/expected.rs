// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! What every field has to be, worked out from what was sent.

use std::collections::BTreeMap;

use solana_address::Address;
use solana_signer::Signer;

use crate::lean::{self, argument, constant};
use crate::scenario::{places, Scene, A, BASE_FEED, QUOTE_FEED};
use crate::world::{CORE, DECIMALS, FEED_PROGRAM, MINT, NOW};

pub const FIRST_PRICE: u64 = 123_456_789;
pub const QUOTE_PRICE: u64 = 1_000_000;
const MARKET_SLOT: u64 = 100;
const PRICE_SLOT: u64 = 101;

fn map<const N: usize>(entries: [(&str, String); N]) -> BTreeMap<String, String> {
    entries.into_iter().map(|(name, value)| (name.to_string(), value)).collect()
}

fn n(value: u64) -> String {
    value.to_string()
}

fn k(value: Address) -> String {
    value.to_string()
}

fn zero() -> String {
    Address::default().to_string()
}

pub fn dex(s: &Scene, next_market: u64) -> BTreeMap<String, String> {
    let tag = (constant("core", "TAG_DEX_VAULT") as u32).to_le_bytes();
    let bump = Address::find_program_address(&[&tag, s.dex.pubkey().as_ref()], &CORE).1;
    map([
        ("vaultBump", n(bump.into())), ("decimals", n(DECIMALS.into())), ("allowFreeze", n(0)), ("reserved", n(0)),
        ("quoteMint", k(MINT)), ("vaultPda", k(s.vault)), ("nextMarketId", n(next_market)),
    ])
}

pub fn created_market(s: &Scene) -> BTreeMap<String, String> {
    let call = "createFirstMarket";
    let number = |field| n(argument(call, field));
    let key = |field| k(lean::key_argument(call, field));
    map([
        ("status", n(constant("core", "STATUS_ACTIVE"))), ("reserved", n(0)), ("maxFrontBps", number("maxFrontBps")),
        ("marketId", n(1)), ("dex", k(s.dex.pubkey())), ("oracleAuth", k(s.authority)),
        ("rewardRecipient", key("rewardRecipient")), ("insuranceAuth", key("insuranceAuth")),
        ("bufferAuth", key("bufferAuth")), ("rentTo", key("rentTo")), ("imBps", number("imBps")),
        ("mmBps", number("mmBps")), ("liqFeeBps", number("liqFeeBps")), ("tradeFeeBps", number("tradeFeeBps")),
        ("maxMoveBps", number("maxMoveBps")), ("maxOi", number("maxOi")), ("minMm", number("minMm")),
        ("maxStaleness", number("maxStaleness")), ("fundingCfg", number("fundingCfg")), ("markPrice", n(0)),
        ("lastOracleSlot", n(MARKET_SLOT)), ("premiumEwma", n(constant("core", "PREM_ZERO"))),
        ("kLong", n(constant("core", "K_ZERO"))), ("kShort", n(constant("core", "K_ZERO"))), ("oiLong", n(0)),
        ("oiShort", n(0)), ("rawBasisLong", n(0)), ("rawBasisShort", n(0)), ("activeLegs", n(0)),
        ("realizedPool", n(0)), ("insurance", n(0)), ("totalPosPnl", n(0)), ("insFronted", n(0)), ("buffer", n(0)),
        ("rewardAccrued", n(0)), ("resolvedNum", n(0)), ("resolvedDen", n(0)), ("remLong", n(0)), ("remShort", n(0)),
        ("premiumSlot", n(0)), ("fundingOwed", n(constant("core", "K_ZERO"))),
    ])
}

/// The first price starts both sides' indices at the price.
fn index(price: u64) -> (u64, u64) {
    let scaled = price * constant("core", "K_SCALE");
    (constant("core", "K_ZERO") + scaled, constant("core", "K_ZERO") - scaled)
}

pub fn priced_market(s: &Scene) -> BTreeMap<String, String> {
    let (long, short) = index(FIRST_PRICE);
    let mut market = created_market(s);
    for (field, value) in [("markPrice", FIRST_PRICE), ("lastOracleSlot", PRICE_SLOT), ("kLong", long), ("kShort", short)] {
        market.insert(field.to_string(), n(value));
    }
    market
}

pub fn adapter(s: &Scene) -> BTreeMap<String, String> {
    let call = "adapterInit";
    let number = |field| n(argument(call, field));
    let tag = (constant("adapter", "TAG_ORAC_AUTH") as u32).to_le_bytes();
    let bump = Address::find_program_address(&[&tag, s.adapter.pubkey().as_ref()], &crate::world::ADAPTER).1;
    let flags = ["FLAG_HAS_QUOTE", "FLAG_PIN_FID", "FLAG_PIN_QFID", "FLAG_HYBRID_AH"]
        .iter().map(|f| constant("adapter", f)).sum();
    let time = |age: u64| n(NOW as u64 - age);
    map([
        ("pdaBump", n(bump.into())), ("feedType", number("feedType")), ("quoteFeedType", number("quoteFeedType")),
        ("flags", n(flags)), ("percProg", k(CORE)), ("market", k(s.first.pubkey())), ("feedAccount", k(BASE_FEED)),
        ("maxFeedAge", number("maxFeedAge")), ("maxConfBps", number("maxConfBps")), ("feedOwner", k(FEED_PROGRAM)),
        ("feedId", k(lean::key_argument(call, "feedId"))), ("quoteFeed", k(QUOTE_FEED)),
        ("quoteFeedOwner", k(FEED_PROGRAM)), ("quoteFeedId", k(lean::key_argument(call, "quoteFeedId"))),
        ("ewmaAlphaBps", number("alphaBps")), ("average", n(FIRST_PRICE)), ("ewmaMaxDevBps", number("maxDevBps")),
        ("movedAt", n(PRICE_SLOT)), ("baseSeen", time(1)), ("baseLive", n(1)), ("baseId", time(1)),
        ("basePrice", n(FIRST_PRICE)), ("baseConf", n(FIRST_PRICE / 100)), ("baseTime", time(1)),
        ("baseLookedAt", n(PRICE_SLOT)), ("quoteSeen", time(2)), ("quoteLive", n(1)), ("quoteId", time(2)),
        ("quotePrice", n(QUOTE_PRICE)), ("quoteConf", n(QUOTE_PRICE / 100)), ("quoteTime", time(2)),
        ("quoteLookedAt", n(PRICE_SLOT)), ("dex", k(s.dex.pubkey())), ("marketId", n(1)),
    ])
}

/// One unit bought at the first price: the notional, and what it asks as margin and fee.
struct Position {
    mm: u64,
    im: u64,
    fee: u64,
}

fn position() -> Position {
    let notional = FIRST_PRICE;
    let share = |bps: u64| (notional * bps).div_ceil(constant("core", "BPS_DEN"));
    let terms = |field| share(argument("createFirstMarket", field));
    Position { mm: terms("mmBps"), im: terms("imBps"), fee: terms("tradeFeeBps") }
}

pub fn open_portfolio(s: &Scene) -> BTreeMap<String, String> {
    let p = position();
    let a = &s.traders[A];
    map([
        ("reserved", n(0)), ("dex", k(s.dex.pubkey())), ("owner", k(a.key.pubkey())), ("matcherCtx", zero()),
        ("capital", n(argument("depositLarge", "amount") - p.fee - p.mm)), ("totalLockedMm", n(p.mm)),
        ("totalMm", n(p.mm)), ("totalIm", n(p.im)),
    ])
}

/// The position of `A` is in the first place; the others are empty.
pub fn open_position(s: &Scene) -> BTreeMap<String, String> {
    let p = position();
    let data = s.w.data(s.traders[A].portfolio.pubkey());
    assert!(places().skip(1).all(|at| data[at..at + lean::size("leg")].iter().all(|b| *b == 0)));
    map([
        ("active", n(1)), ("side", n(constant("core", "SIDE_LONG"))), ("reserved", n(0)), ("reserved2", n(0)),
        ("marketId", n(1)), ("market", k(s.first.pubkey())), ("rawBasis", n(constant("core", "POS_SCALE"))),
        ("entryK", n(index(FIRST_PRICE).0)), ("posPnl", n(0)), ("cachedMm", n(p.mm)), ("cachedIm", n(p.im)),
        ("lockedMm", n(p.mm)),
    ])
}

/// The vault as the Token program made it for Core.
pub fn new_vault(s: &Scene) -> BTreeMap<String, String> {
    map([
        ("mint", k(MINT)), ("owner", k(s.vault)), ("amount", n(0)), ("delegateTag", n(0)), ("delegate", zero()),
        ("state", n(1)), ("nativeTag", n(0)), ("nativeReserve", n(0)), ("delegatedAmount", n(0)),
        ("closeAuthorityTag", n(0)), ("closeAuthority", zero()),
    ])
}

pub fn mint() -> BTreeMap<String, String> {
    map([("supply", n(u64::MAX)), ("decimals", n(DECIMALS.into())), ("initialized", n(1)), ("freezeTag", n(0))])
}
