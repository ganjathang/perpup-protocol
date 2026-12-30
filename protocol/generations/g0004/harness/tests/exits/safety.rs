// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the client refuses to sign without the holder's word, and what it reads from the chain before it builds: the
// least payment, the records behind the configuration, the fill a pool can take, other token accounts, curve dust,
// the money after a refresh, free request numbers and a position that only a liquidation ends.

/// The value of the first pool's largest opening: a fifteenth of its capital.
const FIRST_FILL: u64 = TARGET / 15;

/// The pool's two markets and traders with `money` each, at a current price.
fn traded(users: &[(&str, u64)]) -> (World, Pool) {
    let (mut world, p, _) = two_markets();
    for (user, money) in users { world.trader(user, *money); }
    world.priced(&p);
    (world, p)
}

impl World {
    #[track_caller]
    fn opens(&mut self, p: &Pool, user: &str, buys: bool, quantity: u64) { self.trade(p, user, buys, false, quantity); }
    /// The client's row of this holding, the first where there are several.
    #[track_caller]
    fn row(&self, coin: Coin, user: &str, holding: &str) -> serde_json::Value {
        let rows = self.holdings(coin, user);
        rows.iter().find(|h| h["holding"] == holding).unwrap_or_else(|| panic!("{user} has no {holding}: {rows:?}")).clone()
    }
    /// The contracts that the client says a position is worth.
    #[track_caller]
    fn contracts_told(&self, coin: Coin, user: &str) -> u64 { number(&self.row(coin, user, "position")["amount"]) }
}

fn data_byte(ixs: &[Instruction], program: Address, op: u8, at: usize) -> u8 {
    ixs.iter().find(|i| i.program_id == program && i.data[0] == op).expect("the instruction").data[at]
}

#[test]
fn a_redemption_signs_a_least_payment_and_a_bound() {
    let (mut world, p) = traded(&[]);
    let coin = Coin { pool: p };
    let shares = (world.held(&p, "alice") / 4).to_string();
    // What is not named comes from the slippage; a slippage beside two named limits is refused.
    world.command(coin, "alice", "request-redeem", serde_json::json!({ "shares": shares, "slippage": "10" }));
    let both = serde_json::json!({ "shares": shares, "minOut": "1", "maxForfeit": "1", "slippage": "1" });
    world.declines(coin, "alice", "request-redeem", both, "not both");
    let greedy = serde_json::json!({ "shares": shares, "minOut": "1", "maxForfeit": "0", "rentTimes": 100, "maxRent": "1000000" });
    world.declines(coin, "alice", "request-redeem", greedy, "--max-rent");
    // A node that names one rate to build with and another to check with is found out: what is shown is what is signed.
    let turns = serde_json::json!({ "shares": shares, "minOut": "1", "maxForfeit": "0", "rentLater": 2 });
    world.declines(coin, "alice", "request-redeem", turns, "does not add up");
    // What is free is taken unless the holder asks for something else; an explicit 0 stays 0.
    let bounds = serde_json::json!({ "shares": shares, "minOut": "1", "maxForfeit": "0", "nonce": 1 });
    let flags = |world: &World, args: &serde_json::Value| data_byte(&world.command(coin, "alice", "request-redeem", args.clone()), wrapper(), 16, 17);
    assert_eq!(flags(&world, &bounds), TAKE_FREE);
    let mut whole = bounds.clone();
    whole["flags"] = 0.into();
    assert_eq!(flags(&world, &whole), 0);

    world.later(STALE_SLOTS);
    world.ends(coin, "alice");
    world.declines(coin, "alice", "redeem", serde_json::json!({}), "--min");
    let last = |world: &World, args: serde_json::Value| *world.command(coin, "alice", "redeem", args).last().unwrap().data.last().unwrap();
    assert_eq!(last(&world, serde_json::json!({ "minOut": "1" })), 0);
    assert_eq!(last(&world, serde_json::json!({ "minOut": "1", "flags": 1 })), ACCEPT_ZERO);
}

#[test]
fn a_configuration_that_disagrees_with_the_chain_is_refused() {
    let (world, p) = traded(&[]);
    let coin = Coin { pool: p };
    for field in ["register", "core", "adapterProgram", "matcherProgram", "dex", "vault", "quoteMint"] {
        let args = serde_json::json!({ "minOut": "1", "maxForfeit": "1", "site": { field: at("mallory").to_string() } });
        world.declines(coin, "alice", "request-redeem", args, "disagrees");
    }
}

/// The pool holds less on the other side than the holder closes: one fill takes what it holds, a second one the rest.
#[test]
fn a_close_beyond_what_the_pool_holds_is_two_fills() {
    let (mut world, p) = traded(&[("tom", 1_000 * USDC), ("una", 1_000 * USDC)]);
    let coin = Coin { pool: p };
    let size = world.capacity(&p) / 8;
    world.opens(&p, "tom", true, size);
    world.opens(&p, "una", false, size * 2 / 5);
    let tom = portfolio_of("tom");
    let all = serde_json::json!({ "portfolio": tom.to_string(), "limit": "1" });
    let ixs = world.command(coin, "tom", "close", all.clone());
    assert_eq!(ixs.iter().filter(|i| i.program_id == matcher_program()).count(), 1, "the mark is checked for the adding fill");
    assert_eq!(ixs.iter().filter(|i| i.program_id == core() && i.data[0] == 23).count(), 2, "two fills");
    world.does(coin, "tom", "close", all);
    assert!(world.open_position(&p, tom).is_none());
}

#[test]
fn shares_in_another_account_are_found_and_a_cancel_names_a_usable_one() {
    let (mut world, p) = traded(&[]);
    let coin = Coin { pool: p };
    let (mint, held) = (world.share_mint(&p), world.held(&p, "alice"));
    let (own, other, moved) = (world.shares(&p, "alice"), named("alice's second share account"), held / 4);
    world.seed(own, token_bytes(mint, at("alice"), held - moved));
    world.seed(other, token_bytes(mint, at("alice"), moved));
    let rows = world.holdings(coin, "alice");
    let row = rows.iter().find(|h| h["account"] == other.to_string()).unwrap_or_else(|| panic!("{rows:?}"));
    assert_eq!(number(&row["amount"]), moved);

    let args = serde_json::json!({ "userShares": other.to_string(), "minOut": "1", "maxForfeit": MAX.to_string(), "nonce": 1 });
    world.does(coin, "alice", "request-redeem", args);
    assert_eq!(world.tokens(other), 0);
    // The recorded account is closed; the shares come back to one that is named or to the usual one.
    world.sim.set_account(other, Account::default());
    world.later(CANCEL_AFTER);
    world.does(coin, "alice", "cancel", serde_json::json!({ "nonce": 1 }));
    assert_eq!(world.held(&p, "alice"), held);
}

#[test]
fn the_money_of_a_withdrawal_is_that_after_the_refresh() {
    let (mut world, p) = traded(&[("tom", 100 * USDC)]);
    let coin = Coin { pool: p };
    let size = world.capacity(&p) / 8;
    world.opens(&p, "tom", true, size);
    world.mark_to(&p, world.mark(&p) * 9 / 10);
    let tom = portfolio_of("tom");
    let stale = world.u(tom, pfl::CAPITAL);
    let got = world.does(coin, "tom", "withdraw", serde_json::json!({ "portfolio": tom.to_string() }));
    let stays = world.u(tom, pfl::IM).saturating_sub(world.u(tom, pfl::LOCKED));
    assert_eq!(world.u(tom, pfl::CAPITAL), stays);
    assert!(got > 0 && got + stays < stale, "{got} {stays} {stale}");
}

#[test]
fn an_insolvent_position_is_left_by_liquidation() {
    let (mut world, p) = traded(&[("tom", 12 * USDC + more_fee(FIRST_FILL))]);
    let coin = Coin { pool: p };
    let size = world.capacity(&p);
    world.opens(&p, "tom", true, size);
    world.mark_to(&p, world.mark(&p) * 40 / 100);
    let row = world.row(coin, "tom", "position");
    assert_eq!(row["send"], "liquidate", "{row}");
    world.does(coin, "tom", "liquidate", serde_json::json!({ "portfolio": portfolio_of("tom").to_string() }));
    assert!(world.open_position(&p, portfolio_of("tom")).is_none());
}

/// A request number that is taken is not chosen again.
#[test]
fn a_second_request_takes_free_numbers() {
    let (mut world, p) = traded(&[]);
    let coin = Coin { pool: p };
    let shares = (world.held(&p, "alice") / 4).to_string();
    let args = serde_json::json!({ "shares": shares, "minOut": "1", "maxForfeit": MAX.to_string(), "flags": 0 });
    for _ in 0..2 { world.does(coin, "alice", "request-redeem", args.clone()); }
    assert_eq!(world.holdings(coin, "alice").iter().filter(|h| h["holding"] == "redemption request").count(), 2);
}

/// A sale that pays nothing burns the shares: only with the holder's consent.
#[test]
fn curve_dust_is_sold_only_when_the_holder_accepts_nothing() {
    let mut world = World::with_head(&[]);
    world.run(|w| step_open_at(w, &site_a()));
    world.run(|w| step_buy(w, &site_a(), "alice", 10_000_000));
    let coin = Coin { pool: Pool::new(site_a(), 0) };
    world.declines(coin, "alice", "sell", serde_json::json!({}), "--min");
    let args = serde_json::json!({ "shares": "1", "minOut": "0" });
    world.declines(coin, "alice", "sell", args.clone(), "nothing");
    let mut accepted = args;
    accepted["flags"] = 1.into();
    let shares = shares_of("alice", world.curve(&site_a()).key(crv::SHARES));
    let held = world.tokens(shares);
    assert_eq!(world.does(coin, "alice", "sell", accepted), 0);
    assert_eq!(world.tokens(shares), held - 1);
}

/// A holder of shares alone, in a running market whose pool cannot pay its loss.
#[test]
fn a_pool_that_cannot_pay_is_liquidated_by_its_holder() {
    let (mut world, p) = traded(&[("tom", 1_000 * USDC)]);
    let coin = Coin { pool: p };
    let size = world.capacity(&p);
    world.opens(&p, "tom", true, size);
    // The loss of the pool's money is written into the account, as in `lp/differential.rs`.
    world.patch_u64(p.portfolio, pfl::CAPITAL, USDC);
    world.mark_to(&p, world.mark(&p) * 14 / 10);
    let row = world.row(coin, "alice", "pool shares");
    assert_eq!((row["send"].as_str(), row["portfolio"].as_str()), (Some("liquidate"), Some(p.portfolio.to_string().as_str())), "{row}");
    world.does(coin, "alice", "liquidate", serde_json::json!({ "portfolio": row["portfolio"] }));
}

/// Anyone makes the lookup table of a market with the client, and the client then finds that the one which the
/// configuration names carries all of the market's accounts.
#[test]
fn anyone_makes_the_lookup_table_of_a_market() {
    let (mut world, p) = traded(&[("tom", 1_000 * USDC)]);
    let coin = Coin { pool: p };
    world.pass(2);
    let ixs = world.command(coin, "tom", "lookup-table", serde_json::json!({}));
    let table = ixs[0].accounts[0].pubkey;
    // the harness's slot hashes stand still: give them the slot that the client named
    let mut hashes = world.data(SLOT_HASHES);
    hashes[8..16].copy_from_slice(&(world.now().0 - 1).to_le_bytes());
    let lamports = world.rent(hashes.len());
    let owner = "Sysvar1111111111111111111111111111111111111".parse().unwrap();
    world.sim.set_constructed(SLOT_HASHES, Account { lamports, data: hashes, owner, executable: false, rent_epoch: 0 });
    let out = world.sends("tom", &ixs);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    world.pass(1);
    let named = serde_json::json!({ "site": { "lookupTable": table.to_string() } });
    world.declines(coin, "tom", "lookup-table", named, "carries all accounts of this market already");
}
