// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Where the collateral is after a run: every token account of the quote mint, and the vault by the records of Core
// that back it, as Core's `owedBy` counts them.

/// Collateral of one place, and whose it is. `account` and `part` together name it once.
#[derive(Clone, Debug, serde::Serialize)]
struct Line { account: String, part: String, whose: String, amount: u64 }

#[derive(Clone, Debug, Default, serde::Serialize)]
struct Accounting {
    /// What each wallet and the treasury gained or lost since the start.
    changed: Vec<(String, i128)>,
    /// What the token accounts that are not the vault hold: fees held and requests that wait or are owed.
    held: Vec<Line>,
    /// The vault, record by record of Core. The pool's money is split by the shares.
    vault: Vec<Line>,
}

impl World {
    /// Every token account of the collateral with its balance.
    fn quotes(&self) -> std::collections::BTreeMap<Address, u64> {
        self.sim.owned_by(&TOKEN).into_iter().filter_map(|k| {
            let d = self.data(k);
            (d.len() == 165 && key_at(&d, 0) == quote()).then(|| (k, self.tokens(k)))
        }).collect()
    }
}

/// The wallets and pool accounts of a run, by name.
fn wallets() -> Vec<(String, Address)> {
    HOLDERS.into_iter().chain(TRADERS).map(|u| (u.to_string(), quote_of(u))).chain([("treasury".to_string(), treasury())]).collect()
}
fn pools(start: &Start) -> [(&'static str, Pool); 2] { [("A", start.p), ("B", start.other)] }

/// The money that one account of Core records for the DEX, by Core's `owedBy` (`Core/Audit/Accounts.lean` of the
/// pinned upstream): a market's pool, insurance, fees and buffer, a portfolio's free and locked money. No other account
/// records any.
fn owed_by(data: &[u8]) -> Option<u64> {
    if data.len() == 456 && data[..4] == *b"MKTP" && key_at(data, 16) == dex() {
        Some([360, mkt::INSURANCE, mkt::REWARD, mkt::BUFFER].map(|at| u64_at(data, at)).iter().sum())
    } else if data.len() == 904 && data[..4] == *b"PFLO" && key_at(data, 8) == dex() {
        Some(u64_at(data, pfl::CAPITAL) + u64_at(data, pfl::LOCKED))
    } else {
        None
    }
}
/// The name a record of Core has in the lines.
fn record_name(start: &Start, k: Address) -> String {
    for (m, p) in pools(start) {
        if p.market == k { return format!("market {m}"); }
        if p.portfolio == k { return format!("pool {m}"); }
    }
    let user = HOLDERS.into_iter().chain(TRADERS).find(|u| portfolio_of(u) == k).map_or_else(|| k.to_string(), str::to_string);
    format!("portfolio of {user}")
}

/// The holder's shares of the pool that are not redeemed: held, or asked back and not yet executed.
fn holding_of(p: &Pool, world: &World, user: &str) -> u64 {
    let request = p.request(at(user), NONCE);
    // A request that owes a payout was executed.
    let waits = world.exists(request) && world.data(request)[req::KIND] == REDEMPTION && world.u(request, 184) == 0;
    world.held(p, user) + if waits { world.u(request, 144) } else { 0 }
}

fn line(account: impl Into<String>, part: impl Into<String>, whose: impl Into<String>, amount: u64) -> Line {
    Line { account: account.into(), part: part.into(), whose: whose.into(), amount }
}

fn accounting(start: &Start, world: &World) -> Accounting {
    let (before, now) = (start.world.quotes(), world.quotes());
    let of = |m: &std::collections::BTreeMap<Address, u64>, k| m.get(&k).copied().unwrap_or(0);
    let changed = wallets().into_iter()
        .map(|(name, k)| (name, i128::from(of(&now, k)) - i128::from(of(&before, k))))
        .filter(|(_, n)| *n != 0).collect();
    let mut held = vec![];
    let mut vault = vec![];
    for (m, p) in pools(start) {
        let fees = world.u(p.key, pol::HELD);
        if fees > 0 { held.push(line(format!("fee escrow {m}"), "held fees", "treasury", fees)); }
        for user in HOLDERS {
            let request = p.request(at(user), NONCE);
            if world.exists(request) {
                let data = world.data(request);
                let waiting = if data[req::KIND] == 0 { u64_at(&data, 144) } else { 0 };
                let owed = u64_at(&data, 184);
                for (part, amount) in [("pending deposit", waiting), ("owed payout", owed)] {
                    if amount > 0 { held.push(line(format!("deposit escrow {m}"), format!("{part} of {user}"), user, amount)); }
                }
            }
        }
    }
    let mine: Vec<(&str, u64)> = HOLDERS.into_iter().map(|user| (user, holding_of(&start.p, world, user))).collect();
    for k in world.sim.owned_by(&core()) {
        let data = world.data(k);
        if owed_by(&data).is_none() { continue; }
        let name = record_name(start, k);
        if data.len() == 456 {
            // Without a share nobody is left to receive the buffer, and the treasury gets it after the resolution.
            let pool = pools(start).into_iter().find(|(_, q)| q.market == k).unwrap().1;
            let buffer = if world.total(&pool) == 0 { "the treasury, after the resolution" } else { "the pool's holders, after the resolution" };
            for (part, offset, whose) in [("realized pool", REALIZED, "backs booked gains"), ("insurance", mkt::INSURANCE, "the market"),
                ("fees", mkt::REWARD, "four fifths the pool, one fifth the treasury"), ("buffer", mkt::BUFFER, buffer)] {
                vault.push(line(name.clone(), part, whose, u64_at(&data, offset)));
            }
            continue;
        }
        let (capital, margin) = (u64_at(&data, pfl::CAPITAL), u64_at(&data, pfl::LOCKED));
        let Some((m, pool)) = pools(start).into_iter().find(|(_, q)| q.portfolio == k) else {
            let user = name.trim_start_matches("portfolio of ").to_string();
            vault.push(line(name.clone(), "free money", user.clone(), capital));
            vault.push(line(name, "locked margin", user, margin));
            continue;
        };
        let (equity, total) = (capital + margin, world.total(&pool));
        let mut split = 0;
        for (user, shares) in mine.iter().filter(|_| m == "A") {
            let amount = part(*shares, equity, total);
            split += amount;
            vault.push(line(name.clone(), format!("free shares of {user}"), *user, amount));
        }
        let rest = if m == "A" { "free shares, rounding" } else { "free shares" };
        vault.push(line(name, rest, "the holders of its shares", equity - split));
    }
    vault.retain(|l| l.amount > 0);
    for lines in [&mut held, &mut vault] { lines.sort_by(|a, b| (&a.account, &a.part).cmp(&(&b.account, &b.part))); }
    Accounting { changed, held, vault }
}

/// Every token is accounted for: each line once, the vault holds what Core's records count, each token account is what
/// its lines say, and what one account lost another gained.
fn check_accounting(start: &Start, world: &World, a: &Accounting) -> Result<(), String> {
    let (before, now) = (start.world.quotes(), world.quotes());
    let of = |m: &std::collections::BTreeMap<Address, u64>, k| m.get(&k).copied().unwrap_or(0);
    let mut named = std::collections::BTreeSet::new();
    for l in a.held.iter().chain(&a.vault) {
        if !named.insert((&l.account, &l.part)) { return Err(format!("{}, {} is counted twice", l.account, l.part)); }
    }
    let sum = |lines: &[Line], account: &str| lines.iter().filter(|l| l.account == account).map(|l| u128::from(l.amount)).sum::<u128>();
    let mut counted = 0;
    let mut records = std::collections::BTreeSet::new();
    for k in world.sim.owned_by(&core()) {
        let Some(owed) = owed_by(&world.data(k)) else { continue };
        let name = record_name(start, k);
        if sum(&a.vault, &name) != u128::from(owed) { return Err(format!("{name} records {owed}, its lines {}", sum(&a.vault, &name))); }
        counted += u128::from(owed);
        records.insert(name);
    }
    if let Some(l) = a.vault.iter().find(|l| !records.contains(&l.account)) { return Err(format!("{} is no record of Core", l.account)); }
    if u128::from(of(&now, vault())) != counted { return Err(format!("the vault holds {}, Core's records count {counted}", of(&now, vault()))); }
    let mut places = vec![("vault".to_string(), vault(), counted)];
    for (m, p) in pools(start) {
        for (name, k) in [("fee escrow", p.fee_escrow), ("deposit escrow", p.deposit_escrow), ("release escrow", p.release_escrow)] {
            let account = format!("{name} {m}");
            places.push((account.clone(), k, sum(&a.held, &account)));
        }
    }
    for (name, k, counted) in &places {
        if u128::from(of(&now, *k)) != *counted { return Err(format!("the {name} holds {}, its lines {counted}", of(&now, *k))); }
    }
    let mut moved: i128 = 0;
    for (name, k) in wallets() {
        let change = i128::from(of(&now, k)) - i128::from(of(&before, k));
        let listed = a.changed.iter().filter(|(n, _)| *n == name).map(|(_, c)| *c).sum::<i128>();
        if change != listed { return Err(format!("{name} changed by {change}, listed {listed}")); }
        moved += change;
    }
    for (_, k, _) in &places { moved += i128::from(of(&now, *k)) - i128::from(of(&before, *k)); }
    if moved != 0 { return Err(format!("{moved} appeared or vanished")); }
    // No other token account of the collateral changed, and there is no more of it than before.
    let listed: Vec<Address> = places.iter().map(|(_, k, _)| *k).chain(wallets().into_iter().map(|(_, k)| k)).collect();
    for k in before.keys().chain(now.keys()) {
        if !listed.contains(k) && of(&before, *k) != of(&now, *k) { return Err(format!("the account {k} changed")); }
    }
    if !world.sim.conserves(quote()) { return Err("the supply is not the sum of the accounts".into()); }
    Ok(())
}
