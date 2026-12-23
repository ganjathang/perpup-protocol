// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

fn step_open(world: &mut World) -> Step { step_open_at(world, &site_a()) }
fn step_open_at(world: &mut World, site: &Site) -> Step {
    let config = world.data(config_key());
    let ix = ix_open(world, site);
    let mut step = Step::new(ix, Some(opener()));
    let c = CurveV1::opened(site, opener().pubkey(), u64_at(&config, 176), u64_at(&config, 184), u64_at(&config, 168), world.now().1);
    let mut slot = world.data(slot_key(site.mint));
    if slot.is_empty() {
        slot = vec![0; 160];
        put(&mut slot, 0, b"PUMSLOT3");
        slot[8] = pda(register(), &[b"mnts", site.mint.as_ref()]).1;
        put(&mut slot, 16, site.mint.as_ref());
    }
    let overtaken = key_at(&slot, 48);
    slot[9] = site.record().1;
    put(&mut slot, 10, &site.epoch.to_le_bytes());
    put(&mut slot, 48, site.key.as_ref());
    step.wrote = vec![
        (site.key, c.0, "curve"), (site.shares(0), mint_bytes(site.key, 0), "share mint"), (site.escrow(), token_bytes(quote(), site.key, 0), "reserve escrow"),
        (site.fee_escrow(), token_bytes(quote(), site.key, 0), "fee escrow"), (slot_key(site.mint), slot, "mint slot"),
    ];
    if overtaken != ZERO {
        let mut old = world.data(overtaken);
        old[crv::OVERTAKEN] = 1;
        step.wrote.push((overtaken, old, "overtaken curve"));
    }
    step.also = vec![opener().pubkey()];
    step
}

fn step_buy(world: &mut World, site: &Site, user: &str, spend: u64) -> Step {
    let mut c = world.curve(site);
    let mint = c.key(crv::SHARES);
    let account = world.share_account(user, mint);
    let step = Step::new(ix_buy(world, site, user, spend), Some(wallet(user))).named(format!("BuyV1 {user} {spend}"));
    let supply = world.supply(mint);
    let p = match c.purchase(spend) {
        Err(1172) => return step.refused(1172),
        _ if supply == 0 && c.0[crv::OVERTAKEN] == 1 => return step.refused(1198),
        _ if supply == 0 && c.u(crv::RESERVE) > 0 => return step.refused(1171),
        Err(code) => return step.refused(code),
        Ok(p) => p,
    };
    assert!(p.net + p.fee <= spend, "the fee is inside the maximum spend");
    c.bind(world.destination(site));
    c.bought(&p, world.now().1);
    let after = |k, delta: i128| world.with_tokens(k, (i128::from(world.tokens(k)) + delta) as u64);
    let (net, fee, minted) = (i128::from(p.net), i128::from(p.fee), i128::from(p.minted));
    let wrote = vec![
        (site.key, c.0, "curve"), (site.escrow(), after(site.escrow(), net), "reserve escrow"), (site.fee_escrow(), after(site.fee_escrow(), fee), "fee escrow"),
        (quote_of(user), after(quote_of(user), -net - fee), "buyer's quote account"), (account, after(account, minted), "buyer's share account"),
        (mint, world.with_supply(mint, supply + p.minted), "share mint"),
    ];
    Step { wrote, ..step }
}

fn step_sell(world: &mut World, site: &Site, user: &str, shares: u64, accept_zero: bool) -> Step {
    let mut c = world.curve(site);
    let mint = c.key(crv::SHARES);
    let account = world.share_account(user, mint);
    let step = Step::new(ix_sell(world, site, user, shares, accept_zero), Some(wallet(user))).named(format!("SellV1 {user} {shares}"));
    let supply = world.supply(mint);
    let s = match c.sale(shares, supply, accept_zero) { Err(code) => return step.refused(code), Ok(s) => s };
    c.sold(shares, supply, &s);
    let after = |k, delta: i128| world.with_tokens(k, (i128::from(world.tokens(k)) + delta) as u64);
    let (out, fee) = (i128::from(s.out), i128::from(s.fee));
    let wrote = vec![
        (site.key, c.0, "curve"), (site.escrow(), after(site.escrow(), -out), "reserve escrow"), (site.fee_escrow(), after(site.fee_escrow(), fee), "fee escrow"),
        (quote_of(user), after(quote_of(user), out - fee), "seller's quote account"), (account, after(account, -i128::from(shares)), "seller's share account"),
        (mint, world.with_supply(mint, supply - shares), "share mint"),
    ];
    Step { wrote, ..step }
}

fn step_reopen(world: &mut World, site: &Site) -> Step {
    let mut c = world.curve(site);
    let step = Step::new(ix_reopen(site), None);
    if c.phase() != FROZEN { return step.refused(1180); }
    if world.now().1 - (c.u(crv::FROZEN) as i64) < 600 { return step.refused(1181); }
    (c.0[crv::PHASE], c.0[crv::REOPENED]) = (OPEN, 1);
    c.set(crv::FROZEN, 0);
    Step { wrote: vec![(site.key, c.0, "curve")], ..step }
}

fn step_recovery(world: &mut World, site: &Site) -> Step {
    let mut c = world.curve(site);
    let step = Step::new(ix_recovery(world, site), None);
    if c.phase() != OPEN { return step.refused(1182); }
    if world.supply(c.key(crv::SHARES)) != 0 { return step.refused(1193); }
    let reserve = c.u(crv::RESERVE);
    c.restart();
    c.count(crv::OWNERLESS_ACCRUED, reserve);
    c.add(crv::OWNERLESS_HELD, reserve);
    let wrote = vec![
        (site.key, c.0, "curve"), (site.escrow(), world.with_tokens(site.escrow(), world.tokens(site.escrow()) - reserve), "reserve escrow"),
        (site.fee_escrow(), world.with_tokens(site.fee_escrow(), world.tokens(site.fee_escrow()) + reserve), "fee escrow"),
    ];
    Step { wrote, ..step }
}

/// The four amounts of section 7.7 from the opening balances and the opening ledger.
fn step_sweep(world: &mut World, site: &Site) -> Step {
    let mut c = world.curve(site);
    let step = Step::new(ix_sweep(site), None);
    let graduated = c.phase() == GRADUATED;
    let mut wrote = vec![];
    let mut paid = 0;
    let mut settle = |k, left: u64, name| {
        paid += world.tokens(k) - left;
        wrote.push((k, if graduated && left == 0 { vec![] } else { world.with_tokens(k, left) }, name));
    };
    if world.exists(site.escrow()) {
        let reserve = c.u(crv::RESERVE);
        c.count(crv::PAID_DONATIONS, world.tokens(site.escrow()) - reserve);
        settle(site.escrow(), reserve, "reserve escrow");
    }
    if world.exists(site.fee_escrow()) {
        let (held, ownerless) = (c.u(crv::FEE_HELD), c.u(crv::OWNERLESS_HELD));
        let fees = if graduated { held } else { held.saturating_sub(c.buffer_due()) };
        c.count(crv::PAID_DONATIONS, world.tokens(site.fee_escrow()) - held - ownerless);
        c.count(crv::PAID_OWNERLESS, ownerless);
        c.set(crv::OWNERLESS_HELD, 0);
        c.count(crv::PAID_FEES, fees);
        c.sub(crv::FEE_HELD, fees);
        settle(site.fee_escrow(), held - fees, "fee escrow");
    }
    wrote.extend([(site.key, c.0, "curve"), (treasury(), world.with_tokens(treasury(), world.tokens(treasury()) + paid), "treasury")]);
    Step { wrote, also: vec![opener().pubkey()], ..step }
}

/// Quote tokens sent to an escrow without any instruction of the Curve.
fn step_donation(world: &mut World, user: &str, to: Address, amount: u64) -> Step {
    let from = quote_of(user);
    let wrote = vec![(from, world.with_tokens(from, world.tokens(from) - amount), "donor's account"), (to, world.with_tokens(to, world.tokens(to) + amount), "escrow")];
    Step { wrote, ..Step::new(ix_token_transfer(user, from, to, amount), Some(wallet(user))) }.named(format!("donation of {amount}"))
}
fn step_burn(world: &mut World, user: &str, mint: Address, amount: u64) -> Step {
    let account = shares_of(user, mint);
    let wrote = vec![(account, world.with_tokens(account, world.tokens(account) - amount), "holder's shares"), (mint, world.with_supply(mint, world.supply(mint) - amount), "share mint")];
    Step { wrote, ..Step::new(ix_token_burn(user, mint, amount), Some(wallet(user))) }.named(format!("burn of {amount} shares outside the Curve"))
}

/// The ledger rules of the curve, and the share mint and nonce every curve keeps.
fn check_ledger(steps: &mut Steps, world: &World, site: &Site, at: &str) {
    let c = world.curve(site);
    let wrong = c.violations(world.tokens(site.escrow()), world.tokens(site.fee_escrow()));
    steps.check(wrong.is_empty(), format!("{at}: the ledger rules of section 5.2 hold {}", wrong.join(", ")).trim_end());
    steps.check(c.nonce() == 0 && c.key(crv::SHARES) == site.shares(0), &format!("{at}: share mint and nonce are those of the opening"));
}
