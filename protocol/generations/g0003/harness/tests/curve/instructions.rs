// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions in the account order and data layout of section 7, and those of the Register that
// prepare a state.

fn w(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn r(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn ws(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn rs(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, true) }
fn curve_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction { Instruction { program_id: curve_program(), accounts, data } }
fn edited(ix: &Instruction, change: impl FnOnce(&mut Vec<u8>, &mut Vec<AccountMeta>)) -> Instruction {
    let mut ix = ix.clone();
    change(&mut ix.data, &mut ix.accounts);
    ix
}
fn compute_limit(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend(units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

// Register

fn ix_initialize(world: &World, target: u64, fee: u64) -> Instruction {
    let mut d = vec![0u8];
    d.extend(operator().pubkey().as_ref());
    for v in [target, fee, 0, world.rent(256)] { d.extend(v.to_le_bytes()); }
    Instruction { program_id: register(), accounts: vec![ws(bootstrap().pubkey()), w(config_key()), r(SYSTEM)], data: d }
}
fn ix_set_params(world: &World, target: u64, fee: u64) -> Instruction {
    let mut d = vec![1u8];
    for v in [u64_at(&world.data(config_key()), 168), target, fee] { d.extend(v.to_le_bytes()); }
    Instruction { program_id: register(), accounts: vec![rs(operator().pubkey()), w(config_key())], data: d }
}
fn ix_propose(world: &World, wrapper: Address, release: Address) -> Instruction {
    let mut d = vec![5u8];
    d.extend(world.head_version().to_le_bytes());
    for v in [1u16, 1, TIME_OFFSET as u16, SLOT_OFFSET as u16] { d.extend(v.to_le_bytes()); }
    d.extend((EVIDENCE_SIZE as u32).to_le_bytes());
    d.push(3);
    d.extend(SCHEMA.to_le_bytes());
    d.extend(of_release(ids::POLICY));
    d.extend(sha(&[b"qualification package"]));
    d.extend(world.rent(544).to_le_bytes());
    let mut a = vec![rs(operator().pubkey()), ws(opener().pubkey()), w(config_key()), w(release), r(SYSTEM)];
    for p in [wrapper, verifier(), feed()] { a.extend([r(p), r(programdata(p))]); }
    a.extend([r(quote()), r(TOKEN), r(key(of_release(ids::VAULT))), r(key(of_release(ids::PRE_STATE)))]);
    for p in ids::COMPONENTS[..3].iter().map(|k| key(of_release(*k))) { a.extend([r(p), r(programdata(p))]); }
    let mut ix = Instruction { program_id: register(), accounts: a, data: d };
    ix.accounts[0].is_signer = true;
    ix
}
fn ix_activate(release: Address) -> Instruction {
    Instruction { program_id: register(), accounts: vec![rs(operator().pubkey()), w(config_key()), w(release)], data: vec![6] }
}

/// The market of `site` is resolved, so the mint may open its next epoch.
fn ix_mark_resolved(site: &Site, release: Address, market: Address, pool: Address) -> Instruction {
    Instruction { program_id: register(), accounts: vec![w(slot_key(site.mint)), w(site.record().0), r(verifier()), r(release), r(market), r(pool)], data: vec![10] }
}

// Curve

/// The opening with `terms` behind the fields that every line has; `ix_open` of a line is in its `curve/opening.rs`.
fn ix_open_with(world: &World, site: &Site, terms: &[u64]) -> Instruction {
    let (base, per_byte) = world.rent_terms();
    let slot = world.data(slot_key(site.mint));
    // The curve that holds the slot, or the last market record.
    let last = match slot.len() { 160 if key_at(&slot, 48) != ZERO => w(key_at(&slot, 48)), 160 => r(key_at(&slot, 80)), _ => r(SYSTEM) };
    let mut d = vec![0u8];
    d.extend(site.mint.as_ref());
    d.extend(site.epoch.to_le_bytes());
    for v in [base, per_byte, world.rent(160)].iter().chain(terms) { d.extend(v.to_le_bytes()); }
    curve_ix(d, vec![ws(opener().pubkey()), w(site.key), w(site.shares(0)), w(site.escrow()), w(site.fee_escrow()), r(quote()), r(TOKEN), r(SYSTEM),
        r(config_key()), w(slot_key(site.mint)), r(register()), r(site.mint), last])
}
/// A purchase that accepts any number of shares, bound to the state of now.
fn ix_buy(world: &World, site: &Site, user: &str, spend: u64) -> Instruction {
    let c = world.curve(site);
    let mut d = vec![1u8];
    d.extend(spend.to_le_bytes());
    d.extend(0u64.to_le_bytes());
    d.extend(site.epoch.to_le_bytes());
    d.extend(c.nonce().to_le_bytes());
    d.extend(c.u(crv::TERMS).to_le_bytes());
    d.extend(world.destination(site).1.to_le_bytes());
    let shares = c.key(crv::SHARES);
    curve_ix(d, vec![rs(wallet(user).pubkey()), w(site.key), w(shares), w(shares_of(user, shares)), r(quote()), w(site.escrow()), w(quote_of(user)),
        w(site.fee_escrow()), r(TOKEN), r(config_key())])
}
fn ix_sell(world: &World, site: &Site, user: &str, amount: u64, accept_zero: bool) -> Instruction {
    let mut d = vec![3u8];
    d.extend(amount.to_le_bytes());
    d.extend(0u64.to_le_bytes());
    d.push(u8::from(accept_zero));
    let shares = world.curve(site).key(crv::SHARES);
    curve_ix(d, vec![rs(wallet(user).pubkey()), w(site.key), w(shares), w(shares_of(user, shares)), r(quote()), w(site.escrow()), w(quote_of(user)),
        w(site.fee_escrow()), r(TOKEN)])
}
fn ix_reopen(site: &Site) -> Instruction { curve_ix(vec![5], vec![w(site.key)]) }
fn ix_sweep(site: &Site) -> Instruction {
    curve_ix(vec![12], vec![w(site.key), w(site.escrow()), w(site.fee_escrow()), r(quote()), w(treasury()), r(TOKEN), w(opener().pubkey())])
}
fn ix_recovery(world: &World, site: &Site) -> Instruction {
    curve_ix(vec![13], vec![w(site.key), r(world.curve(site).key(crv::SHARES)), w(site.escrow()), w(site.fee_escrow()), r(quote()), r(TOKEN)])
}
// Test programs and other programs

fn ix_feed_write(k: Address, offset: usize, value: u64) -> Instruction {
    let mut d = (offset as u16).to_le_bytes().to_vec();
    d.extend(value.to_le_bytes());
    Instruction { program_id: feed(), accounts: vec![w(k)], data: d }
}
fn ix_token_transfer(user: &str, from: Address, to: Address, amount: u64) -> Instruction {
    let mut d = vec![3u8];
    d.extend(amount.to_le_bytes());
    Instruction { program_id: TOKEN, accounts: vec![w(from), w(to), rs(wallet(user).pubkey())], data: d }
}
/// A holder burns shares directly in the Token program, outside every instruction of the Curve.
fn ix_token_burn(user: &str, mint: Address, amount: u64) -> Instruction {
    let mut d = vec![8u8];
    d.extend(amount.to_le_bytes());
    Instruction { program_id: TOKEN, accounts: vec![w(shares_of(user, mint)), w(mint), rs(wallet(user).pubkey())], data: d }
}
fn ix_lamports(to: Address, amount: u64) -> Instruction {
    let mut d = vec![2, 0, 0, 0];
    d.extend(amount.to_le_bytes());
    Instruction { program_id: SYSTEM, accounts: vec![ws(opener().pubkey()), w(to)], data: d }
}

/// An instruction that has nothing to do with the Curve.
fn unrelated() -> Instruction { ix_lamports(wallet("stranger").pubkey(), 1) }
