// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions in the account order and data layout of sections 6, 6.1, 6.2 and 14.2.

const NAMES: [&str; 13] = ["Initialize", "SetParams", "ProposeOperator", "AcceptOperator", "CancelOperator", "ProposeRelease", "ActivateRelease",
    "CancelRelease", "ReserveCurve", "CommitGraduation", "MarkResolved", "RecommendMarket", "ClearRecommendation"];

fn w(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn r(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn ws(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn rs(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, true) }
fn register_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: register(), accounts, data }
}

fn ix_initialize(operator: Address, target: u64, fee: u64, notice: u64, fund: u64) -> Instruction {
    let mut d = vec![0u8];
    d.extend(operator.as_ref());
    for v in [target, fee, notice, fund] {
        d.extend(v.to_le_bytes());
    }
    register_ix(d, vec![ws(bootstrap().pubkey()), w(config_key()), r(SYSTEM)])
}
fn ix_set_params(signer: Address, version: u64, target: u64, fee: u64) -> Instruction {
    let mut d = vec![1u8];
    for v in [version, target, fee] {
        d.extend(v.to_le_bytes());
    }
    register_ix(d, vec![rs(signer), w(config_key())])
}
fn ix_propose_operator(signer: Address, new: Address, expiry: i64) -> Instruction {
    let mut d = vec![2u8];
    d.extend(new.as_ref());
    d.extend(expiry.to_le_bytes());
    register_ix(d, vec![rs(signer), w(config_key())])
}
/// `pending` is the pending release, or the system program when there is none.
fn ix_accept_operator(new: Address, pending: Address) -> Instruction {
    register_ix(vec![3], vec![rs(new), w(config_key()), if pending == SYSTEM { r(SYSTEM) } else { w(pending) }])
}
fn ix_cancel_operator(signer: Address) -> Instruction {
    register_ix(vec![4], vec![rs(signer), w(config_key())])
}

fn ix_propose(world: &World, b: &Bundle) -> Instruction {
    let mut d = vec![5u8];
    d.extend(world.config().head_version.to_le_bytes());
    for v in [b.handover, b.verifier_iface, b.time_offset, b.slot_offset] {
        d.extend(v.to_le_bytes());
    }
    d.extend(b.min_size.to_le_bytes());
    d.push(b.components.len() as u8);
    d.extend(b.schema.to_le_bytes());
    d.extend(b.policy);
    d.extend(b.qualification);
    d.extend(world.rent(544).to_le_bytes());
    let mut a = vec![rs(operator().pubkey()), ws(keeper().pubkey()), w(config_key()), w(release_key(world.config().next_sequence)), r(SYSTEM)];
    for p in [b.wrapper, b.verifier, b.feed] {
        a.extend([r(p), r(programdata(p))]);
    }
    a.extend([r(key(ids::QUOTE_MINT)), r(TOKEN), r(b.vault), r(b.pre_state)]);
    for p in &b.components {
        a.extend([r(*p), r(programdata(*p))]);
    }
    register_ix(d, a)
}
fn ix_activate(signer: Address, release: Address) -> Instruction {
    register_ix(vec![6], vec![rs(signer), w(config_key()), w(release)])
}
fn ix_cancel_release(signer: Address, release: Address) -> Instruction {
    register_ix(vec![7], vec![rs(signer), w(config_key()), w(release)])
}

/// The reservation as the Curve sends it: signed by the curve address through a call.
fn ix_reserve(world: &World, m: &Market) -> Instruction { as_curve(m, reserve_inner(world, m)) }
fn reserve_inner(world: &World, m: &Market) -> Instruction {
    let slot = world.data(slot_key(m.mint));
    let last = if slot.len() == 160 { key_at(&slot, 80) } else { SYSTEM };
    let (curve, bump) = m.curve();
    let mut d = vec![8u8];
    d.extend(m.mint.as_ref());
    d.extend(m.epoch.to_le_bytes());
    d.push(bump);
    d.extend(world.rent(160).to_le_bytes());
    register_ix(d, vec![rs(curve), ws(keeper().pubkey()), r(config_key()), w(slot_key(m.mint)), r(SYSTEM), r(last)])
}
fn ix_commit(world: &World, m: &Market) -> Instruction { as_curve(m, commit_inner(world, m)) }
fn commit_inner(world: &World, m: &Market) -> Instruction {
    let config = world.config();
    let (curve, bump) = m.curve();
    let mut d = vec![9u8];
    d.extend(m.mint.as_ref());
    d.extend(m.epoch.to_le_bytes());
    d.push(bump);
    d.extend(config.head_version.to_le_bytes());
    d.extend(m.unit.to_le_bytes());
    for k in [m.market, m.aux, m.pool, m.share_mint, m.evidence] {
        d.extend(k.as_ref());
    }
    d.extend(world.rent(320).to_le_bytes());
    register_ix(d, vec![rs(curve), ws(keeper().pubkey()), r(config_key()), r(config.head), w(slot_key(m.mint)), w(m.record()), r(SYSTEM)])
}
fn ix_mark_resolved(m: &Market, release: Address) -> Instruction {
    register_ix(vec![10], vec![w(slot_key(m.mint)), w(m.record()), r(key(ids::VERIFIER)), r(release), r(m.market), r(m.pool)])
}
fn ix_recommend(signer: Address, m: &Market, release: Address) -> Instruction {
    register_ix(vec![11], vec![rs(signer), r(config_key()), w(slot_key(m.mint)), r(m.record()), r(key(ids::VERIFIER)), r(release), r(m.market), r(m.aux),
        r(m.context), r(m.adapter), r(m.evidence), r(m.reference), r(m.pool)])
}
fn ix_clear(signer: Address, mint: Address) -> Instruction {
    register_ix(vec![12], vec![rs(signer), r(config_key()), w(slot_key(mint))])
}

/// `inner` sent through the test program at `proxy`, which signs for the first account with
/// `[tag, seed, index, bump]`. A repeated account must have its first position below 16.
fn forwarded(proxy: Address, tag: &[u8; 4], seed: Address, index: u16, bump: u8, inner: Instruction) -> Instruction {
    let mut data = tag.to_vec();
    data.extend(seed.as_ref());
    data.extend(index.to_le_bytes());
    data.push(bump);
    data.extend(&inner.data);
    let mut accounts = inner.accounts;
    accounts[0].is_signer = false;
    accounts.push(r(inner.program_id));
    Instruction { program_id: proxy, accounts, data }
}
fn as_curve(m: &Market, inner: Instruction) -> Instruction {
    forwarded(curve_program(), b"curv", m.mint, m.epoch, m.curve().1, inner)
}
/// An operator that is a program-derived address, for example of a multisig program.
fn derived_operator() -> (Address, u8) {
    pda(operator_proxy(), &[b"oper", named("multisig").as_ref(), &7u16.to_le_bytes()])
}
fn as_derived_operator(inner: Instruction) -> Instruction {
    forwarded(operator_proxy(), b"oper", named("multisig"), 7, derived_operator().1, inner)
}

fn compute_limit(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend(units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

fn instruction_name(ix: &Instruction) -> String {
    let opcode = |d: &[u8]| match d.first() {
        None => "empty data".to_string(),
        Some(op) => NAMES.get(usize::from(*op)).map_or("unknown opcode", |n| n).to_string(),
    };
    if ix.program_id == register() {
        return format!("Register.{}", opcode(&ix.data));
    }
    if ix.program_id == COMPUTE_BUDGET {
        return "ComputeBudget.SetComputeUnitLimit".into();
    }
    let through = if ix.program_id == curve_program() { "Curve" } else { "OperatorProxy" };
    format!("{through} -> Register.{}", opcode(&ix.data[39..]))
}
