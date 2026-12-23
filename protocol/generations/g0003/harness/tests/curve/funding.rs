// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The funding rule of section 0 for every account that Open creates, and for the two
// accounts the Register creates on their behalf (mint slot at Open, market record at graduation).

/// The Register's own refusal of a creation without lamports; the Curve passes it on unchanged.
const UNFUNDED_BY_REGISTER: u32 = 1277;

/// The state before `Open`, the instruction, and name, address and size of every account it creates.
struct Creations { world: World, ix: Instruction, targets: Vec<(&'static str, Address, usize)> }

fn creations() -> Creations {
    let site = site_a();
    let world = World::with_head();
    Creations { ix: ix_open(&world, &site), world,
        targets: vec![("curve", site.key, 576), ("share mint", site.shares(0), 82), ("reserve escrow", site.escrow(), 165), ("fee escrow", site.fee_escrow(), 165), ("mint slot", slot_key(site.mint), 160)] }
}

/// Lamports at an address without an account. The runtime refuses a transfer that leaves less than the
/// minimum for zero bytes, so no transaction reaches dust today; the balance is written directly.
fn prefund(world: &mut World, target: Address, lamports: u64) {
    let account = Account { lamports, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 };
    if lamports < world.rent(0) { world.sim.set_constructed(target, account) } else { world.sim.set_account(target, account) }
}

impl Creations {
    /// The instruction with these rent terms and this funding of the mint slot.
    fn with(&self, base: u64, per_byte: u64, slot: u64) -> Instruction {
        edited(&self.ix, |d, _| {
            put(d, 35, &base.to_le_bytes());
            put(d, 43, &per_byte.to_le_bytes());
            put(d, 51, &slot.to_le_bytes());
        })
    }
    /// An accepted creation: balance of every new account and the debit of the payer.
    fn accepted(&self, s: &mut Suite, what: &str, proves: &str, prefunded: &[(Address, u64)], (base, per_byte, slot): (u64, u64, u64)) {
        let mut world = self.world.clone();
        for (k, lamports) in prefunded { prefund(&mut world, *k, *lamports); }
        let present: Vec<u64> = self.targets.iter().map(|(_, k, _)| world.lamports(*k)).collect();
        let fund = |name: &str, size: usize| if name == "mint slot" { slot } else { base + per_byte * size as u64 };
        let before = world.lamports(opener().pubkey());
        let row = s.accepted(&mut world, &format!("Open: {what}"), proves, self.with(base, per_byte, slot), &[&opener()]);
        let mut debit = 0;
        for ((name, k, size), present) in self.targets.iter().zip(present) {
            let target = fund(name, *size);
            debit += target.saturating_sub(present);
            row.check(world.lamports(*k) == target.max(present), &format!("{name} holds max(present, target)"));
            row.check(world.data(*k).len() == *size, &format!("{name} has {size} bytes"));
        }
        row.check(before - world.lamports(opener().pubkey()) == debit, "the payer is debited the sum of max(0, target - present) and nothing else").metric("debitLamports", debit);
    }
}

fn funding_cases(s: &mut Suite) {
    s.group = "CRV-FUNDING";
    let opener = opener();
    let signers = [&opener];
    let c = creations();
    let (base, per_byte) = c.world.rent_terms();
    let rent = |size: usize| base + per_byte * size as u64;
    let slot = rent(160);
    let normal = (base, per_byte, slot);
    let all = |lamports: &dyn Fn(usize) -> u64| -> Vec<(Address, u64)> { c.targets.iter().map(|(_, k, size)| (*k, lamports(*size))).collect() };
    c.accepted(s, "exact funding", "Every new account gets exactly the rent-exempt minimum", &[], normal);
    c.accepted(s, "overfunding", "An overstated value costs only the payer", &[], (base + 1_000, per_byte, slot + 1_000));
    c.accepted(s, "dust present", "One lamport at each address beforehand counts and does not disturb the creation", &all(&|_| 1), normal);
    c.accepted(s, "lamports already present", "The payer adds only the difference", &all(&|size| rent(size) / 2), normal);
    c.accepted(s, "full minimum present", "The payer adds nothing", &all(&rent), normal);
    c.accepted(s, "more lamports present than the target", "The payer adds nothing and the surplus stays", &all(&|size| rent(size) + 5), normal);
    c.accepted(s, "no funding input and lamports present", "Lamports sent to the addresses beforehand are enough", &all(&rent), (0, 0, 0));
    for (name, k, size) in &c.targets {
        // The other addresses hold their minimum, so only this account can fail.
        let mut world = c.world.clone();
        for (_, other, size) in c.targets.iter().filter(|(_, other, _)| other != k) { prefund(&mut world, *other, rent(*size)); }
        let label: &'static str = Box::leak(format!("Open {name}").into_boxed_str());
        let token = *size == 82 || *size == 165;
        let short = if token { Expect::Code("Token", 0) } else { Expect::Rent(*k, label) };
        let who = if token { "the Token program refuses an account below rent exemption" } else { "the runtime refuses an account below rent exemption" };
        let is_slot = *name == "mint slot";
        let below = if is_slot { (0, 0, slot - 1) } else { (base - 1, per_byte, 0) };
        s.refused(&world, &format!("Open: {name} one lamport short"), c.with(below.0, below.1, below.2), &signers, short.clone(), who);
        for (what, lamports) in [("dust and no funding input", 1), ("half the minimum and no funding input", rent(*size) / 2)] {
            let mut world = world.clone();
            prefund(&mut world, *k, lamports);
            s.refused(&world, &format!("Open: {name}, {what}"), c.with(0, 0, 0), &signers, short.clone(), who);
        }
        let empty = if is_slot { Expect::Code("Register", UNFUNDED_BY_REGISTER) } else { Expect::Code("Curve", 1197) };
        s.refused(&world, &format!("Open: {name} without any funding"), c.with(0, 0, 0), &signers, empty, "the new account would hold nothing and disappear");
    }
    for (what, base, per_byte) in [("product", 0, u64::MAX), ("largest product and a base", u64::MAX, 1), ("smallest product that overflows", 0, u64::MAX / c.targets[0].2 as u64 + 1)] {
        s.code(&c.world, &format!("Open: funding overflow, {what}"), c.with(base, per_byte, slot), &signers, 1190, "rentBase + rentPerByte * size exceeds 64 bits");
    }
    // Every address is checked before any funding, and every funding before the first creation.
    for (name, k, _) in c.targets.iter().filter(|(name, ..)| *name != "mint slot") {
        let position = c.ix.accounts.iter().position(|a| a.pubkey == *k).unwrap();
        for (what, (base, per_byte)) in [("no funding", (0, 0)), ("an overflow", (0, u64::MAX))] {
            let ix = edited(&c.with(base, per_byte, slot), |_, a| a[position].pubkey = named("another address"));
            s.code(&c.world, &format!("Open: {name} at another address and {what}"), ix, &signers, 1191, &format!("the {name} is not at its canonical address")).before_any_call();
        }
        let mut world = c.world.clone();
        let (owner, data) = match *name {
            "curve" => (curve_program(), vec![0; 576]),
            "share mint" => (TOKEN, mint_bytes(site_a().key, 0)),
            _ => (TOKEN, token_bytes(quote(), site_a().key, 0)),
        };
        let lamports = world.rent(data.len());
        world.sim.set_constructed(*k, Account { lamports, data, owner, executable: false, rent_epoch: 0 });
        s.code(&world, &format!("Open: {name} exists already"), c.with(0, 0, 0), &signers, 1191, &format!("an account exists at the address of the {name}")).before_any_call();
    }
    s.refused(&c.world, "Open: largest funding without overflow", c.with(u64::MAX, 0, slot), &signers, Expect::Code("System", 1), "the payer does not hold the stated amount");
    let poor = wallet("poor payer");
    let ix = edited(&c.with(base, per_byte, slot), |_, a| a[0].pubkey = poor.pubkey());
    s.refused(&c.world, "Open: insufficient payer balance", ix, &[&poor], Expect::Code("System", 1), "the payer holds less than the funding");
    // The market record of a graduation: the Curve hands instanceFund to the Register.
    let (base, g) = prepared();
    let rent = base.rent(320);
    let (record, _) = g.site.record();
    let with = |fund: u64| { let mut g = g.clone(); put(&mut g.finalize.data, 1, &fund.to_le_bytes()); g };
    for (what, present, fund) in [("exact", 0, rent), ("overfunded", 0, rent + 1_000), ("dust present", 1, rent), ("full minimum present, no input", rent, 0), ("more present than the target", rent + 5, rent)] {
        let mut world = base.clone();
        if present > 0 { prefund(&mut world, record, present); }
        let before = world.lamports(opener.pubkey()) + world.lamports(g.reserve_receiver);
        let debit = fund.saturating_sub(present);
        s.graduates(&mut world, &format!("market record: {what}"), "The record is funded once", &with(fund))
            .check(world.lamports(record) == fund.max(present), "the record holds max(present, target)")
            .check(before - world.lamports(opener.pubkey()) == debit, "the payer is debited max(0, fund - present); it also got the rent of the closed receiver");
    }
    s.graduation(&base, "market record: one lamport short", &with(rent - 1), Expect::Rent(record, "market record"), "the runtime refuses an account below rent exemption");
    s.graduation(&base, "market record: without any funding", &with(0), Expect::Code("Register", UNFUNDED_BY_REGISTER), "the new record would hold nothing and disappear");
}
