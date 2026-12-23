// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The funding rule of section 0 for the four instructions that create an account.

/// A creation that would leave the address without lamports.
const UNFUNDED: u32 = 1277;

struct Creation {
    name: &'static str, world: World, ix: Instruction, signers: Vec<Keypair>, target: Address, size: usize,
    /// Position of the payer and offset of `fund` in the Register's own instruction.
    payer: usize, fund: usize,
}

fn creations() -> Vec<Creation> {
    let all = valid_instructions();
    let m = market_a(0);
    [("Initialize", 0, config_key(), 256, 0, 57), ("ProposeRelease", 5, release_key(1), 544, 1, 94), ("ReserveCurve", 8, slot_key(m.mint), 160, 1, 36),
     ("CommitGraduation", 9, m.record(), 320, 1, 212)]
        .into_iter()
        .map(|(name, opcode, target, size, payer, fund)| {
            let (world, ix, signers) = &all[opcode];
            Creation { name, world: world.clone(), ix: ix.clone(), signers: signers.iter().map(Keypair::insecure_clone).collect(), target, size, payer, fund }
        })
        .collect()
}

impl Creation {
    fn with(&self, payer: Address, fund: u64) -> Instruction {
        edited(&self.ix, |d, a| {
            put(d, self.fund, &fund.to_le_bytes());
            a[self.payer].pubkey = payer;
        })
    }
    /// Initialize is paid by the bootstrap key; the others by a wallet that pays no fee.
    fn payer(&self) -> Keypair { if self.payer == 0 { bootstrap() } else { stranger() } }
}

/// Lamports at an address without an account. The runtime refuses a transfer that leaves less than the
/// minimum for zero bytes, so no transaction reaches dust today; the balance is written directly.
fn prefund(world: &mut World, target: Address, lamports: u64) {
    let account = Account { lamports, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 };
    if lamports < world.rent(0) { world.sim.set_constructed(target, account) } else { world.sim.set_account(target, account) }
}

fn funding_cases(s: &mut Suite) {
    s.group = "FUNDING";
    for c in creations() {
        let rent = c.world.rent(c.size);
        let payer = c.payer();
        let signers: Vec<&Keypair> = c.signers.iter().chain([&payer]).collect();
        let half = rent / 2;
        // name, lamports already present, fund, expected balance of the new account
        for (name, present, fund, balance, what) in [
            ("exact funding", 0, rent, rent, "the payer adds the rent-exempt minimum"),
            ("overfunding", 0, rent + 1_000, rent + 1_000, "an overstated value costs only the payer"),
            ("lamports already present", half, rent, rent, "the payer adds only the difference"),
            ("dust present", 1, rent, rent, "one lamport sent beforehand counts and does not disturb the creation"),
            ("more lamports present than the target", rent + 5, rent, rent + 5, "the payer adds nothing"),
            ("no funding input and lamports present", rent, 0, rent, "lamports sent to the address beforehand are enough"),
        ] {
            let mut world = c.world.clone();
            if present > 0 { prefund(&mut world, c.target, present); }
            let before = world.lamports(payer.pubkey());
            let ix = c.with(payer.pubkey(), fund);
            s.accepted(&mut world, &format!("{}: {name}", c.name), &format!("The new account is funded once: {what}"), ix, &signers)
                .check(world.lamports(c.target) == balance, "the account holds the expected lamports")
                .check(before - world.lamports(payer.pubkey()) == balance - present, "the payer is debited max(0, fund - present) and nothing else")
                .check(world.sim.get_account(&c.target).is_some_and(|a| a.owner == register() && a.data.len() == c.size), "the account has the specified owner and size");
        }
        let label = format!("{} account", c.name);
        let label: &'static str = Box::leak(label.into_boxed_str());
        s.refused(&c.world, &format!("{}: insufficient funding", c.name), c.with(payer.pubkey(), rent - 1), &signers, Expect::Rent(c.target, label), "the runtime refuses an account one lamport below rent exemption");
        for (name, present, fund) in [("dust and no funding input", 1, 0), ("lamports present below the minimum and no funding input", half, 0), ("lamports present and a target one lamport short", half, rent - 1)] {
            let mut world = c.world.clone();
            prefund(&mut world, c.target, present);
            s.refused(&world, &format!("{}: {name}", c.name), c.with(payer.pubkey(), fund), &signers, Expect::Rent(c.target, label), "the new account would hold lamports, but fewer than rent exemption");
        }
        s.code(&c.world, &format!("{}: no funding at all", c.name), c.with(payer.pubkey(), 0), &signers, UNFUNDED, "the new account would hold nothing and disappear");
        // The largest u64 is the largest target one input can state: nothing in the Register can
        // overflow, and the System program refuses the transfer.
        s.refused(&c.world, &format!("{}: largest funding value", c.name), c.with(payer.pubkey(), u64::MAX), &signers, Expect::Code("System", 1), "the payer does not hold the stated amount");
        if c.payer != 0 {
            let poor = wallet("poor payer");
            let signers: Vec<&Keypair> = c.signers.iter().chain([&poor]).collect();
            s.refused(&c.world, &format!("{}: insufficient payer balance", c.name), c.with(poor.pubkey(), rent), &signers, Expect::Code("System", 1), "the payer holds less than the funding");
        } else {
            let more = c.world.lamports(payer.pubkey()) + 1;
            s.refused(&c.world, &format!("{}: insufficient payer balance", c.name), c.with(payer.pubkey(), more), &signers, Expect::Code("System", 1), "the payer holds one lamport less than the funding");
        }
    }
    // An existing slot takes nothing, whatever the input says.
    let mut world = World::graduated();
    world.resolve(&market_a(0));
    let second = market_a(1);
    let ix = edited(&ix_reserve(&world, &second), |d, a| {
        put(d, 36, &u64::MAX.to_le_bytes());
        a[1].pubkey = stranger().pubkey();
    });
    let before = (world.lamports(stranger().pubkey()), world.lamports(slot_key(second.mint)));
    s.accepted(&mut world, "ReserveCurve: existing slot", "An existing slot is reused without any debit", ix, &[&stranger()])
        .check(before == (world.lamports(stranger().pubkey()), world.lamports(slot_key(second.mint))), "payer and slot keep their balances");
}
