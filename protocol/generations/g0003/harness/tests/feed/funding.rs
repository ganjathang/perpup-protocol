// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The funding rule of section 0 for the three instructions that create an account.

/// A creation that would leave the address without lamports.
const UNFUNDED: u32 = 1040;

struct Creation { name: &'static str, world: World, ixs: Vec<Instruction>, target: Address, expected: Vec<u8>, fund: usize }

fn creations() -> Vec<Creation> {
    let world = World::ready();
    let m = message(|_| {});
    let (record, bump) = record_of(feed(), &m);
    vec![
        Creation { name: "Observe", world: world.clone(), ixs: signed(&world, feed(), &m), target: record, expected: record_bytes(&m, bump), fund: 1 },
        Creation { name: "InitMintRef", world: world.clone(), ixs: vec![ix_init_ref(feed(), wsol(), 0)], target: ref_key(feed(), wsol()).0, expected: MintRefV1::empty(feed(), wsol()).bytes(), fund: 33 },
        Creation { name: "InitPrice", ixs: vec![ix_init_price(feed(), token(), 0, 0)], target: price_key(feed(), token(), 0).0, expected: empty_price(feed(), token(), 0).bytes(), fund: 2, world },
    ]
}

impl Creation {
    /// The creation paid by a wallet that pays no transaction fee.
    fn paid(&self, payer: Address, fund: u64) -> Vec<Instruction> {
        let mut ixs = self.ixs.clone();
        let ix = ixs.last_mut().unwrap();
        put64(&mut ix.data, self.fund, fund);
        ix.accounts[0].pubkey = payer;
        ixs
    }
}

/// Lamports at an address without an account. The runtime refuses a transfer that leaves less than
/// the minimum for zero bytes, so a smaller balance is a constructed state.
fn prefund(world: &mut World, target: Address, lamports: u64) {
    let account = Account { lamports, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 };
    if lamports < world.rent(0) { world.sim.set_constructed(target, account) } else { world.sim.set_account(target, account) }
}

fn funding_cases(s: &mut Suite) {
    s.group = "FUNDING";
    let payer = stranger();
    for c in creations() {
        let rent = c.world.rent(c.expected.len());
        let half = rent / 2;
        // Name, lamports already present, fund, balance of the new account.
        for (name, present, fund, balance, what) in [
            ("exact funding", 0, rent, rent, "the payer adds the rent-exempt minimum"),
            ("overfunding", 0, rent + 1_000, rent + 1_000, "an overstated value costs only the payer"),
            ("dust present", 1, rent, rent, "one lamport sent beforehand counts and does not disturb the creation"),
            ("lamports already present", half, rent, rent, "the payer adds only the difference"),
            ("the full minimum present", rent, rent, rent, "the payer adds nothing"),
            ("more lamports present than the target", rent + 5, rent, rent + 5, "the payer adds nothing"),
            ("no funding input and the full minimum present", rent, 0, rent, "lamports sent to the address beforehand are enough"),
        ] {
            let mut world = c.world.clone();
            if present > 0 { prefund(&mut world, c.target, present); }
            let before = world.lamports(payer.pubkey());
            s.case(&mut world, &format!("{}: {name}", c.name), &format!("The new account is funded once: {what}"), &c.paid(payer.pubkey(), fund), &[&payer], Expect::Ok, "")
                .wrote(&world, &[(c.target, c.expected.clone(), "new account")], &[payer.pubkey()])
                .check(world.lamports(c.target) == balance, "the account holds the expected lamports")
                .check(before - world.lamports(payer.pubkey()) == balance - present, "the payer is debited max(0, fund - present) and nothing else")
                .check(world.sim.get_account(&c.target).is_some_and(|a| a.owner == feed()), "the account belongs to the FEED");
        }
        let label: &'static str = Box::leak(format!("{} account", c.name).into_boxed_str());
        let mut refuse = |name: &str, present: u64, payer: &Keypair, fund: u64, expect: Expect, condition: &str| {
            let mut world = c.world.clone();
            if present > 0 { prefund(&mut world, c.target, present); }
            s.case(&mut world, &format!("{}: {name}", c.name), &format!("{} is refused: {condition}", c.name), &c.paid(payer.pubkey(), fund), &[payer], expect, condition)
                .check(world.lamports(c.target) == present && world.data(c.target).is_empty(), "no account exists afterwards");
        };
        refuse("no funding at an empty address", 0, &payer, 0, Expect::Code("Feed", UNFUNDED), "the new account would hold nothing and disappear");
        refuse("one lamport below the minimum", 0, &payer, rent - 1, Expect::Rent(c.target, label), "the runtime refuses an account one lamport below rent exemption");
        refuse("one lamport", 0, &payer, 1, Expect::Rent(c.target, label), "a nonzero balance is judged by the runtime");
        refuse("dust and no funding input", 1, &payer, 0, Expect::Rent(c.target, label), "the new account would hold one lamport");
        refuse("lamports present and a target one lamport short", half, &payer, rent - 1, Expect::Rent(c.target, label), "present and added lamports together miss the minimum by one");
        refuse("largest funding value", 0, &payer, u64::MAX, Expect::Code("System", 1), "the payer does not hold the stated amount");
        refuse("insufficient payer balance", 0, &wallet("poor payer"), rent, Expect::Code("System", 1), "the payer holds less than the funding");
    }
}
