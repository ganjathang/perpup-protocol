// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The failing variants of row 66: what happens to a holder when one check is missing. Every state is
// reached with the real Wrapper; then one without the check (sources/wrapper/testing/faults.mjs) stands at
// its address.

impl World {
    fn with_fault(mut self, role: &str) -> Self {
        self.sim.replace_program(wrapper(), &elf(role));
        self
    }
}

fn variant_cases(s: &mut Suite) {
    without_reservation(s);
    by_price_alone(s);
}

/// A collection that does not look whether a lot is only reserved.
fn without_reservation(s: &mut Suite) {
    s.group = "LP-VARIANT-RESERVE";
    let (p, bob) = (pool_a(), wallet("bob"));
    let mut world = World::with_free_cohort();
    let request = world.redeems(&p, &Redemption { nonce: 0, lot: 3, ..redemption("bob", world.balance_of(&p, "bob") / 2) });
    let mut world = world.executable(&p);
    world.settles(&p);
    let mut world = world.with_fault("FAULT_RESERVATION");
    let (execute, cancel, collect) = (world.ix_execute(&p, keeper().pubkey(), request), world.ix_cancel(&p, at("bob"), request, None), world.ix_collect_locked(&p, "bob", 0, 3));
    s.case(&mut world, "the owner collects the lot that is only reserved", "Without the check the lot closes and pays nothing", &[collect], &[&bob], Expect::Ok, "");
    let mut world = world.aged(request, EXPIRY);
    for (name, ix, signers) in [("the request executes", execute, vec![]), ("its owner cancels", cancel, vec![&bob])] {
        s.code(&world, &format!("{name} after the lot is gone"), ix, &signers, 1439, "the shares stay in the escrow for good");
    }
    world.end_market(&p);
    s.code(&world, "the request executes after the market's end", world.ix_execute(&p, keeper().pubkey(), request), &[], 1411, "no list of accounts fits the request any more");
}

/// A cancellation that looks at the price account alone.
fn by_price_alone(s: &mut Suite) {
    s.group = "LP-VARIANT-QUALREF";
    let (p, bob) = (pool_a(), wallet("bob"));
    let mut world = World::graduated();
    let request = world.deposits(&p, &deposit("bob", 9 * USDC));
    world.pass(4);
    world.accept_round(&p, START);
    let mut world = world.aged(request, CANCEL_AFTER_SLOTS).with_fault("FAULT_REFERENCE");
    let ix = world.ix_cancel(&p, at("bob"), request, None);
    s.case(&mut world, "the owner cancels after a newer price was accepted", "Without the reference the owner sees the price first and then withdraws", &[ix], &[&bob], Expect::Ok, "");
}
