// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What only the FEED suite needs on top of the shared runner: four builds of one program, and the
// comparison of a stored mint reference.

const PROGRAM: &str = "Feed";

fn feed_name(program: Address) -> &'static str {
    if program == local_feed() { "LocalFeed" } else if program == successor() { "SuccessorFeed" } else if program == threshold_feed() { "ThresholdFeed" } else { PROGRAM }
}

impl Steps {
    /// Sends one instruction and compares the result code (0 for success).
    fn send(&mut self, world: &mut World, what: &str, ix: Instruction, code: u32) { self.send_all(world, what, &[ix], code) }
    /// The last instruction is the one whose result counts.
    fn send_all(&mut self, world: &mut World, what: &str, ixs: &[Instruction], code: u32) {
        self.constructed = world.sim.constructed();
        let expect = if code == 0 { Expect::Ok } else { Expect::Code(feed_name(ixs.last().unwrap().program_id), code) };
        let out = send(world, &[], ixs);
        self.transactions += 1;
        self.check(out.matches(&expect), &format!("{what}: expected {expect:?}, got {}", if out.accepted { "success" } else { &out.error }));
        self.check(out.accepted || out.changed.is_empty(), &format!("{what}: a refusal changes nothing"));
    }
    fn stored(&mut self, world: &World, what: &str, feed: Address, expected: &MintRefV1) {
        let (got, want) = (world.reference(feed, expected.mint), expected.bytes());
        let at = got.iter().zip(&want).position(|(a, b)| a != b);
        self.check(got == want, &format!("{what}: the mint reference is byte for byte as expected{}", at.map_or(String::new(), |o| format!(" (first difference at byte {o})"))));
    }
}

impl Suite {
    /// A refusal by the program of `ix` with one of its codes.
    fn refusal(&mut self, world: &World, name: &str, ix: Instruction, code: u32, condition: &str) -> &mut Row {
        let program = feed_name(ix.program_id);
        self.refused(world, name, ix, &[], Expect::Code(program, code), condition)
    }
    /// An `Aggregate` or initialisation that leaves exactly `expected` in the mint reference.
    fn stores(&mut self, world: &mut World, name: &str, proves: &str, ix: Instruction, expected: &MintRefV1) -> &mut Row {
        let (target, bytes) = (ix.accounts.iter().find(|m| m.is_writable && !m.is_signer).expect("a written account").pubkey, expected.bytes());
        let same = world.data(target) == bytes;
        // A signer pays the rent of a new account.
        let payer: Vec<Address> = ix.accounts.iter().filter(|m| m.is_signer).map(|m| m.pubkey).collect();
        let row = self.accepted(world, name, proves, ix, &[]);
        row.wrote(world, &[(target, bytes, "mint reference")], &payer);
        if same { row.check(row.out.changed.is_empty(), "nothing was written"); }
        row
    }
}
