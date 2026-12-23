// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Single transactions with the second books beside them. A rehearsal on a copy may help to write a
// transaction; what it must pay and leave comes from the books.

#[derive(Clone)]
struct Booked { world: World, books: Shadow }
impl std::ops::Deref for Booked { type Target = World; fn deref(&self) -> &World { &self.world } }
impl std::ops::DerefMut for Booked { fn deref_mut(&mut self) -> &mut World { &mut self.world } }

/// The books after a transaction, or the refusal they demand.
type Said = Result<Shadow, (usize, Refusal)>;

impl Booked {
    fn new() -> Self {
        let world = World::graduated();
        let mut books = Shadow::new();
        books.opens(&Opening::usual(pool_a(), &world));
        Self { world, books }
    }
    fn says(&self, ixs: &[Instruction]) -> Said {
        let mut next = self.books.clone();
        next.follow(&Sight { world: &self.world, depth: 2 * DEPTH }, ixs).map(|()| next)
    }
    fn must(&mut self, ixs: &[Instruction], signers: &[&Keypair]) {
        let next = self.says(ixs).unwrap_or_else(|refusal| panic!("the books refuse a setup step: {refusal:?}"));
        self.world.must(ixs, signers);
        self.books = next;
        let wrong = self.books.differences(&self.world);
        assert!(wrong.is_empty(), "after {:?}: {}", ixs.iter().map(instruction_name).collect::<Vec<_>>(), wrong.join("; "));
    }
    fn newcomer(&mut self, user: &'static str, sol: u64) {
        self.world.newcomer(user, sol);
        self.books.person(user);
    }
    fn trader(&mut self, user: &'static str, stake: u64) {
        self.newcomer(user, SOL);
        let lamports = self.rent(976);
        self.sim.set_account(portfolio_of(user), Account { lamports, data: vec![0; 976], owner: core(), executable: false, rent_epoch: 0 });
        self.must(&[core_ix(vec![5], vec![w(dex()), w(portfolio_of(user)), rs(at(user))]), ix_collateral(user, 6, stake)], &[&wallet(user)]);
    }
    fn crank(&mut self, p: &Pool) { if self.books.venues[0].updated != N::from(self.now().0) { self.must(&[self.ix_crank(p)], &[]); } }
    fn refresh(&mut self, p: &Pool, k: Address) { if self.position(p, k).is_some() { self.must(&[self.ix_refresh(p, k)], &[]); } }
}

impl Suite {
    /// Dora sends one transaction; the books say beforehand what it does.
    fn sends(&mut self, b: &mut Booked, name: &str, proves: &str, ixs: &[Instruction], expect: Expect, condition: &str) -> &mut Row {
        let said = b.says(ixs);
        self.case_by(&mut b.world, &dora(), name, proves, ixs, &[], expect, condition);
        self.reconciles(b, said)
    }
    /// The same with every lamport named.
    fn pays(&mut self, b: &mut Booked, name: &str, proves: &str, ixs: &[Instruction], names: &Names) -> Flow {
        let said = b.says(ixs);
        let flow = self.paid_by(&mut b.world, &dora(), name, proves, ixs, names);
        self.reconciles(b, said);
        flow
    }
    /// Holds the last case against the books.
    fn reconciles(&mut self, b: &mut Booked, said: Said) -> &mut Row {
        let row = self.rows.last_mut().unwrap();
        let refusal = said.as_ref().err();
        row.check(agrees(refusal, &row.out), format!("the books expect the same answer {}", refusal.map_or(String::new(), |(_, (program, code))| format!("{program} {code}"))).trim_end());
        if let (true, Ok(next)) = (row.out.accepted, said) { b.books = next; }
        let (wrong, (numbers, silent)) = (b.books.differences(&b.world), b.books.blind(&b.world, None));
        row.check(wrong.is_empty(), format!("every number of the programs is the one of the books {}", wrong.join("; ")).trim_end());
        row.check(silent.is_empty(), format!("one atom more in any of the {numbers} numbers of the books is reported by its name {}", silent.join(", ")).trim_end())
    }
}
