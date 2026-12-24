// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One transaction together with what the model says it does: the result, the exact bytes of every
// account it writes, and the accounts that only gain or lose lamports.

struct Step {
    name: String, ixs: Vec<Instruction>, signers: Vec<Keypair>, expect: Expect, condition: &'static str,
    wrote: Vec<(Address, Vec<u8>, &'static str)>, also: Vec<Address>,
}
impl Step {
    fn new(ix: Instruction, signer: Option<Keypair>) -> Self {
        Self { name: instruction_name(&ix), ixs: vec![ix], signers: signer.into_iter().collect(), expect: Expect::Ok, condition: "", wrote: vec![], also: vec![] }
    }
    fn refused(mut self, code: u32) -> Self {
        self.expect = Expect::Code(PROGRAM, code);
        self.condition = "the model refuses this input";
        self
    }
    fn named(mut self, name: String) -> Self { self.name = name; self }
}

/// The checks of a sequence.
#[derive(Default)]
struct Steps { checks: Vec<(bool, String)>, constructed: Vec<String>, transactions: u64 }

impl Steps {
    fn check(&mut self, ok: bool, what: &str) { self.checks.push((ok, what.into())); }
    /// Sends one step and compares every account it may write.
    fn step(&mut self, world: &mut World, step: &Step) { self.step_by(world, &keeper(), step); }
    /// The same with another payer of the network fee.
    fn step_by(&mut self, world: &mut World, payer: &Keypair, step: &Step) {
        self.constructed = world.sim.constructed();
        let signers: Vec<&Keypair> = step.signers.iter().collect();
        let out = send_by(world, payer, &signers, &step.ixs);
        self.transactions += 1;
        let what = format!("step {} {}", self.transactions, step.name);
        self.check(out.matches(&step.expect), &format!("{what}: expected {:?}, got {}", step.expect, if out.accepted { "success" } else { &out.error }));
        if !out.accepted {
            return self.check(out.changed.is_empty(), &format!("{what}: a refusal changes nothing"));
        }
        let wrong: Vec<&str> = step.wrote.iter().filter(|(k, bytes, _)| world.data(*k) != *bytes).map(|(_, _, name)| *name).collect();
        let extra = out.changed.iter().filter(|k| !step.also.contains(k) && !step.wrote.iter().any(|(e, ..)| e == *k)).count();
        self.check(wrong.is_empty() && extra == 0, &format!("{what}: every account is byte for byte as the model says {}", wrong.join(", ")).trim_end().to_string());
    }
}

impl Suite {
    /// One modelled step as a case: result, exact bytes of every written account, nothing else changed.
    fn step(&mut self, world: &mut World, name: &str, proves: &str, step: &Step) -> &mut Row { self.step_by(world, &keeper(), name, proves, step) }
    /// The same with another payer of the network fee.
    fn step_by(&mut self, world: &mut World, payer: &Keypair, name: &str, proves: &str, step: &Step) -> &mut Row {
        let signers: Vec<&Keypair> = step.signers.iter().collect();
        let row = self.case_by(world, payer, name, proves, &step.ixs, &signers, step.expect.clone(), step.condition);
        if row.out.accepted { row.wrote(world, &step.wrote, &step.also); }
        row
    }
    /// Several transactions that show one property together. The result row names no instruction.
    fn sequence(&mut self, name: &str, proves: &str, run: impl FnOnce(&mut Steps)) -> &mut Row {
        let mut steps = Steps::default();
        run(&mut steps);
        let out = Outcome { accepted: true, error: String::new(), program: String::new(), index: -1, rent_account: None, charged: 0, cu: 0, own_cu: 0, bytes: 0, calls: vec![], max_invoke_depth: 0, units: vec![], changed: vec![] };
        let mut row = Row {
            group: self.group, case: name.into(), proves: proves.into(), condition: String::new(), constructed: steps.constructed, instructions: vec![],
            pass: !steps.checks.is_empty(), expect: Expect::Ok, checks: vec![], metrics: Default::default(), measured: false, out,
        };
        for (ok, what) in steps.checks { row.check(ok, &what); }
        row.metric("transactions", steps.transactions);
        self.rows.push(row);
        self.rows.last_mut().unwrap()
    }
}
