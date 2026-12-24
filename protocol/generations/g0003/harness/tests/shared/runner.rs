// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The runner of the program suites: sends a transaction, records what it did and compares it with
// what the case expects. A suite includes this file and defines `World` with a field `sim`,
// `keeper()` as the fee payer, `program_name`, `instruction_name`, and `PROGRAM`, the name of the
// program it is about.

const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const ED25519: Address = Address::from_str_const("Ed25519SigVerify111111111111111111111111111");

#[derive(Clone, Debug, PartialEq)]
enum Expect {
    Ok,
    /// Custom error of a program, named as in `program_name`.
    Code(&'static str, u32),
    /// Runtime error raised by a program.
    Runtime(&'static str, &'static str),
    /// The runtime refuses the transaction because this account ends below rent exemption.
    Rent(Address, &'static str),
}
const UNSIGNED: Expect = Expect::Runtime(PROGRAM, "MissingRequiredSignature");

fn transaction(sim: &Sim, payer: &Keypair, signers: &[&Keypair], ixs: &[Instruction]) -> VersionedTransaction {
    let message = v0::Message::try_compile(&payer.pubkey(), ixs, sim.lookup_tables(), sim.latest_blockhash()).expect("compile");
    let mut all = vec![payer];
    for s in signers {
        if !all.iter().any(|k| k.pubkey() == s.pubkey()) {
            all.push(s);
        }
    }
    VersionedTransaction::try_new(VersionedMessage::V0(message), &all).expect("sign")
}

/// Program whose failure ends the transaction: the first one the runtime reports as failed.
fn failing_program(logs: &[String]) -> String {
    logs.iter().find_map(|l| {
        let (id, tail) = l.strip_prefix("Program ")?.split_once(' ')?;
        tail.starts_with("failed").then(|| id.parse().map_or(id.to_string(), program_name))
    }).unwrap_or_default()
}

struct Outcome {
    accepted: bool, error: String, program: String, index: i64, rent_account: Option<Address>, cu: u64, own_cu: u64, bytes: usize,
    /// Programs called by other programs, in order. Not every suite asks for it.
    #[allow(dead_code)]
    calls: Vec<String>,
    /// Highest invocation depth reported by the runtime. Top-level instructions are at depth 1.
    #[allow(dead_code)]
    max_invoke_depth: u64,
    /// Compute units of every program invocation, in the order in which they ended.
    #[allow(dead_code)]
    units: Vec<(String, u64)>,
    /// Accounts that differ after the transaction. The fee payer counts as changed when anything
    /// but the transaction fee was taken from it.
    changed: Vec<Address>,
    /// Lamports the runtime charged for the transaction.
    #[allow(dead_code)]
    charged: u64,
}

const FEE_PER_SIGNATURE: u64 = 5_000;

/// Fee of the runtime: per signature, those verified by the Ed25519 program included, and the
/// priority fee for the requested compute limit.
fn transaction_fee(signatures: usize, ixs: &[Instruction]) -> u64 {
    let verified: u64 = ixs.iter().filter(|ix| ix.program_id == ED25519).map(|ix| u64::from(ix.data[0])).sum();
    let budget = |tag: u8| ixs.iter().find(|ix| ix.program_id == COMPUTE_BUDGET && ix.data[0] == tag).map_or(0, |ix| {
        let mut value = [0; 8];
        value[..ix.data.len() - 1].copy_from_slice(&ix.data[1..]);
        u64::from_le_bytes(value)
    });
    FEE_PER_SIGNATURE * (signatures as u64 + verified) + (budget(2) * budget(3)).div_ceil(1_000_000)
}

fn send(world: &mut World, signers: &[&Keypair], ixs: &[Instruction]) -> Outcome { send_by(world, &keeper(), signers, ixs) }
/// `payer` pays the network fee.
fn send_by(world: &mut World, payer: &Keypair, signers: &[&Keypair], ixs: &[Instruction]) -> Outcome {
    world.sim.expire_blockhash();
    let tx = transaction(&world.sim, payer, signers, ixs);
    let mut keys: Vec<Address> = tx.message.static_account_keys().to_vec();
    let loaded = tx.message.address_table_lookups().unwrap_or_default();
    let table = |k: &Address| world.sim.lookup_tables().iter().find(|t| t.key == *k).expect("known lookup table");
    // The runtime numbers all writable loaded accounts before the read-only ones.
    for part in [|l: &v0::MessageAddressTableLookup| l.writable_indexes.clone(), |l: &v0::MessageAddressTableLookup| l.readonly_indexes.clone()] {
        keys.extend(loaded.iter().flat_map(|l| part(l).into_iter().map(|i| table(&l.account_key).addresses[usize::from(i)])));
    }
    let bytes = wincode::serialize(&tx).expect("serialize").len();
    let fee = transaction_fee(tx.signatures.len(), ixs);
    let mut before: Vec<Option<Account>> = keys.iter().map(|k| world.sim.get_account(k)).collect();
    before[0].as_mut().expect("fee payer").lamports -= fee;
    let result = world.sim.send_transaction(tx);
    let logs = match &result { Ok(m) => &m.logs, Err(e) => &e.meta.logs };
    let units: Vec<(String, u64)> = logs.iter().filter_map(|l| {
        let (id, tail) = l.strip_prefix("Program ")?.split_once(" consumed ")?;
        Some((program_name(id.parse().ok()?), tail.split(' ').next()?.parse().ok()?))
    }).collect();
    // Largest single invocation of the program under test.
    let own_cu = units.iter().filter(|(program, _)| program == PROGRAM).map(|(_, cu)| *cu).max().unwrap_or(0);
    let mut max_invoke_depth = 0;
    let calls = logs.iter().filter_map(|l| {
        let (id, depth) = l.strip_prefix("Program ")?.split_once(" invoke [")?;
        let id = id.parse().ok()?;
        let depth: u64 = depth.strip_suffix(']')?.parse().ok()?;
        max_invoke_depth = max_invoke_depth.max(depth);
        (depth > 1).then(|| program_name(id))
    }).collect();
    let (accepted, error, program, rent_account, cu) = match &result {
        Ok(m) => (true, String::new(), String::new(), None, m.compute_units_consumed),
        Err(e) => {
            let rent = match e.err {
                solana_transaction_error::TransactionError::InsufficientFundsForRent { account_index } => Some(keys[usize::from(account_index)]),
                _ => None,
            };
            (false, format!("{:?}", e.err), failing_program(&e.meta.logs), rent, e.meta.compute_units_consumed)
        }
    };
    let index: i64 = error.strip_prefix("InstructionError(").and_then(|s| s.split(',').next()?.parse().ok()).unwrap_or(-1);
    // The runtime writes no log for its built-in signature check.
    let program = if program.is_empty() && index >= 0 && ixs[index as usize].program_id == ED25519 { program_name(ED25519) } else { program };
    let same = |a: &Option<Account>, b: &Option<Account>| match (a, b) {
        (Some(x), Some(y)) => x.lamports == y.lamports && x.data == y.data && x.owner == y.owner && x.executable == y.executable,
        (Some(x), None) | (None, Some(x)) => x.lamports == 0 && x.data.is_empty(),
        (None, None) => true,
    };
    let changed = keys.iter().zip(&before).filter(|(k, a)| !same(a, &world.sim.get_account(k))).map(|(k, _)| *k).collect();
    let charged = match &result { Ok(m) => m.fee, Err(e) => e.meta.fee };
    Outcome { accepted, error, program, index, rent_account, cu, own_cu, bytes, calls, max_invoke_depth, units, changed, charged }
}

impl Outcome {
    fn matches(&self, expect: &Expect) -> bool {
        match expect {
            Expect::Ok => self.accepted,
            Expect::Code(program, code) => self.program == *program && self.error.ends_with(&format!(", Custom({code}))")),
            Expect::Runtime(program, error) => self.program == *program && self.error.ends_with(&format!(", {error})")),
            Expect::Rent(account, _) => self.rent_account == Some(*account),
        }
    }
}

struct Row {
    group: &'static str, case: String, proves: String, condition: String, constructed: Vec<String>, instructions: Vec<String>, expect: Expect, out: Outcome,
    checks: Vec<String>, metrics: std::collections::BTreeMap<String, u64>, measured: bool, pass: bool,
}

impl Row {
    fn check(&mut self, ok: bool, what: &str) -> &mut Self {
        self.pass &= ok;
        self.checks.push(format!("{} {what}", if ok { "ok" } else { "FAILED" }));
        self
    }
    /// The refusal came before any call, so nothing was moved or created first.
    #[allow(dead_code)]
    fn before_any_call(&mut self) -> &mut Self {
        let calls = self.out.calls.join(" ");
        self.check(calls.is_empty(), format!("no program was called before the refusal {calls}").trim_end())
    }
    fn metric(&mut self, name: &str, value: u64) -> &mut Self {
        self.metrics.insert(name.into(), value);
        self
    }
    /// Exact content of every account the instruction may write. Nothing else may change except the
    /// accounts in `also`, which only gain or lose lamports.
    fn wrote(&mut self, world: &World, expected: &[(Address, Vec<u8>, &str)], also: &[Address]) -> &mut Self {
        for (k, bytes, name) in expected {
            let got = world.data(*k);
            let first = got.iter().zip(bytes).position(|(a, b)| a != b);
            let detail = if got.len() != bytes.len() {
                format!(" (size {})", got.len())
            } else {
                first.map_or(String::new(), |o| format!(" (first difference at byte {o})"))
            };
            self.check(got == *bytes, &format!("{name} is byte for byte as specified{detail}"));
        }
        let extra: Vec<String> = self.out.changed.iter().filter(|k| !also.contains(k) && !expected.iter().any(|(e, ..)| e == *k)).map(|k| k.to_string()).collect();
        self.check(extra.is_empty(), format!("no other account changed {}", extra.join(" ")).trim_end())
    }
}

struct Suite { group: &'static str, rows: Vec<Row> }

impl Suite {
    fn new() -> Self { Self { group: "", rows: vec![] } }

    /// Sends one transaction and records it. `proves` says what the result shows, `condition` which
    /// condition of the specification decides it.
    #[allow(clippy::too_many_arguments)]
    fn case(&mut self, world: &mut World, name: &str, proves: &str, ixs: &[Instruction], signers: &[&Keypair], expect: Expect, condition: &str) -> &mut Row {
        self.case_by(world, &keeper(), name, proves, ixs, signers, expect, condition)
    }
    /// The same with another payer of the network fee.
    #[allow(clippy::too_many_arguments)]
    fn case_by(&mut self, world: &mut World, payer: &Keypair, name: &str, proves: &str, ixs: &[Instruction], signers: &[&Keypair], expect: Expect, condition: &str) -> &mut Row {
        let constructed = world.sim.constructed();
        let out = send_by(world, payer, signers, ixs);
        let mut row = Row {
            group: self.group, case: name.into(), proves: proves.into(), condition: condition.into(), constructed,
            instructions: ixs.iter().map(instruction_name).collect(), pass: out.matches(&expect), expect, checks: vec![], metrics: Default::default(),
            measured: false, out,
        };
        if !row.out.accepted {
            let untouched = row.out.changed.is_empty();
            row.check(untouched, "no account changed; the fee payer lost exactly the fee");
        }
        let (cu, own_cu, bytes) = (row.out.cu, row.out.own_cu, row.out.bytes as u64);
        row.metric("computeUnits", cu).metric(&format!("{}ComputeUnits", PROGRAM.to_lowercase()), own_cu).metric("transactionBytes", bytes);
        self.rows.push(row);
        self.rows.last_mut().unwrap()
    }

    fn accepted(&mut self, world: &mut World, name: &str, proves: &str, ix: Instruction, signers: &[&Keypair]) -> &mut Row {
        self.case(world, name, proves, &[ix], signers, Expect::Ok, "")
    }
    /// A refusal on a copy of `world`, so that `world` stays as it was.
    fn refused(&mut self, world: &World, name: &str, ix: Instruction, signers: &[&Keypair], expect: Expect, condition: &str) -> &mut Row {
        let proves = format!("{} is refused: {condition}", instruction_name(&ix));
        self.case(&mut world.clone(), name, &proves, &[ix], signers, expect, condition)
    }
    fn code(&mut self, world: &World, name: &str, ix: Instruction, signers: &[&Keypair], code: u32, condition: &str) -> &mut Row {
        self.refused(world, name, ix, signers, Expect::Code(PROGRAM, code), condition)
    }

    fn finish(&self) {
        let rows: Vec<serde_json::Value> = self.rows.iter().map(|r| serde_json::json!({
            "group": r.group, "case": r.case, "pass": r.pass, "constructed": r.constructed, "expected": format!("{:?}", r.expect),
            "outcome": if r.measured { "measured" } else if r.out.accepted { "executed" } else { "rejected" },
            "error": r.out.error, "program": r.out.program, "instructionIndex": r.out.index, "instructions": r.instructions,
            "rentAccount": r.out.rent_account.map(|a| match &r.expect { Expect::Rent(k, label) if *k == a => label.to_string(), _ => a.to_string() }),
            "checks": r.checks, "proves": r.proves, "condition": r.condition, "metrics": r.metrics,
        })).collect();
        let text = serde_json::to_string_pretty(&serde_json::json!({ "version": 1, "results": rows })).expect("results");
        std::fs::write(std::env::var("HARNESS_RESULTS").expect("HARNESS_RESULTS"), text + "\n").expect("write results");
        let failed: Vec<&Row> = self.rows.iter().filter(|r| !r.pass).collect();
        for r in &failed {
            println!("[case] FAIL {} / {}: expected {:?}, got accepted={} {} from {:?}; {:?}", r.group, r.case, r.expect, r.out.accepted, r.out.error, r.out.program,
                r.checks.iter().filter(|c| c.starts_with("FAILED")).collect::<Vec<_>>());
        }
        println!("[case] {} cases, {} failed", self.rows.len(), failed.len());
        assert!(failed.is_empty(), "{} case(s) missed their expectation", failed.len());
    }
}
