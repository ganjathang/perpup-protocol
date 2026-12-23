// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP-ORDER: the lists of section 11.10. Every condition is broken alone, and every two conditions of
// an instruction together, where the earlier one decides. The world is written directly where no
// transaction leads to the broken state.
//
// Two conditions with the same code cannot be told apart by it. They are told apart by the compute units
// the instruction had used when it stopped: with both broken it stops where the first alone stops it.
// A list with one account more or less shifts every later count a little, so the nearer of the two single
// runs is taken.

type Break = Box<dyn Fn(&mut World, &mut Instruction)>;
struct Fault {
    name: String, expect: Expect, breaks: Break,
    /// Faults that share a field cannot be combined; several fields are separated by spaces.
    field: &'static str,
    /// Bytes are broken first, then accounts replaced by copies that carry them along, then one repeated.
    rank: u8,
}

fn fault(code: u32, name: &str, breaks: impl Fn(&mut World, &mut Instruction) + 'static) -> Fault {
    Fault { name: name.into(), expect: Expect::Code("Wrapper", code), breaks: Box::new(breaks), field: "", rank: 0 }
}
impl Fault {
    fn on(mut self, field: &'static str) -> Self { self.field = field; self }
    fn ranked(mut self, rank: u8) -> Self { self.rank = rank; self }
}
/// Bytes of account `k` are overwritten.
fn wrote(code: u32, name: &str, k: Address, offset: usize, bytes: Vec<u8>) -> Fault {
    fault(code, name, move |world, _| world.patch(k, |a| put(&mut a.data, offset, &bytes)))
}
/// A copy of the account at another address stands at `position`.
fn copied(code: u32, name: &str, position: usize) -> Fault {
    fault(code, name, move |world, ix| {
        let from = ix.accounts[position].pubkey;
        let to = named(&format!("copy of {from}"));
        let account = world.sim.get_account(&from).unwrap_or(Account { lamports: 1_000_000, ..Default::default() });
        world.sim.set_constructed(to, account);
        ix.accounts[position].pubkey = to;
    }).ranked(1)
}
/// The common prefix of an instruction on an existing pool. `bound` are the positions that the pool or
/// the program fixes.
fn prefix(ix: &Instruction, pool: usize, bound: &[usize]) -> Vec<Fault> {
    let mut faults = vec![
        fault(1403, "one data byte more", |_, ix| ix.data.push(0)),
        fault(1411, "one account more", |_, ix| ix.accounts.push(r(named("one account more")))),
        fault(1411, "a repeated account", |_, ix| { let last = ix.accounts.len() - 1; ix.accounts[last].pubkey = ix.accounts[last - 1].pubkey; }).ranked(2),
    ];
    if let Some(i) = ix.accounts.iter().position(|a| a.is_signer) {
        faults.push(Fault { name: "no signature".into(), expect: UNSIGNED, breaks: Box::new(move |_, ix| ix.accounts[i].is_signer = false), field: "", rank: 0 });
    }
    for i in (0..ix.accounts.len()).filter(|i| ix.accounts[*i].is_writable) {
        // The fee payer is writable whatever the instruction says.
        if ix.accounts[i].pubkey != keeper().pubkey() { faults.push(fault(1411, &format!("position {i} read-only"), move |_, ix| ix.accounts[i].is_writable = false)); }
    }
    faults.push(fault(1404, "the pool of another program", move |world, ix| world.patch(ix.accounts[pool].pubkey, |a| a.owner = third_party())));
    faults.push(fault(1404, "a pool with another magic", move |world, ix| world.patch(ix.accounts[pool].pubkey, |a| a.data[0] = b'X')));
    faults.push(copied(1404, "a pool at another address", pool));
    for i in bound { faults.push(copied(1405, &format!("another account at position {i}"), *i)); }
    faults
}

impl Suite {
    fn order(&mut self, world: &World, ix: &Instruction, signers: &[&Keypair], faults: Vec<Fault>) {
        self.order_of(&instruction_name(ix), world, ix, signers, faults);
    }
    /// `of` names the instruction, and its variant where one instruction is examined twice.
    fn order_of(&mut self, of: &str, world: &World, ix: &Instruction, signers: &[&Keypair], faults: Vec<Fault>) {
        let group = std::mem::replace(&mut self.group, "LP-ORDER");
        let send_broken = |broken: &[&Fault]| {
            let (mut world, mut ix) = (world.clone(), ix.clone());
            for f in broken { (f.breaks)(&mut world, &mut ix); }
            let signed: Vec<&Keypair> = signers.iter().copied().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
            (world, ix, signed)
        };
        let (mut intact, same, signed) = send_broken(&[]);
        let whole = send(&mut intact, &signed, &[same]);
        let mut stops = vec![];
        for f in &faults {
            let (mut world, ix, signed) = send_broken(&[f]);
            let row = self.case(&mut world, &format!("{of}: {}", f.name), "One broken condition refuses the instruction and changes nothing", &[ix], &signed, f.expect.clone(), &f.name);
            row.check(whole.accepted, "the same instruction without the fault is accepted");
            stops.push(row.out.own_cu);
        }
        let (mut wrong, mut skipped, mut alike) = (vec![], vec![], vec![]);
        let (mut pairs, mut observed) = (0, 0);
        for (i, first) in faults.iter().enumerate() {
            for (j, second) in faults.iter().enumerate().skip(i + 1) {
                if first.field.split_whitespace().any(|field| second.field.split_whitespace().any(|other| other == field)) {
                    skipped.push(format!("{} and {}", first.name, second.name));
                    continue;
                }
                let order = if first.rank > second.rank { [second, first] } else { [first, second] };
                let (mut world, ix, signed) = send_broken(&order);
                let out = send(&mut world, &signed, &[ix]);
                pairs += 1;
                if !out.matches(&first.expect) { wrong.push(format!("{} and {}: {} from {}", first.name, second.name, out.error, out.program)); }
                if first.expect != second.expect { continue; }
                if stops[i] == stops[j] { alike.push(format!("{} and {}", first.name, second.name)); continue; }
                observed += 1;
                if out.own_cu.abs_diff(stops[i]) >= out.own_cu.abs_diff(stops[j]) { wrong.push(format!("{} and {}: stopped after {} units, alone after {} and {}", first.name, second.name, out.own_cu, stops[i], stops[j])); }
            }
        }
        let row = self.sequence(&format!("{of}: the first of two broken conditions decides"), "The order of checks is that of section 11.10", |steps| {
            steps.constructed = vec!["conditions broken by direct writes".into()];
            steps.check(wrong.is_empty() && pairs > 0, &format!("{pairs} pairs, {} in another order {}", wrong.len(), wrong.iter().take(12).cloned().collect::<Vec<_>>().join("; ")).trim_end().to_string());
        });
        row.check(true, &format!("{observed} of these pairs share a code and are told apart by the units used"));
        if !alike.is_empty() { row.check(true, &format!("{} pairs share a code and use the same units, so their order is not observed: {}", alike.len(), alike.join("; "))); }
        if !skipped.is_empty() { row.check(true, &format!("{} pairs break the same field and are left out: {}", skipped.len(), skipped.join("; "))); }
        row.metric("pairs", pairs).metric("pairsWithOneCode", observed).metric("pairsNotObserved", alike.len() as u64).metric("pairsLeftOut", skipped.len() as u64);
        self.group = group;
    }
}

/// The states in which the positions of a pool are no longer current, for a pool that holds one.
fn position_faults(world: &World, p: &Pool) -> Vec<Fault> {
    let at = world.position(p, p.portfolio).expect("the pool holds a position").offset;
    let (slot, _) = world.now();
    let word = |offset: usize, by: u64| world.u(p.portfolio, at + offset).wrapping_add(by).to_le_bytes().to_vec();
    vec![
        wrote(1417, "a position of another market", p.portfolio, at + 16, vec![1, 2]).on("leg 16"),
        wrote(1417, "a position refreshed one slot earlier", p.portfolio, at + 88, (slot - 1).to_le_bytes().to_vec()),
        wrote(1417, "a position refreshed before the market in this slot", p.portfolio, at + 3, vec![0]),
        wrote(1417, "a position marked bankrupt", p.portfolio, at + 2, vec![1]),
        wrote(1417, "an unknown side", p.portfolio, at + 1, vec![3]).on("leg 1"),
        wrote(1417, "a flat leg with a quantity", p.portfolio, at + 1, vec![0]).on("leg 1"),
        wrote(1417, "another entry index", p.portfolio, at + 56, word(56, 1)),
        wrote(1417, "locked margin one atom below maintenance", p.portfolio, at + 96, (world.u(p.portfolio, at + 72) - 1).to_le_bytes().to_vec()).on("maintenance"),
        wrote(1417, "another maintenance margin", p.portfolio, at + 72, (world.u(p.portfolio, at + 72) - 1).to_le_bytes().to_vec()).on("maintenance"),
        wrote(1417, "another initial margin", p.portfolio, at + 80, word(80, 1)),
    ]
}
fn mark_fault(world: &World, p: &Pool) -> Fault {
    // Reported by the price account alone, so that the margins stay those of the mark.
    wrote(1418, "a price one atom above the mark", p.price(), 73, (world.shown(p) + 1).to_le_bytes().to_vec())
}
/// Every way in which the evidence of section 11 is not usable, at its boundary.
fn evidence_faults(world: &World, p: &Pool, code: u32) -> Vec<Fault> {
    let (slot, now) = world.now();
    let (price, reference) = (p.price(), p.reference());
    let both = move |name: &str, time: i64| fault(code, name, move |world, _| { for (k, at) in [(price, 93), (reference, 64)] { world.patch(k, |a| put(&mut a.data, at, &time.to_le_bytes())); } }).on("time");
    vec![
        fault(code, "a digest that is not the reference's", move |world, _| world.patch(price, |a| a.data[287] ^= 1)),
        fault(code, "a time that is not the reference's", move |world, _| world.patch(reference, |a| a.data[64] ^= 1)).on("time"),
        both("evidence of 61 seconds ago", now - 61),
        both("evidence of 31 seconds ahead", now + 31),
        wrote(code, "signed one slot too long ago", price, 208, (slot - EVIDENCE_AGE_SLOTS - 1).to_le_bytes().to_vec()).on("signed"),
        wrote(code, "signed in the next slot", price, 208, (slot + 1).to_le_bytes().to_vec()).on("signed"),
        fault(code, "the movement limit armed", move |world, _| world.patch(reference, |a| { a.data[13] = 1; put(&mut a.data, 136, &now.to_le_bytes()); })),
    ]
}
/// The clock stands before 1970. Nothing else is judged by a negative time first.
fn clock_fault(code: u32) -> Fault {
    fault(code, "a negative clock", |world, _| { let slot = world.now().0; world.clock(slot, -1); }).on("time")
}
