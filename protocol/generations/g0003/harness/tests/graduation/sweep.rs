// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// GRAD-SWEEP: every byte of every account AssertGraduationV1 reads, changed on its own in two ways
// (lowest and highest bit), and every byte of its data. A byte counts as unchecked when one of the
// changes is accepted, and the unchecked bytes must be exactly those listed here.

type Range = (usize, usize, &'static str);

/// Unchecked bytes: account, then first byte, last byte and content.
#[rustfmt::skip]
const UNCHECKED: &[(&str, &[Range])] = &[
    ("release", &[(8, 17, "sequence and handover interface: checked by Register and Curve"), (20, 25, "clock offsets, bump and status: used by the Curve"), (27, 63, "reserved, evidence size, predecessor"),
        (192, 223, "token program: compiled into the Verifier"), (384, 415, "fourth component: the count is three"), (448, 511, "manifest and qualification"), (520, 543, "proposal and activation times")]),
    ("price account", &[(8, 39, "authority: the owner is checked"), (81, 83, "confidence: only its bound"), (101, 135, "previous time, averages, posted slot"), (168, 207, "reserved, observed slot"), (208, 209, "signed slot: only its bounds"),
        (234, 263, "venues, flags, reserved"), (290, 303, "reserved")]),
    ("mint reference", &[(10, 10, "reference unit"), (13, 63, "arming flag while the arming time is old, candidate unit, flags, mint (part of the address), reference price, confidence"), (72, 111, "slots and depths"), (136, 223, "arming time while not armed, candidate, reserved")]),
    ("vault", &[(64, 71, "balance: only a lower bound"), (76, 107, "delegate key without a delegate"), (109, 128, "native tag, delegated amount"), (133, 164, "close key without a close authority")]),
];
/// Accounts the Wrapper creates or writes, all of whose bytes are checked.
const COMPLETE: [&str; 10] = ["pool", "DEX", "market", "portfolio", "matcher context", "adapter state", "deposit escrow", "share escrow", "release escrow", "fee escrow"];

fn sweep_cases(s: &mut Suite) {
    s.group = "GRAD-SWEEP";
    let world = World::graduated();
    let p = Pool::new(site_a(), 1);
    let ix = ix_assert_graduation(&world, &p);
    let refused_with = |world: &mut World, ix: &Instruction| {
        let out = send(world, &[], std::slice::from_ref(ix));
        (!out.accepted, out.program == "Verifier" && out.error.contains("Custom(1"))
    };
    for (k, name) in asserted(&world, &p) {
        let original = world.sim.get_account(&k).unwrap();
        let mut probe = world.clone();
        let mut unchecked = vec![];
        let mut foreign = 0;
        for at in 0..original.data.len() {
            for bit in [1, 0x80] {
                let mut changed = original.clone();
                changed.data[at] ^= bit;
                probe.sim.set_constructed(k, changed);
                let (refused, by_code) = refused_with(&mut probe, &ix);
                if !refused { unchecked.push(at); } else if !by_code { foreign += 1; }
            }
            probe.sim.set_constructed(k, original.clone());
        }
        unchecked.dedup();
        let listed: Vec<usize> = UNCHECKED.iter().find(|(n, _)| *n == name).map(|(_, l)| l.iter().flat_map(|(a, b, _)| *a..=*b).collect()).unwrap_or_default();
        let checked = original.data.len() - unchecked.len();
        let row = s.sequence(&format!("every byte of the {name}"), "Each byte is either refused with a code of the Verifier or on the list of unchecked bytes", |steps| {
            steps.constructed = probe.sim.constructed();
            steps.constructed.push(format!("every byte of {k} in turn"));
            steps.check(unchecked == listed, &format!("the unchecked bytes are exactly the listed ones; found {}", ranges(&unchecked)));
            steps.check(foreign == 0, "every refusal carries a code of the Verifier");
            if COMPLETE.contains(&name) { steps.check(unchecked.is_empty(), "no byte is unchecked"); }
        });
        row.metric("bytes", original.data.len() as u64).metric("checkedBytes", checked as u64).metric("uncheckedBytes", unchecked.len() as u64);
    }
    let mut unchecked = vec![];
    let mut probe = world.clone();
    for at in 0..ix.data.len() {
        for bit in [1, 0x80] {
            if !refused_with(&mut probe, &edited(&ix, |d, _| d[at] ^= bit)).0 { unchecked.push(at); }
        }
    }
    unchecked.dedup();
    let row = s.sequence("every byte of the data", "The Verifier compares every value the Curve passes with the accounts, except the two listed", |steps| {
        // The supply is only compared with the reserve; the reset nonce is part of no address here.
        let supply: Vec<usize> = unchecked.iter().copied().filter(|at| (17..25).contains(at)).collect();
        steps.check(!supply.is_empty(), "the supply is only bounded from below");
        let others: Vec<usize> = unchecked.iter().copied().filter(|at| !(17..25).contains(at)).collect();
        steps.check(others == [123, 124], &format!("besides it only the reset nonce is unchecked; found {}", ranges(&others)));
    });
    row.metric("bytes", 240);
}

fn ranges(bytes: &[usize]) -> String {
    let mut out: Vec<(usize, usize)> = vec![];
    for &b in bytes {
        match out.last_mut() { Some((_, last)) if *last + 1 == b => *last = b, _ => out.push((b, b)) }
    }
    out.iter().map(|(a, b)| format!("{a}-{b}")).collect::<Vec<_>>().join(" ")
}
