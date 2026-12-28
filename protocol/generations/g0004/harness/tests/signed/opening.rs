// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The target and the fee of a new curve: the opener signs both, and the curve opens with these or not at all.

const OPEN_TARGET: usize = 59;
const OPEN_FEE: usize = 67;
const OPEN_BYTES: usize = 75;
const ERR_MALFORMED: u32 = 1152;
const ERR_OPENING_TERMS: u32 = 1165;
const ERR_OPENING_CHANGED: u32 = 1199;

/// The Register's config with other terms for the next curve, set by its operator.
fn sets_terms(world: &mut World, target: u64, fee: u64) {
    let ix = ix_set_params(world, target, fee);
    world.takes("SetParams", &[ix], &[&operator()]);
}

fn config_terms(world: &World) -> (u64, u64) {
    let config = world.data(config_key());
    (u64_at(&config, 176), u64_at(&config, 184))
}

/// The packet read by its offsets alone: `(length, target, fee)`.
fn terms_in(message: &[u8]) -> (usize, u64, u64) {
    let word = |at: usize| u64::from_le_bytes(message[at..at + 8].try_into().unwrap());
    (message.len(), word(59), word(67))
}

#[test]
fn a_curve_opens_with_the_terms_that_were_signed() {
    let world = World::with_head(&[]);
    let site = site_a();
    let (target, fee) = config_terms(&world);
    let ix = ix_open(&world, &site);
    assert_eq!(terms_in(&ix.data), (OPEN_BYTES, target, fee));
    let mut after = world.clone();
    let out = send(&mut after, &[&opener()], &[compute_limit(1_400_000), ix.clone()]);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    println!("[measure] Open: {} CU, {} bytes, depth {}", out.cu, out.bytes, out.max_invoke_depth);
    assert!(out.bytes <= 1_232, "{} bytes", out.bytes);
    let curve = after.curve(&site);
    assert_eq!((curve.u(crv::TARGET), curve.u(crv::FEE_BPS)), (target, fee));

    let opener = opener();
    for (label, bad) in [
        ("another target", signing(&ix, OPEN_TARGET, target + 1)),
        ("a lower target", signing(&ix, OPEN_TARGET, target - 1)),
        ("another fee", signing(&ix, OPEN_FEE, fee + 1)),
        ("a lower fee", signing(&ix, OPEN_FEE, fee - 1)),
        ("both exchanged", signing(&signing(&ix, OPEN_TARGET, fee), OPEN_FEE, target)),
        ("no terms", signing(&signing(&ix, OPEN_TARGET, 0), OPEN_FEE, 0)),
    ] {
        world.refused_untouched(label, &[bad], &[&opener], Expect::Code("Curve", ERR_OPENING_CHANGED));
    }
}

#[test]
fn an_opening_of_another_length_is_refused() {
    let world = World::with_head(&[]);
    let ix = ix_open(&world, &site_a());
    let opener = opener();
    let released = ix_open_with(&world, &site_a(), &[]);
    assert_eq!(released.data.len(), 59);
    world.refused_untouched("the released length", &[released], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    for length in [OPEN_FEE, OPEN_BYTES - 1, OPEN_BYTES + 1, OPEN_BYTES + 8] {
        let mut other = ix.clone();
        other.data.resize(length, 0);
        world.refused_untouched(&format!("{length} bytes"), &[other], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    }
}

/// The config changes between the signature and the execution: the opening is refused, and one signed for the new terms opens.
#[test]
fn a_change_of_the_config_does_not_reach_an_opening_already_signed() {
    let world = World::with_head(&[]);
    let (target, fee) = config_terms(&world);
    let site = site_a();
    let ix = ix_open(&world, &site);
    let opener = opener();
    for (label, terms) in [("target", (target * 2, fee)), ("fee", (target, fee - 1)), ("both", (target * 2, fee - 1))] {
        let mut changed = world.clone();
        sets_terms(&mut changed, terms.0, terms.1);
        changed.refused_untouched(label, &[ix.clone()], &[&opener], Expect::Code("Curve", ERR_OPENING_CHANGED));
        let next = ix_open(&changed, &site);
        changed.takes(label, &[next], &[&opener]);
        let curve = changed.curve(&site);
        assert_eq!((curve.u(crv::TARGET), curve.u(crv::FEE_BPS)), terms, "{label}");
    }
    // Set back to the signed values, the packet is as good as before.
    let mut back = world.clone();
    sets_terms(&mut back, target * 2, fee);
    sets_terms(&mut back, target, fee);
    back.takes("set back", &[ix], &[&opener]);
}

/// The ranges compiled into the Curve hold for a signed value too: terms outside them open nothing.
#[test]
fn the_signature_does_not_widen_the_ranges() {
    let world = World::with_head(&[]);
    let (target, fee) = config_terms(&world);
    let opener = opener();
    for (label, at, value) in [("target", 176, 1), ("target", 176, u64::MAX), ("fee", 184, 0), ("fee", 184, 10_000)] {
        let mut outside = world.clone();
        outside.patch_u64(config_key(), at, value);
        let ix = ix_open(&outside, &site_a());
        let expected = if at == 176 { (OPEN_BYTES, value, fee) } else { (OPEN_BYTES, target, value) };
        assert_eq!(terms_in(&ix.data), expected);
        outside.refused_untouched(label, &[ix], &[&opener], Expect::Code("Curve", ERR_OPENING_TERMS));
    }
}
