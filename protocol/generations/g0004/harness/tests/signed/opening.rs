// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The terms of a new curve: the opener chooses and signs them, the Curve makes the address from them, and the curve
// opens with these or not at all.

const OPEN_COIN: usize = 1;
const OPEN_TARGET: usize = 59;
const OPEN_CURVE_FEE: usize = 67;
const OPEN_TRADING_FEE: usize = 69;
const OPEN_LEVERAGE: usize = 71;
const OPEN_PRICE_ACCOUNT: usize = 72;
const OPEN_BYTES: usize = 104;
const ERR_MALFORMED: u32 = 1152;
const ERR_OPENING_TERMS: u32 = 1165;
const ERR_CURVE: u32 = 1191;
const USDC_UNIT: u64 = 1_000_000;
const DAY: u64 = 86_400;

/// The instruction with `value` in place of the two bytes of its data at `at`.
fn signing16(ix: &Instruction, at: usize, value: u16) -> Instruction { edited(ix, |data, _| put(data, at, &value.to_le_bytes())) }

/// The packet read by its offsets alone.
fn terms_in(data: &[u8]) -> (usize, Offer) {
    let short = |at: usize| u16::from_le_bytes([data[at], data[at + 1]]);
    (data.len(), Offer { target: u64_at(data, OPEN_TARGET), curve_fee: short(OPEN_CURVE_FEE), trading_fee: short(OPEN_TRADING_FEE), leverage: data[OPEN_LEVERAGE] })
}

/// The terms and the offer that a curve record states.
fn terms_of(curve: &CurveV1) -> (Offer, Address) {
    let short = |at: usize| u16::try_from(curve.u(at)).unwrap();
    (Offer { target: curve.u(crv::TARGET), curve_fee: short(crv::FEE_BPS), trading_fee: short(crv::TRADING_FEE), leverage: u8::try_from(curve.u(crv::LEVERAGE)).unwrap() }, curve.key(crv::OFFER))
}

#[test]
fn a_curve_opens_with_the_terms_that_were_signed() {
    let world = World::with_head(&[]);
    let site = site_a();
    let ix = ix_open(&world, &site);
    assert_eq!(terms_in(&ix.data), (OPEN_BYTES, OFFER));
    let mut after = world.clone();
    let out = send(&mut after, &[&opener()], &[compute_limit(1_400_000), ix.clone()]);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    println!("[measure] Open: {} CU, {} bytes, depth {}", out.cu, out.bytes, out.max_invoke_depth);
    assert!(out.bytes <= 1_232, "{} bytes", out.bytes);
    let curve = after.curve(&site);
    assert_eq!((curve.0.len(), terms_of(&curve)), (688, (OFFER, OFFER.id(site.mint))));
    assert_eq!(curve.key(crv::PRICE_ACCOUNT), price_key(site.mint, 1));

    // Other terms than those of the address, each inside its range.
    let opener = opener();
    for (label, bad) in [
        ("another target", signing(&ix, OPEN_TARGET, TARGET + USDC_UNIT)),
        ("a lower target", signing(&ix, OPEN_TARGET, TARGET - USDC_UNIT)),
        ("another curve fee", signing16(&ix, OPEN_CURVE_FEE, OFFER.curve_fee + 1)),
        ("a lower curve fee", signing16(&ix, OPEN_CURVE_FEE, OFFER.curve_fee - 1)),
        ("another trading fee", signing16(&ix, OPEN_TRADING_FEE, OTHER_FEE.trading_fee)),
        ("another leverage", edited(&ix, |data, _| data[OPEN_LEVERAGE] = 2)),
        ("another price account", edited(&ix, |data, _| put(data, OPEN_PRICE_ACCOUNT, named("another price account").as_ref()))),
        ("another epoch", signing16(&ix, 33, 1)),
    ] {
        world.refused_untouched(label, &[bad], &[&opener], Expect::Code("Curve", ERR_CURVE));
    }
    let coin = edited(&ix, |data, _| put(data, OPEN_COIN, site_b().mint.as_ref()));
    world.refused_untouched("another coin in the data", &[coin.clone()], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    let coin = edited(&coin, |_, accounts| accounts[11] = r(site_b().mint));
    world.refused_untouched("another coin", &[coin], &[&opener], Expect::Code("Curve", ERR_CURVE));
}

/// The offer is computed from the terms: an address or a digest that the caller brings along is no substitute.
#[test]
fn an_address_that_does_not_follow_from_the_terms_is_refused() {
    let world = World::with_head(&[]);
    let (site, opener) = (site_a(), opener());
    let ix = ix_open(&world, &site);
    let other = Site::with(site.mint, OTHER_FEE, 0);
    let by_coin = pda(curve_program(), &[b"curv", site.mint.as_ref(), &0u16.to_le_bytes()]).0;
    for (label, key) in [("the curve of another offer", other.key), ("the curve of the next epoch", Site::at(site.mint, 1).key),
        ("an address from the coin alone", by_coin), ("any address", named("any address"))] {
        let bad = edited(&ix, |_, accounts| accounts[1].pubkey = key);
        world.refused_untouched(label, &[bad], &[&opener], Expect::Code("Curve", ERR_CURVE));
    }
    for (at, key, label) in [(2, other.shares(0), "share mint"), (3, other.escrow(), "reserve escrow"), (4, other.fee_escrow(), "fee escrow")] {
        let bad = edited(&ix, |_, accounts| accounts[at].pubkey = key);
        world.refused_untouched(label, &[bad], &[&opener], Expect::Code("Curve", ERR_CURVE));
    }
    // The offer itself, or 32 other bytes, behind the terms: the data have one length.
    for hash in [site.offer, other.offer] {
        let bad = edited(&ix, |data, _| data.extend(hash.as_ref()));
        world.refused_untouched("a digest in the data", &[bad], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    }
    // The Register derives the slot from the offer that the curve record states.
    for (label, key) in [("the slot of another offer", slot_key(other.offer)), ("a slot of the coin alone", slot_key(site.mint))] {
        let bad = edited(&ix, |_, accounts| accounts[9].pubkey = key);
        world.refused_untouched(label, &[bad], &[&opener], Expect::Code("Register", 1252));
    }
}

#[test]
fn an_opening_of_another_length_is_refused() {
    let world = World::with_head(&[]);
    let ix = ix_open(&world, &site_a());
    let opener = opener();
    for length in [OPEN_TARGET, OPEN_CURVE_FEE, OPEN_TRADING_FEE, OPEN_PRICE_ACCOUNT, OPEN_BYTES - 1, OPEN_BYTES + 1, 71] {
        let other = edited(&ix, |data, _| data.resize(length, 0));
        world.refused_untouched(&format!("{length} bytes"), &[other], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    }
}

/// Each end of each range opens a curve, and one step beyond it opens nothing, under the address of these very terms.
#[test]
fn the_ranges_hold_at_both_ends() {
    let world = World::with_head(&[]);
    let opener = opener();
    for terms in [
        Offer { target: 2 * USDC_UNIT, ..OFFER }, Offer { target: 1_000_000 * USDC_UNIT, ..OFFER }, Offer { curve_fee: 80, ..OFFER },
        Offer { curve_fee: 9_999, ..OFFER }, Offer { trading_fee: 10, ..OFFER }, Offer { trading_fee: 1_000, ..OFFER }, Offer { leverage: 2, ..OFFER },
    ] {
        let site = Site::with(named("mint A"), terms, 0);
        let mut world = world.clone();
        world.takes(&format!("{terms:?}"), &[compute_limit(1_400_000), ix_open(&world, &site)], &[&opener]);
        assert_eq!(terms_of(&world.curve(&site)), (terms, site.offer));
    }
    for terms in [
        Offer { target: 0, ..OFFER }, Offer { target: USDC_UNIT, ..OFFER }, Offer { target: 2 * USDC_UNIT - 1, ..OFFER },
        Offer { target: 2 * USDC_UNIT + 1, ..OFFER },
        Offer { target: 1_000_000 * USDC_UNIT + 1, ..OFFER }, Offer { target: 1_000_001 * USDC_UNIT, ..OFFER }, Offer { target: u64::MAX, ..OFFER },
        Offer { curve_fee: 0, ..OFFER }, Offer { curve_fee: 79, ..OFFER }, Offer { curve_fee: 10_000, ..OFFER }, Offer { curve_fee: u16::MAX, ..OFFER },
        Offer { trading_fee: 0, ..OFFER }, Offer { trading_fee: 9, ..OFFER }, Offer { trading_fee: 1_001, ..OFFER }, Offer { trading_fee: u16::MAX, ..OFFER },
        Offer { leverage: 0, ..OFFER }, Offer { leverage: 1, ..OFFER }, Offer { leverage: 4, ..OFFER }, Offer { leverage: u8::MAX, ..OFFER },
    ] {
        let ix = ix_open(&world, &Site::with(named("mint A"), terms, 0));
        assert_eq!(terms_in(&ix.data), (OPEN_BYTES, terms));
        world.refused_untouched(&format!("{terms:?}"), &[ix], &[&opener], Expect::Code("Curve", ERR_OPENING_TERMS));
    }
}

/// No key of ours has a say in the terms: the operator's instruction for them is gone, and the config has zeros in their place.
#[test]
fn the_config_holds_no_terms() {
    let world = World::with_head(&[]);
    let config = world.data(config_key());
    assert_eq!((config.len(), &config[168..192]), (256, &[0u8; 24][..]));
    for size in [1, 25] {
        let mut data = vec![0u8; size];
        data[0] = 1;
        let ix = Instruction { program_id: register(), accounts: vec![rs(operator().pubkey()), w(config_key())], data };
        world.refused_untouched("the retired opcode 1", &[ix], &[&operator()], Expect::Runtime("Register", "InvalidInstructionData"));
    }
}

/// A platform can announce its releases by up to one day.
#[test]
fn the_notice_is_at_most_one_day() {
    let world = World::programs(&[]);
    let bootstrap = bootstrap();
    for notice in [0, 1, DAY] {
        let mut world = world.clone();
        world.takes(&format!("a notice of {notice}"), &[ix_initialize_with(&world, notice)], &[&bootstrap]);
        assert_eq!(u64_at(&world.data(config_key()), 192), notice);
    }
    for notice in [DAY + 1, u64::MAX] {
        world.refused_untouched("a longer notice", &[ix_initialize_with(&world, notice)], &[&bootstrap], Expect::Code("Register", 1263));
    }
}
