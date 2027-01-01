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
const OPEN_KIND: usize = 104;
const OPEN_BYTES: usize = 105;
const ERR_MALFORMED: u32 = 1152;
const ERR_OPENING_TERMS: u32 = 1165;
const ERR_CURVE: u32 = 1191;
const ERR_SOURCE: u32 = 1183;
const USDC_UNIT: u64 = 1_000_000;
const DAY: u64 = 86_400;

/// The instruction with `value` in place of the two bytes of its data at `at`.
fn signing16(ix: &Instruction, at: usize, value: u16) -> Instruction { edited(ix, |data, _| put(data, at, &value.to_le_bytes())) }

/// The packet read by its offsets alone.
fn terms_in(data: &[u8]) -> (usize, Offer) {
    let short = |at: usize| u16::from_le_bytes([data[at], data[at + 1]]);
    (data.len(), Offer { target: u64_at(data, OPEN_TARGET), curve_fee: short(OPEN_CURVE_FEE), trading_fee: short(OPEN_TRADING_FEE), leverage: data[OPEN_LEVERAGE], kind: data[OPEN_KIND] })
}

/// The terms and the offer that a curve record states.
fn terms_of(curve: &CurveV1) -> (Offer, Address) {
    let short = |at: usize| u16::try_from(curve.u(at)).unwrap();
    (Offer { target: curve.u(crv::TARGET), curve_fee: short(crv::FEE_BPS), trading_fee: short(crv::TRADING_FEE), leverage: u8::try_from(curve.u(crv::LEVERAGE)).unwrap(), kind: curve.0[crv::KIND] }, curve.key(crv::OFFER))
}

#[test]
fn a_curve_opens_with_the_terms_that_were_signed() {
    let mut world = World::with_head(&[]);
    let site = site_a();
    let ix = ix_open(&mut world, &site);
    assert_eq!(terms_in(&ix.data), (OPEN_BYTES, OFFER));
    let mut after = world.clone();
    let out = send(&mut after, &[&opener()], &[compute_limit(1_400_000), ix.clone()]);
    assert!(out.accepted, "{} from {}", out.error, out.program);
    println!("[measure] Open: {} CU, {} bytes, depth {}", out.cu, out.bytes, out.max_invoke_depth);
    assert!(out.bytes <= 1_232, "{} bytes", out.bytes);
    let curve = after.curve(&site);
    assert_eq!((curve.0.len(), terms_of(&curve)), (688, (OFFER, OFFER.id(site.mint))));
    assert_eq!(curve.key(crv::PRICE_ACCOUNT), price_key(site.mint, 1));

    // Other terms than those of the address, each inside its range. The other price account is a finished source too.
    let other_source = named("another price account");
    let finished = world.data(price_key(site.mint, 1));
    let mut world = holding(&world, other_source, finished, feed());
    let opener = opener();
    for (label, bad) in [
        ("another target", signing(&ix, OPEN_TARGET, TARGET + USDC_UNIT)),
        ("a lower target", signing(&ix, OPEN_TARGET, TARGET - USDC_UNIT)),
        ("another curve fee", signing16(&ix, OPEN_CURVE_FEE, OFFER.curve_fee + 1)),
        ("a lower curve fee", signing16(&ix, OPEN_CURVE_FEE, OFFER.curve_fee - 1)),
        ("another trading fee", signing16(&ix, OPEN_TRADING_FEE, OTHER_FEE.trading_fee)),
        ("another leverage", edited(&ix, |data, _| data[OPEN_LEVERAGE] = 2)),
        ("another price account", edited(&ix, |data, accounts| {
            put(data, OPEN_PRICE_ACCOUNT, other_source.as_ref());
            accounts[13] = r(other_source);
        })),
        ("another kind", edited(&ix, |data, _| data[OPEN_KIND] = 1)),
        ("another epoch", signing16(&ix, 33, 1)),
    ] {
        world.refused_untouched(label, &[bad], &[&opener], Expect::Code("Curve", ERR_CURVE));
    }
    let coin = edited(&ix, |data, _| put(data, OPEN_COIN, site_b().mint.as_ref()));
    world.refused_untouched("another coin in the data", &[coin.clone()], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    let coin = edited(&coin, |_, accounts| accounts[11] = r(site_b().mint));
    // with a source that prices that coin, so that it is the address which does not follow
    let mut record = world.data(price_key(site.mint, 1));
    record[41..73].copy_from_slice(site_b().mint.as_ref());
    let mut world = holding(&world, price_key(site.mint, 1), record, feed());
    world.refused_untouched("another coin", &[coin], &[&opener], Expect::Code("Curve", ERR_CURVE));
}

/// The offer is computed from the terms: an address or a digest that the caller brings along is no substitute.
#[test]
fn an_address_that_does_not_follow_from_the_terms_is_refused() {
    let mut world = World::with_head(&[]);
    let (site, opener) = (site_a(), opener());
    let ix = ix_open(&mut world, &site);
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
    let mut world = World::with_head(&[]);
    let ix = ix_open(&mut world, &site_a());
    let opener = opener();
    for length in [OPEN_TARGET, OPEN_CURVE_FEE, OPEN_TRADING_FEE, OPEN_PRICE_ACCOUNT, OPEN_BYTES - 1, OPEN_BYTES + 1, 71] {
        let other = edited(&ix, |data, _| data.resize(length, 0));
        world.refused_untouched(&format!("{length} bytes"), &[other], &[&opener], Expect::Code("Curve", ERR_MALFORMED));
    }
}

/// Each end of each range opens a curve, and one step beyond it opens nothing, under the address of these very terms.
#[test]
fn the_ranges_hold_at_both_ends() {
    let mut world = World::with_head(&[]);
    let opener = opener();
    for terms in [
        Offer { target: 2 * USDC_UNIT, ..OFFER }, Offer { target: 1_000_000 * USDC_UNIT, ..OFFER }, Offer { curve_fee: 80, ..OFFER },
        Offer { curve_fee: 9_999, ..OFFER }, Offer { trading_fee: 10, ..OFFER }, Offer { trading_fee: 1_000, ..OFFER }, Offer { leverage: 2, ..OFFER },
        Offer { kind: 1, ..OFFER }, Offer { kind: 1, target: 2 * USDC_UNIT, curve_fee: 9_999, ..OFFER },
    ] {
        let site = Site::with(named("mint A"), terms, 0);
        let mut world = world.clone();
        let ix = ix_open(&mut world, &site);
        world.takes(&format!("{terms:?}"), &[compute_limit(1_400_000), ix], &[&opener]);
        assert_eq!(terms_of(&world.curve(&site)), (terms, site.offer));
    }
    for terms in [
        Offer { target: 0, ..OFFER }, Offer { target: USDC_UNIT, ..OFFER }, Offer { target: 2 * USDC_UNIT - 1, ..OFFER },
        Offer { target: 2 * USDC_UNIT + 1, ..OFFER },
        Offer { target: 1_000_000 * USDC_UNIT + 1, ..OFFER }, Offer { target: 1_000_001 * USDC_UNIT, ..OFFER }, Offer { target: u64::MAX, ..OFFER },
        Offer { curve_fee: 0, ..OFFER }, Offer { curve_fee: 79, ..OFFER }, Offer { curve_fee: 10_000, ..OFFER }, Offer { curve_fee: u16::MAX, ..OFFER },
        Offer { trading_fee: 0, ..OFFER }, Offer { trading_fee: 9, ..OFFER }, Offer { trading_fee: 1_001, ..OFFER }, Offer { trading_fee: u16::MAX, ..OFFER },
        Offer { leverage: 0, ..OFFER }, Offer { leverage: 1, ..OFFER }, Offer { leverage: 4, ..OFFER }, Offer { leverage: u8::MAX, ..OFFER },
        Offer { kind: 2, ..OFFER }, Offer { kind: u8::MAX, ..OFFER },
    ] {
        let ix = ix_open(&mut world, &Site::with(named("mint A"), terms, 0));
        assert_eq!(terms_in(&ix.data), (OPEN_BYTES, terms));
        world.refused_untouched(&format!("{terms:?}"), &[ix], &[&opener], Expect::Code("Curve", ERR_OPENING_TERMS));
    }
}

/// No key of ours has a say in the terms: the operator's instruction for them is gone, and the config has zeros in their place.
#[test]
fn the_config_holds_no_terms() {
    let mut world = World::with_head(&[]);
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

/// A state with release 1 and no price account, and the opening of `site_a` as the opener signs it. The finished record that
/// it names, which is not yet in that state.
fn opening_without_a_source(replaced: &[(&str, &str)]) -> (World, Instruction, Address, Vec<u8>) {
    let world = World::with_head(replaced);
    let mut there = world.clone();
    let ix = ix_open(&mut there, &site_a());
    let at = price_key(site_a().mint, 1);
    let finished = there.data(at);
    (world, ix, at, finished)
}

/// The state with `data` at `at`, owned by `owner`.
fn holding(world: &World, at: Address, data: Vec<u8>, owner: Address) -> World {
    let mut world = world.clone();
    let lamports = world.rent(data.len());
    world.sim.set_constructed(at, Account { lamports, data, owner, executable: false, rent_epoch: 0 });
    world
}

/// The finished record with the byte at `at` changed.
fn changed_at(finished: &[u8], at: usize) -> Vec<u8> {
    let mut data = finished.to_vec();
    data[at] ^= 1;
    data
}

/// A finished record of another coin, byte for byte as for this one.
fn of_another_coin(world: &World) -> Vec<u8> {
    let (slot, time) = world.now();
    price_record(site_b().mint, 1, 1_000_000, 1_000, slot, slot, time)
}

/// A curve opens on a finished record of the price program for its coin, at the address that the offer names, and on
/// nothing else. A refused opening changes nothing, and the same one is taken as soon as the record is finished.
#[test]
fn a_curve_opens_only_on_a_finished_price_account() {
    let (world, ix, at, finished) = opening_without_a_source(&[]);
    let opener = opener();
    let refused = |label: &str, world: &World, ix: &Instruction| {
        world.refused_untouched(label, &[ix.clone()], &[&opener], Expect::Code("Curve", ERR_SOURCE));
    };
    refused("no account", &world, &ix);
    for (label, data, owner) in [
        ("an account of another program", finished.clone(), third_party()),
        ("an account that is not started", vec![0; PRICE_SIZE], feed()),
        ("all but the mark of a finished one", changed_at(&finished, 0), feed()),
        ("another layout", changed_at(&finished, 89), feed()),
        ("another sampling", changed_at(&finished, 109), feed()),
        ("another count of prices", changed_at(&finished, 117), feed()),
        ("another version", changed_at(&finished, 288), feed()),
        ("a byte less", finished[..PRICE_SIZE - 1].to_vec(), feed()),
        ("a byte more", [&finished[..], &[0]].concat(), feed()),
        ("a record of another coin", of_another_coin(&world), feed()),
    ] {
        refused(label, &holding(&world, at, data, owner), &ix);
    }
    let elsewhere = named("another price account");
    let mut other = ix.clone();
    other.accounts[13] = r(elsewhere);
    refused("a finished record at another address than the offer names", &holding(&world, elsewhere, finished.clone(), feed()), &other);

    // Refused while the account is not finished, taken once it is: nothing of the failed attempt stands in the way.
    let mut later = holding(&world, at, vec![0; PRICE_SIZE], feed());
    refused("before the start", &later, &ix);
    let lamports = later.rent(PRICE_SIZE);
    later.sim.set_constructed(at, Account { lamports, data: finished, owner: feed(), executable: false, rent_epoch: 0 });
    later.takes("after the start", &[compute_limit(1_400_000), ix], &[&opener]);
    assert_eq!(later.curve(&site_a()).key(crv::PRICE_ACCOUNT), at);
}

/// SOL and JUP, from Mainnet's recorded publications: the account that `InitPyth` writes with the compiled age and
/// confidence limit, 120 seconds and 500 bps, opens a curve; one with another limit opens none.
#[test]
fn a_curve_opens_on_a_new_pyth_price_account() {
    let fixtures: serde_json::Value = serde_json::from_str(include_str!("../../fixtures/price_accounts.json")).unwrap();
    let head = World::with_head(&[]);
    for name in ["SOL", "JUP"] {
        let found = &fixtures[format!("pyth.{name}")];
        let text = |field: &str| found[field].as_str().unwrap();
        let publication: Address = text("address").parse().unwrap();
        let data: Vec<u8> = (0..text("data").len() / 2).map(|i| u8::from_str_radix(&text("data")[2 * i..2 * i + 2], 16).unwrap()).collect();
        let mint: Address = if name == "SOL" { "So11111111111111111111111111111111111111112" }
            else { "JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN" }.parse().unwrap();
        let price = wallet(&format!("pyth price of {name}"));
        OPENED.with_borrow_mut(|opened| opened.push((mint, 1, price.pubkey())));
        for (conf_bps, taken) in [(200u64, false), (500, true)] {
            let mut world = holding(&head, publication, data.clone(), text("owner").parse().unwrap());
            let mut init = vec![4u8, 0, 0, 0, 0, 0, 0, 0];
            init.extend_from_slice(mint.as_ref());
            init.extend_from_slice(&120u64.to_le_bytes());
            init.extend_from_slice(&conf_bps.to_le_bytes());
            let mut create = 0u32.to_le_bytes().to_vec();
            create.extend_from_slice(&world.rent(PRICE_SIZE).to_le_bytes());
            create.extend_from_slice(&(PRICE_SIZE as u64).to_le_bytes());
            create.extend_from_slice(feed().as_ref());
            let start = [Instruction { program_id: SYSTEM, accounts: vec![ws(opener().pubkey()), ws(price.pubkey())], data: create },
                Instruction { program_id: feed(), accounts: vec![ws(price.pubkey()), r(publication)], data: init }];
            world.takes(&format!("{name}: the start with {conf_bps} bps"), &start, &[&opener(), &price]);
            // built after the start: it writes a stand-in only where no account is
            let open = ix_open(&mut world, &Site::at(mint, 0));
            if taken {
                world.takes(&format!("{name}: the opening"), &[compute_limit(1_400_000), open], &[&opener()]);
                assert_eq!(world.curve(&Site::at(mint, 0)).key(crv::PRICE_ACCOUNT), price.pubkey(), "{name}");
            } else {
                world.refused_untouched(&format!("{name}: a limit of {conf_bps} bps"), &[open], &[&opener()], Expect::Code("Curve", ERR_SOURCE));
            }
        }
    }
}

/// The same cases against builds that leave one check out each: every one of them opens a curve that the program refuses.
#[test]
fn faulty_openings_are_caught() {
    let opener = opener();
    for fault in ["source_address", "source_owner", "source_size", "source_record", "source_coin"] {
        let (world, mut ix, at, finished) = opening_without_a_source(&[("CURVE", &changed_build(fault))]);
        let world = match fault {
            "source_address" => {
                let elsewhere = named("another price account");
                ix.accounts[13] = r(elsewhere);
                holding(&world, elsewhere, finished, feed())
            }
            "source_owner" => holding(&world, at, finished, third_party()),
            "source_size" => holding(&world, at, [&finished[..], &[0]].concat(), feed()),
            "source_record" => holding(&world, at, changed_at(&finished, 0), feed()),
            _ => { let other = of_another_coin(&world); holding(&world, at, other, feed()) }
        };
        let out = send(&mut world.clone(), &[&opener], &[compute_limit(1_400_000), ix]);
        assert!(out.accepted, "{fault}: {} from {}", out.error, out.program);
        caught(fault);
    }
}
