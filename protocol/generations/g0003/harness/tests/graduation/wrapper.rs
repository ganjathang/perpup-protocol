// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Wrapper's own refusals (sections 10.2 and 15.5), its order of checks and the funding rule of
// section 0 for the ten accounts it creates.

/// Positions in the account list of GraduateV1.
mod acct {
    pub const PAYER: usize = 0; pub const POOL: usize = 1; pub const RESERVE: usize = 8; pub const SHARES: usize = 9; pub const DEX: usize = 10; pub const MARKET: usize = 12; pub const ORACLE: usize = 13;
    pub const ADAPTER: usize = 14; pub const PORTFOLIO: usize = 15; pub const MATCHER: usize = 16; pub const RELEASE_ESCROW: usize = 17; pub const PRICE: usize = 18; pub const FEE: usize = 19;
    pub const CONFIG: usize = 20; pub const DEPOSIT: usize = 21; pub const SHARE: usize = 22; pub const CURVE: usize = 24; pub const RELEASE: usize = 27;
}

fn wrapper_code(code: u32) -> Expect { Expect::Code("Wrapper", code) }

impl Graduation {
    fn with(&self, change: impl FnOnce(&mut Vec<u8>, &mut Vec<AccountMeta>)) -> Self {
        Self { graduate: edited(&self.graduate, change), ..self.clone() }
    }
    /// Without Publish: a constructed price account must not be written again.
    fn as_published(&self) -> Self { Self { publish: false, ..self.clone() } }
}

fn wrapper_cases(s: &mut Suite) {
    s.group = "WRP-IDENTITY";
    let world = World::ready();
    let identity = |data: Vec<u8>, accounts: Vec<AccountMeta>| Instruction { program_id: wrapper(), accounts, data };
    let right = [&[1][..], &ids::COMMITMENT].concat();
    s.accepted(&mut world.clone(), "the compiled bundle", "The Wrapper confirms the commitment it was built with", identity(right.clone(), vec![]), &[]);
    let wrong = |s: &mut Suite, name: &str, ix: Instruction, code: u32, condition: &str| { s.refused(&world, name, ix, &[], wrapper_code(code), condition); };
    for at in [1, 9, 17, 25, 32] {
        let mut data = right.clone();
        data[at] ^= 1;
        wrong(s, &format!("byte {at} of the commitment"), identity(data, vec![]), 1402, "another bundle");
    }
    wrong(s, "one byte fewer", identity(right[..32].to_vec(), vec![]), 1403, "32 bytes");
    wrong(s, "one byte more", identity([&right[..], &[0]].concat(), vec![]), 1403, "34 bytes");
    wrong(s, "an account", identity(right.clone(), vec![r(SYSTEM)]), 1411, "Identity takes no account");
    wrong(s, "one byte more and an account", identity([&right[..], &[0]].concat(), vec![r(SYSTEM)]), 1403, "the data length comes before the account count");
    let mut other = right;
    other[1] ^= 1;
    wrong(s, "an account and another commitment", identity(other, vec![r(SYSTEM)]), 1411, "the account count comes before the commitment");
    wrong(s, "no data", identity(vec![], vec![]), 1403, "an instruction needs an opcode");
    s.refused(&world, "an unknown opcode", identity(vec![0], vec![]), &[], Expect::Runtime("Wrapper", "InvalidInstructionData"), "no operation 0");
    refusal_cases(s, &world);
    order_cases(s, &world);
    creation_cases(s, &world);
    context_cases(s, &world);
}

fn refusal_cases(s: &mut Suite, world: &World) {
    s.group = "WRP-GRADUATE";
    let g = world.graduation();
    let early = |s: &mut Suite, name: &str, g: Graduation, code: u32, condition: &str| { s.graduation(world, name, &g, wrapper_code(code), condition).nothing_created(); };
    early(s, "one data byte fewer", g.with(|d, _| { d.pop(); }), 1403, "36 bytes");
    early(s, "one data byte more", g.with(|d, _| d.push(0)), 1403, "38 bytes");
    early(s, "one account fewer", g.with(|_, a| { a.pop(); }), 1411, "29 accounts");
    early(s, "one account more", g.with(|_, a| a.push(r(verifier()))), 1411, "31 accounts");
    for (i, name) in [(2, "system program"), (3, "token program"), (4, "Core"), (5, "Adapter program"), (6, "Matcher program"), (7, "quote mint"), (acct::DEX, "DEX"), (11, "vault"), (23, "Curve program")] {
        early(s, &format!("another {name}"), g.with(|_, a| a[i].pubkey = named("another identity")), 1405, &format!("the {name} is compiled into the Wrapper"));
    }
    early(s, "a repeated account", g.with(|_, a| a[acct::SHARE] = a[acct::DEPOSIT].clone()), 1411, "the share escrow is the deposit escrow");
    early(s, "the payer as mint reference", g.with(|_, a| a[29] = a[0].clone()), 1411, "the payer appears twice");
    let unsigned = g.with(|_, a| a[acct::PAYER] = w(opener().pubkey()));
    s.graduation(world, "payer without signature", &unsigned, Expect::Runtime("Wrapper", "MissingRequiredSignature"), "the payer must sign").nothing_created();
    let read_only = g.with(|_, a| a[acct::PAYER] = rs(opener().pubkey()));
    s.case(&mut world.clone(), "payer not writable", "A graduation is refused: the payer pays", &read_only.ixs(), &[&opener()], wrapper_code(1411), "the payer is read-only").nothing_created();

    early(s, "curve of another program", g.with(|_, a| a[acct::CURVE] = w(slot_key(site_a().mint))), 1400, "account 24 belongs to the Register");
    for (name, change) in [("a curve record of another size", (|d| d.push(0)) as fn(&mut Vec<u8>)), ("a curve record with another magic", |d| d[0] ^= 1)] {
        let mut world = world.clone();
        let lamports = world.rent(577);
        world.patch(site_a().key, |a| { change(&mut a.data); a.lamports = lamports; });
        s.graduation(&world, name, &g, wrapper_code(1400), "account 24 is no curve record").nothing_created();
    }
    early(s, "another share mint", g.with(|_, a| a[acct::SHARES] = w(site_a().shares(1))), 1400, "the share mint is not the one in the curve record");
    let config_of = |k: Address| g.with(|_, a| a[acct::CONFIG] = r(k));
    s.graduation(world, "another account as config", &config_of(slot_key(site_a().mint)), Expect::Code("Curve", 1100), "the Curve checks the config in the handover");
    early(s, "another account as release", g.with(|_, a| a[acct::RELEASE] = r(slot_key(site_a().mint))), 1409, "account 27 has another size");
    let mut two = world.clone();
    let successor = two.propose(wrapper());
    s.graduation(&two, "a release that is not active", &g.with(|_, a| a[acct::RELEASE] = r(successor)), wrapper_code(1409), "the curve is bound to another release").nothing_created();

    let mut replaced = world.clone();
    let other = named("another wrapper");
    replaced.sim.add_program(other, &elf("IDLE"));
    let foreign = replaced.release(other);
    replaced.patch(site_a().key, |a| { put(&mut a.data, crv::RELEASE, foreign.as_ref()); put(&mut a.data, crv::HEAD, &2u64.to_le_bytes()); });
    s.graduation(&replaced, "a curve bound to a release of another Wrapper", &replaced.graduation(), wrapper_code(1409), "the bound release belongs to another Wrapper").nothing_created();

    let bumps = ["pool", "reserve receiver", "market", "adapter state", "oracle authority", "reward recipient", "portfolio", "matcher context", "deposit escrow", "share escrow", "release escrow", "fee escrow"];
    for (i, name) in bumps.into_iter().enumerate() {
        let changed = g.with(|d, _| d[25 + i] = d[25 + i].wrapping_sub(1));
        if name == "reward recipient" {
            // No account of the instruction stands at that address: the market gets it as it is.
            s.graduation(world, "another bump for the reward recipient", &changed, Expect::Code("Verifier", 1313), "the market's reward recipient is not the canonical address");
        } else {
            early(s, &format!("another bump for the {name}"), changed, 1408, &format!("the {name} is not at the address of that bump"));
        }
    }
    let targets = [(acct::POOL, "pool"), (acct::RESERVE, "reserve receiver"), (acct::MARKET, "market"), (acct::ORACLE, "oracle authority"), (acct::ADAPTER, "adapter state"), (acct::PORTFOLIO, "portfolio"),
        (acct::MATCHER, "matcher context"), (acct::DEPOSIT, "deposit escrow"), (acct::SHARE, "share escrow"), (acct::RELEASE_ESCROW, "release escrow"), (acct::FEE, "fee escrow")];
    for (i, name) in targets {
        early(s, &format!("{name} at another address"), g.with(|_, a| a[i].pubkey = named("another address")), 1408, &format!("the {name} is not at its address"));
        if i == acct::ORACLE { continue; }
        let mut taken = world.clone();
        taken.sim.set_constructed(g.graduate.accounts[i].pubkey, Account { lamports: world.rent(1), data: vec![0], owner: third_party(), executable: false, rent_epoch: 0 });
        s.graduation(&taken, &format!("{name} exists already"), &g, wrapper_code(1408), &format!("an account exists at the address of the {name}")).nothing_created();
    }
    canonical_bumps(s, world, &g);

    s.group = "WRP-EVIDENCE";
    let g = g.as_published();
    let mut published = world.clone();
    published.must(&[ix_publish(site_a().mint, 1)], &[]);
    let price = price_key(site_a().mint, 1);
    for (name, offset, bytes, code, condition) in [
        ("a price of zero", 73, vec![0u8; 8], 1433, "the price is zero"), ("a depth above 64 bits", 216, vec![0xff; 8], 1448, "the sum of both depths exceeds 64 bits"),
        ("a depth without an order size", 216, [2u64.to_le_bytes(), 2u64.to_le_bytes()].concat(), 1433, "the largest order would be zero"),
    ] {
        let mut world = published.clone();
        world.patch(price, |a| put(&mut a.data, offset, &bytes));
        s.graduation(&world, name, &g, wrapper_code(code), condition);
    }
}

/// GRAD-BUMP: another valid address of the same seeds, supplied to Wrapper and Curve alike.
fn canonical_bumps(s: &mut Suite, world: &World, g: &Graduation) {
    s.group = "GRAD-BUMP";
    let pool = g.pool.key;
    let second = |program: Address, seeds: &[&[u8]], canonical: u8| {
        (0..canonical).rev().find_map(|b| {
            let bump = [b];
            let seeds: Vec<&[u8]> = seeds.iter().copied().chain([&bump[..]]).collect();
            Address::create_program_address(&seeds, &program).ok().map(|k| (k, b))
        }).expect("a second address")
    };
    #[rustfmt::skip]
    let owned: [(&[u8; 4], usize, usize, &str, u32); 8] = [
        (b"mrkt", 2, 5, "market", 1302), (b"adpt", 3, 8, "adapter state", 1324), (b"pfl_", 6, 6, "portfolio", 1314), (b"mctx", 7, 7, "matcher context", 1321), (b"desc", 8, 10, "deposit escrow", 1351),
        (b"sesc", 9, 11, "share escrow", 1352), (b"resc", 10, 12, "release escrow", 1353), (b"rwrd", 5, 0, "reward recipient", 1313),
    ];
    for (tag, bump_at, _, name, code) in owned {
        let version = 0u32.to_le_bytes();
        let seeds: Vec<&[u8]> = if tag == b"mctx" { vec![tag, pool.as_ref(), &version] } else { vec![tag, pool.as_ref()] };
        let canonical = g.pool.bumps[bump_at];
        let (other, bump) = second(wrapper(), &seeds, canonical);
        let before = Address::find_program_address(&seeds, &wrapper()).0;
        let mut g = g.clone();
        for ix in [&mut g.graduate, &mut g.finalize] {
            for a in ix.accounts.iter_mut().filter(|a| a.pubkey == before) { a.pubkey = other; }
        }
        g.graduate.data[25 + bump_at] = bump;
        g.finalize.data[18 + bump_at - 2] = bump;
        if tag == b"adpt" {
            // The oracle authority follows the adapter state's address.
            let old = g.pool.oracle;
            let (oracle, oracle_bump) = pda(adapter_program(), &[b"orac", other.as_ref()]);
            for a in g.graduate.accounts.iter_mut().filter(|a| a.pubkey == old) { a.pubkey = oracle; }
            g.graduate.data[29] = oracle_bump;
            g.finalize.data[20] = oracle_bump;
        }
        s.graduation(world, &format!("{name} at the address of bump {bump} instead of {canonical}"), &g, Expect::Code("Verifier", code), &format!("the {name} stands at a valid, but not the canonical address"));
    }
    let mut tail = g.clone();
    tail.finalize.data[18] ^= 1;
    s.graduation(world, "a wrong bump in the Curve's tail", &tail, Expect::Code("Verifier", 1354), "a bump of the tail is not the one the search found");
}

impl Row {
    /// The refusal came before the first creation or transfer; Publish is an instruction of its own.
    fn nothing_created(&mut self) -> &mut Self { self.before_any_call() }
}

/// Two conditions broken at once: the one that stands first in section 11.10 decides.
fn order_cases(s: &mut Suite, world: &World) {
    s.group = "WRP-ORDER";
    let g = world.graduation();
    type Edit = fn(&mut Vec<u8>, &mut Vec<AccountMeta>);
    #[rustfmt::skip]
    let steps: [(&str, Expect, Edit); 10] = [
        ("data length", wrapper_code(1403), |d, _| d.push(0)),
        ("account count", wrapper_code(1411), |_, a| a.push(r(verifier()))),
        ("account list", wrapper_code(1411), |_, a| a[29] = a[28].clone()),
        ("signature", Expect::Runtime("Wrapper", "MissingRequiredSignature"), |_, a| a[0] = w(opener().pubkey())),
        ("writable payer", wrapper_code(1411), |_, a| a[0] = AccountMeta { is_writable: false, is_signer: a[0].pubkey == keeper().pubkey(), pubkey: opener().pubkey() }),
        ("identities", wrapper_code(1405), |_, a| a[7].pubkey = named("another identity")),
        ("curve record", wrapper_code(1400), |_, a| a[acct::SHARES].pubkey = named("another share mint")),
        ("release", wrapper_code(1409), |_, a| a[acct::RELEASE].pubkey = named("another release")),
        ("addresses", wrapper_code(1408), |_, a| a[acct::FEE].pubkey = named("another address")),
        ("funding", wrapper_code(1416), |d, _| put(d, 9, &[0; 16])),
    ];
    for (i, (first, expect, break_first)) in steps.iter().enumerate() {
        for (later, _, break_later) in &steps[i + 1..] {
            let g = g.with(|d, a| { break_first(d, a); break_later(d, a); });
            let opener = opener();
            let signers: Vec<&Keypair> = g.graduate.accounts.iter().filter(|a| a.is_signer && a.pubkey == opener.pubkey()).map(|_| &opener).collect();
            s.case(&mut world.clone(), &format!("{first} before {later}"), "A graduation is refused by the first check in section 11.10", &g.ixs(), &signers, expect.clone(), &format!("{first} and {later} are both wrong")).nothing_created();
        }
    }
}

/// Section 0 for every account of the graduation.
fn creation_cases(s: &mut Suite, world: &World) {
    s.group = "WRP-FUNDING";
    let g = world.graduation();
    let p = &g.pool;
    let targets = [(p.key, 640, "pool"), (p.reserve_receiver, 165, "reserve receiver"), (p.market, 464, "market"), (p.adapter, 312, "adapter state"), (p.portfolio, 976, "portfolio"), (p.matcher, 1_856, "matcher context"),
        (p.deposit_escrow, 165, "deposit escrow"), (p.share_escrow, 165, "share escrow"), (p.release_escrow, 165, "release escrow"), (p.fee_escrow, 165, "fee escrow")];
    let (base, per_byte) = world.rent_terms();
    let rent = |size: usize| base + per_byte * size as u64;
    let funded = |base: u64, per_byte: u64| g.with(|d, _| { put(d, 9, &base.to_le_bytes()); put(d, 17, &per_byte.to_le_bytes()); });
    let payer = keeper().pubkey();
    let record = rent(320);
    let priority = u64::from(g.limit) * 1_000 / 1_000_000;
    for (name, present, base, per_byte) in [("exact funding", None, base, per_byte), ("overfunding", None, base + 1_000, per_byte), ("dust present", Some(0), base, per_byte), ("lamports already present", Some(1), base, per_byte),
                                            ("full minimum present and no funding input", Some(2), 0, 0), ("more present than the target", Some(3), base, per_byte)] {
        let mut world = world.clone();
        let mut debit = 0;
        let mut held = vec![];
        for (k, size, _) in &targets {
            let there = match present { None => 0, Some(0) => 1, Some(1) => (rent(*size) / 2).max(rent(0)), Some(2) => rent(*size), _ => rent(*size) + 5 };
            if there > 0 { prefunded(&mut world, *k, there); }
            let target = base + per_byte * *size as u64;
            debit += target.saturating_sub(there);
            held.push(target.max(there));
        }
        let before = world.lamports(payer);
        let row = s.graduates(&mut world, name, "Every created account holds max(present, target), paid by the payer", &funded(base, per_byte), 50_000_000, 2 * DEPTH);
        for ((k, _, account), held) in targets.iter().zip(&held).filter(|((k, ..), _)| *k != p.reserve_receiver) {
            row.check(world.lamports(*k) == *held, &format!("{account} holds max(present, target)"));
        }
        // The receiver is created and closed again; its lamports end with the payer.
        let expected = debit + record + FEE_PER_SIGNATURE + priority - held[1];
        row.check(before - world.lamports(payer) == expected, "the payer is debited the differences, the market record and the fee, and gets the receiver's lamports back").metric("debitLamports", expected);
    }
    for (k, size, name) in &targets {
        let mut world = world.clone();
        for (other, size, _) in targets.iter().filter(|(other, ..)| other != k) { prefunded(&mut world, *other, rent(*size)); }
        let label: &'static str = Box::leak(name.to_string().into_boxed_str());
        // The receiver is gone before the runtime looks at rent; the Token program looks earlier.
        let short = if *size == 165 { Expect::Code("Token", 0) } else { Expect::Rent(*k, label) };
        let who = if *size == 165 { "the Token program refuses an account below rent exemption" } else { "the runtime refuses an account below rent exemption" };
        s.graduation(&world, &format!("{name} one lamport short"), &funded(rent(*size) - 1, 0), short.clone(), who);
        s.graduation(&world, &format!("{name} without any funding"), &funded(0, 0), wrapper_code(1416), "the new account would hold nothing and disappear").nothing_created();
        let mut dust = world.clone();
        prefunded(&mut dust, *k, 1);
        s.graduation(&dust, &format!("{name}, dust and no funding input"), &funded(0, 0), short, who);
    }
    for (name, base, per_byte, condition) in [("product", 0, u64::MAX, "the product exceeds 64 bits"), ("sum", u64::MAX, 1, "the sum exceeds 64 bits"), ("only the largest account", 0, u64::MAX / 1_856 + 1, "only the target of the matcher context exceeds 64 bits")] {
        s.graduation(world, &format!("funding overflow, {name}"), &funded(base, per_byte), wrapper_code(1448), condition).nothing_created();
    }
    s.graduation(world, "largest funding without overflow", &funded(u64::MAX, 0), Expect::Code("System", 1), "the payer does not hold the stated amount");
    let poor = wallet("poor payer");
    let mut with_poor = world.clone();
    with_poor.sim.airdrop(&poor.pubkey(), 5_000_000);
    let g = g.with(|_, a| a[0] = ws(poor.pubkey()));
    s.case(&mut with_poor, "a payer without the funds", "A graduation is refused: the payer holds less than the funding", &g.ixs(), &[&poor], Expect::Code("System", 1), "the payer holds less than the funding");
}

fn prefunded(world: &mut World, k: Address, lamports: u64) {
    let account = Account { lamports, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 };
    if lamports < world.rent(0) { world.sim.set_constructed(k, account) } else { world.sim.set_account(k, account) }
}

/// A graduation outside its transaction, and components that do nothing.
fn context_cases(s: &mut Suite, world: &World) {
    s.group = "WRP-CONTEXT";
    let g = world.graduation();
    let publish = ix_publish(site_a().mint, 1);
    let alone = vec![compute_limit(1_400_000), publish.clone(), g.graduate.clone()];
    let expect = |code: u32| Expect::Code("Curve", code);
    s.case(&mut world.clone(), "GraduateV1 without FinalizeHandoverV1", "The Curve hands nothing over unless its own check follows", &alone, &[], expect(1113), "no FinalizeHandoverV1 follows");
    let mut stale = world.clone();
    stale.must(&[ix_set_params(&stale, TARGET + 1, FEE_BPS)], &[&operator()]);
    s.graduates(&mut stale, "parameters changed since the quote", "New parameters for later curves do not stop a full curve", &g, 50_000_000, 2 * DEPTH);
    let targets = (u64_at(&stale.data(config_key()), 176), stale.curve(&site_a()).u(crv::TARGET));
    s.rows.last_mut().unwrap().check(targets == (TARGET + 1, TARGET), "the platform has the new target and the curve its own");
    let mut moved = world.clone();
    let next = moved.release(wrapper());
    let into_next = g.with(|d, a| { put(d, 1, &2u64.to_le_bytes()); a[acct::RELEASE] = r(next); });
    s.graduation(&moved, "a release activated since the purchases", &into_next, wrapper_code(1409), "the curve is bound to the release its holders bought into").nothing_created();
    s.graduation(&moved, "the bound release with the head's version", &g.with(|d, _| put(d, 1, &2u64.to_le_bytes())), expect(1103), "the version is not the bound one");
    s.graduates(&mut moved, "the bound release after an activation", "A full curve graduates into the release its holders bought into while another one is the head", &g, 50_000_000, 2 * DEPTH);
    s.rows.last_mut().unwrap().check(moved.head() == next && key_at(&moved.data(g.pool.key), 432) == release_key(1), "release 2 is the head and the pool names release 1");

    // Core's accounts survive the replacement of its program, which the simulator marks as constructed.
    s.group = "WRP-REPLACED";
    for (id, name, expect, condition) in [
        (curve_program(), "a Curve that hands nothing over", wrapper_code(1401), "the receivers did not get reserve and buffer"),
        (core(), "a Core that does nothing", Expect::Code("Adapter", 100), "the Adapter finds no market"),
        (adapter_program(), "an Adapter that does nothing", Expect::Code("Matcher", 100), "the Matcher finds no adapter state"),
        (matcher_program(), "a Matcher that does nothing", Expect::Code("Verifier", 1388), "the matcher context is empty"),
    ] {
        let mut world = world.clone();
        world.sim.replace_program(id, &elf("IDLE"));
        s.graduation(&world, name, &g, expect, condition);
    }
}
