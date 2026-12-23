// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Opcode, data length, account count, aliases, privileges and signatures (sections 0, 8.3 and 15).

struct Shape {
    name: &'static str, world: World,
    /// The FEED instruction is the last one.
    ixs: Vec<Instruction>,
    /// Positions that must be writable, position of the system program, positions that may be equal.
    writable: &'static [usize], system: Option<usize>, alias: Option<(usize, usize)>,
    signs: bool,
}

/// Every instruction in a state in which it succeeds, paid by a wallet that is not the fee payer.
fn shapes() -> Vec<Shape> {
    let mut world = World::ready();
    let rent = world.rent(304);
    let r = direct();
    let observe = signed(&world, feed(), &message(|_| {}));
    let init_ref = vec![ix_init_ref(feed(), wsol(), rent)];
    let init_price = vec![ix_init_price(feed(), token(), 0, rent)];
    let before = world.clone();
    world.observe(feed(), &r);
    let recorded = world.clone();
    world.must(&[ix_aggregate(feed(), &r, None)]);
    world.init_price(feed(), token(), 0);
    let mut all = vec![
        Shape { name: "Observe", world: before.clone(), ixs: observe, writable: &[0, 1], system: Some(3), alias: None, signs: true },
        Shape { name: "Aggregate", world: recorded, ixs: vec![ix_aggregate(feed(), &r, None)], writable: &[0], system: None, alias: Some((3, 4)), signs: false },
        Shape { name: "InitMintRef", world: before.clone(), ixs: init_ref, writable: &[0, 1], system: Some(2), alias: None, signs: true },
        Shape { name: "InitPrice", world: before, ixs: init_price, writable: &[0, 1], system: Some(3), alias: None, signs: true },
        Shape { name: "Publish", world, ixs: vec![ix_publish(feed(), token(), 0)], writable: &[0], system: None, alias: None, signs: false },
    ];
    for shape in all.iter_mut().filter(|s| s.signs) { shape.ixs.last_mut().unwrap().accounts[0].pubkey = stranger().pubkey(); }
    all
}

impl Shape {
    fn edited(&self, change: impl FnOnce(&mut Instruction)) -> Vec<Instruction> {
        let mut ixs = self.ixs.clone();
        change(ixs.last_mut().unwrap());
        ixs
    }
    fn refuse<'a>(&self, s: &'a mut Suite, name: &str, ixs: Vec<Instruction>, expect: Expect, condition: &str) -> &'a mut Row {
        let payer = stranger();
        let signs = ixs.last().unwrap().accounts.iter().any(|a| a.is_signer && a.pubkey == payer.pubkey());
        let signers: Vec<&Keypair> = if signs { vec![&payer] } else { vec![] };
        s.case(&mut self.world.clone(), &format!("{}: {name}", self.name), &format!("{} is refused: {condition}", self.name), &ixs, &signers, expect, condition)
    }
}
const MALFORMED: Expect = Expect::Code("Feed", 1000);
const ACCOUNTS: Expect = Expect::Code("Feed", 1001);

fn shape_cases(s: &mut Suite) {
    s.group = "FEED-OPCODES";
    let base = World::ready();
    let raw = |data: Vec<u8>| Instruction { program_id: feed(), accounts: vec![writable(ref_key(feed(), token()).0)], data };
    for op in [2u8, 6, 255] {
        s.refused(&base, &format!("unknown opcode {op}"), raw(vec![op]), &[], Expect::Runtime(PROGRAM, "InvalidInstructionData"), "the opcode is unknown");
    }
    s.refused(&base, "empty instruction data", raw(vec![]), &[], MALFORMED, "there is no opcode");
    s.refused(&base, "no accounts", Instruction { accounts: vec![], ..raw(vec![5]) }, &[], ACCOUNTS, "the account list is empty");

    for shape in shapes() {
        s.group = "FEED-OPCODES";
        let payer = stranger();
        let signers: Vec<&Keypair> = if shape.signs { vec![&payer] } else { vec![] };
        s.case(&mut shape.world.clone(), &format!("{}: valid", shape.name), "The instruction that the following cases change succeeds", &shape.ixs, &signers, Expect::Ok, "");
        shape.refuse(s, "one data byte more", shape.edited(|ix| ix.data.push(0)), MALFORMED, "the data is one byte too long");
        if shape.ixs.last().unwrap().data.len() > 1 {
            shape.refuse(s, "one data byte less", shape.edited(|ix| { ix.data.pop(); }), MALFORMED, "the data is one byte too short");
        }
        shape.refuse(s, "one account more", shape.edited(|ix| ix.accounts.push(readonly(named("one more account")))), ACCOUNTS, "the list has one account too many");
        shape.refuse(s, "one account less", shape.edited(|ix| { ix.accounts.pop(); }), ACCOUNTS, "the last account is missing");
        shape.refuse(s, "wrong data length and account count", shape.edited(|ix| { ix.data.push(0); ix.accounts.pop(); }), MALFORMED, "the data length is checked before the account count");
        for position in shape.writable {
            shape.refuse(s, &format!("account {position} is not writable"), shape.edited(|ix| ix.accounts[*position].is_writable = false), ACCOUNTS, &format!("account {position} must be writable"));
        }
        if let Some(position) = shape.system {
            shape.refuse(s, "another program instead of the system program", shape.edited(|ix| ix.accounts[position].pubkey = COMPUTE_BUDGET), ACCOUNTS, &format!("account {position} is not the system program"));
        }
        if shape.signs {
            shape.refuse(s, "payer has not signed", shape.edited(|ix| ix.accounts[0].is_signer = false), UNSIGNED, "the payer must sign");
            shape.refuse(s, "payer has not signed and is not writable", shape.edited(|ix| { ix.accounts[0].is_signer = false; ix.accounts[0].is_writable = false; }), UNSIGNED, "the signature is checked before the writable flag");
        }
        s.group = "ALIAS";
        alias_case(s, &shape);
    }
    s.group = "ALIAS";
    // The one permitted alias holds for the system program only.
    let mut world = vector_world();
    world.observe(feed(), &vector_round());
    let mut ix = ix_aggregate(feed(), &vector_round(), None);
    ix.accounts[4].pubkey = ix.accounts[3].pubkey;
    s.refused(&world, "Aggregate: the WSOL reference in positions 3 and 4", ix, &[], ACCOUNTS, "only the system program may stand in both positions");
}

/// Every pair of positions except the permitted one, sent one by one. The row shows the first pair.
fn alias_case(s: &mut Suite, shape: &Shape) {
    let count = shape.ixs.last().unwrap().accounts.len();
    let pairs: Vec<(usize, usize)> = (0..count).flat_map(|i| (i + 1..count).map(move |j| (i, j))).filter(|p| shape.alias != Some(*p)).collect();
    let aliased = |(i, j): (usize, usize)| shape.edited(|ix| ix.accounts[j] = ix.accounts[i].clone());
    let mut others = shape.world.clone();
    let mut accepted = vec![];
    for pair in &pairs[1..] {
        let ixs = aliased(*pair);
        let payer = stranger();
        let signers: Vec<&Keypair> = if ixs.last().unwrap().accounts.iter().any(|a| a.is_signer) { vec![&payer] } else { vec![] };
        let out = send(&mut others, &signers, &ixs);
        if !out.matches(&ACCOUNTS) || !out.changed.is_empty() { accepted.push(format!("{pair:?} {}", out.error)); }
    }
    let row = shape.refuse(s, "repeated accounts", aliased(pairs[0]), ACCOUNTS, &format!("any of {} pairs of positions names one account twice", pairs.len()));
    row.check(accepted.is_empty(), format!("the other {} pairs are refused with 1001 {}", pairs.len() - 1, accepted.join(", ")).trim_end()).metric("pairs", pairs.len() as u64);
}
