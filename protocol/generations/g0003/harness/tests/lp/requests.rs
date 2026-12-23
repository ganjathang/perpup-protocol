// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// LP-REQUEST-1 to -3: what a request stores and moves, and what refuses it.

impl After {
    fn request(&mut self, user: &str, nonce: u32, fields: &[(usize, u64)], kind: u8, flags: u8, lot: u32, target: u64) {
        let (p, (slot, now)) = (self.pool, self.before.now());
        let (k, bump) = p.request(at(user), nonce);
        let mut d = vec![0; 208];
        put(&mut d, 0, b"PULPRQ02");
        (d[8], d[req::KIND], d[req::FLAGS]) = (bump, kind, flags);
        put(&mut d, req::NONCE, &nonce.to_le_bytes());
        put(&mut d, req::LOT, &lot.to_le_bytes());
        keys(&mut d, &[(16, p.key), (req::USER, at(user)), (req::QUOTE, quote_of(user)), (req::SHARE, self.before.shares(&p, user))]);
        words(&mut d, &[(req::SLOT, slot), (req::TIME, now as u64)]);
        words(&mut d, fields);
        self.created(k, "request", d, at(user), target);
    }
    fn deposit_requested(&mut self, q: &Deposit) {
        let p = self.pool;
        self.request(q.user, q.nonce, &[(req::AMOUNT, q.amount), (req::MIN_OUT, q.min_out)], 0, 0, 0, self.before.rent(208));
        self.moves(quote_of(q.user), p.deposit_escrow, q.amount);
        self.pool(pol::PENDING_DEPOSIT, q.amount.into());
    }
    fn redemption_requested(&mut self, q: &Redemption) {
        let (p, user) = (self.pool, at(q.user));
        self.request(q.user, q.nonce, &[(req::AMOUNT, q.shares), (req::MIN_OUT, q.min_out), (req::MAX_FORFEIT, q.max_forfeit)], 1, q.flags, q.lot, self.before.rent(208));
        if q.flags & NO_LOCK == 0 {
            let epoch = self.before.u(p.key, pol::EPOCH);
            let (k, bump) = p.lot(user, q.lot);
            let mut d = vec![0; 104];
            put(&mut d, 0, b"PULOT001");
            d[8] = bump;
            put(&mut d, 12, &q.lot.to_le_bytes());
            keys(&mut d, &[(24, p.key), (56, user)]);
            words(&mut d, &[(16, epoch), (88, q.nonce.into())]);
            self.created(k, "lot", d, user, self.before.rent(104));
        }
        self.moves(self.before.shares(&p, q.user), p.share_escrow, q.shares);
        self.pool(pol::PENDING_REDEEM, q.shares.into());
    }
}

fn request_cases(s: &mut Suite) {
    let mut world = World::graduated();
    let p = Pool::new(site_a(), 1);
    s.group = "LP-REQUEST-1";
    for (name, q) in [("a deposit request", Deposit { min_out: 5, ..deposit("alice", 123_456_789) }), ("a second deposit request of the same user", Deposit { nonce: 0, ..deposit("alice", 1) }),
                      ("a deposit request of the largest nonce", Deposit { nonce: u32::MAX, ..deposit("bob", 7) })] {
        let mut after = After::new(&world, &p);
        after.deposit_requested(&q);
        let ix = world.ix_request_deposit(&p, &q);
        s.leaves(&mut world, name, "The amount moves to the escrow, the request stores every field, the pending counter rises", &[ix], &[&wallet(q.user)], &after);
    }
    let held = world.tokens(world.shares(&p, "bob"));
    s.group = "LP-REQUEST-2";
    let with_lot = "The shares move to the escrow; the lot is created with the request, without shares and with its nonce";
    for (name, proves, q) in [("a redemption request with a reserved lot", with_lot, Redemption { min_out: 9, max_forfeit: 3, ..redemption("bob", held / 2) }),
                              ("a redemption request without a locked part", "The shares move to the escrow and no lot is created", Redemption { flags: NO_LOCK, nonce: 2, lot: 9, ..redemption("bob", 1) }),
                              ("a second reserved lot", with_lot, Redemption { flags: 0, lot: 0, nonce: 3, max_forfeit: 0, ..redemption("bob", 2) })] {
        let mut after = After::new(&world, &p);
        after.redemption_requested(&q);
        let ix = world.ix_request_redeem(&p, &q);
        s.leaves(&mut world, name, proves, &[ix], &[&wallet(q.user)], &after);
        let lot = world.data(p.lot(at("bob"), q.lot).0);
        let reserves = q.flags & NO_LOCK == 0;
        s.rows.last_mut().unwrap().check(reserves != lot.is_empty(), if reserves { "the reserved lot exists" } else { "no account exists at the lot's address" });
    }

    s.group = "LP-REQUEST-3";
    let world = World::graduated();
    let bob = wallet("bob");
    let q = deposit("bob", 50 * USDC);
    let ix = world.ix_request_deposit(&p, &q);
    // One lamport too little: the runtime refuses the new account; lamports already there count.
    let short = edited(&ix, |d, _| { let fund = world.rent(208) - 1; put(d, 21, &fund.to_le_bytes()); });
    s.refused(&world, "a deposit request one lamport below rent exemption", short.clone(), &[&bob], Expect::Rent(p.request(at("bob"), 101).0, "request"), "the runtime decides about rent");
    redemption_funding(s, &world, &p);
    prefunded(s, &world, &p);
    let more = world.tokens(world.shares(&p, "bob")) + 1;
    s.refused(&world, "a redemption of more shares than the user holds", world.ix_request_redeem(&p, &redemption("bob", more)), &[&bob], Expect::Code("Token", 1), "the Token program moves no more than there is");
    let approved = { let mut world = world.clone(); world.patch(quote_of("bob"), |a| { a.data[72] = 1; put(&mut a.data, 129, &[1]); }); world };
    s.case(&mut approved.clone(), "a quote account with a delegate and a close authority", "1424 is about the share account only", &[approved.ix_request_deposit(&p, &deposit("bob", 5))], &[&bob], Expect::Ok, "");

    deposit_order(s, &world, &p);
    redemption_order(s, &world, &p);
}

/// `rentBase` and `rentPerByte` in the data of RequestRedeem (section 11.1).
const RENT_BASE: usize = 34;
const RENT_PER_BYTE: usize = 42;

impl World {
    /// The same request with other funding terms. Every other field stays as it was.
    fn with_rent(&self, ix: &Instruction, base: u64, per_byte: u64) -> Instruction {
        let terms = |d: &[u8]| (u64_at(d, RENT_BASE), u64_at(d, RENT_PER_BYTE));
        assert_eq!((ix.data.len(), terms(&ix.data)), (50, self.rent_terms()), "the data ends with the funding terms");
        let edited = edited(ix, |d, _| { for (at, v) in [(RENT_BASE, base), (RENT_PER_BYTE, per_byte)] { put(d, at, &v.to_le_bytes()); } });
        assert!(terms(&edited.data) == (base, per_byte) && edited.data[..RENT_BASE] == ix.data[..RENT_BASE], "only the funding terms differ");
        edited
    }
}

/// The request and its lot are funded from the same terms. Each is short alone while the other
/// already holds its full rent.
fn redemption_funding(s: &mut Suite, world: &World, p: &Pool) {
    let bob = wallet("bob");
    let ix = world.ix_request_redeem(p, &redemption("bob", 5));
    let (request, lot) = (p.request(at("bob"), 1).0, p.lot(at("bob"), 7).0);
    let (base, per_byte) = world.rent_terms();
    for (short, name, full, size) in [(request, "request", lot, 104), (lot, "lot", request, 208)] {
        let mut world = world.clone();
        world.must(&[ix_lamports(full, world.rent(size))], &[&opener()]);
        s.refused(&world, &format!("a redemption, only the {name} one lamport below rent exemption"), world.with_rent(&ix, base - 1, per_byte), &[&bob], Expect::Rent(short, name), "the runtime decides about rent");
        s.code(&world, &format!("a redemption, only the {name} without lamports"), world.with_rent(&ix, 0, 0), &[&bob], 1416, "every new account is funded on its own");
    }
}

/// Lamports that somebody placed at the addresses lower the user's debit and change nothing else.
fn prefunded(s: &mut Suite, world: &World, p: &Pool) {
    let mut world = world.clone();
    let q = redemption("bob", 5);
    let (user, dust) = (at("bob"), world.rent(0));
    for k in [p.request(user, 1).0, p.lot(user, 7).0] { world.must(&[ix_lamports(k, dust)], &[&opener()]); }
    let mut after = After::new(&world, p);
    after.redemption_requested(&q);
    let ix = world.ix_request_redeem(p, &q);
    s.leaves(&mut world, "lamports already at both addresses", "The user pays only what is missing", &[ix], &[&wallet("bob")], &after);
}

/// A used address for a record: another program cannot allocate there, so the state is constructed.
fn occupied(k: Address) -> impl Fn(&mut World, &mut Instruction) {
    move |world: &mut World, _: &mut Instruction| world.sim.set_constructed(k, Account { lamports: 10_000_000, data: vec![0; 8], owner: wrapper(), executable: false, rent_epoch: 0 })
}
/// Funding and target faults of an instruction that carries `rentBase` and `rentPerByte` at `at`.
fn account_faults(account: Address, position: usize, mint_code: u32, what: &str) -> Vec<Fault> {
    vec![
        fault(mint_code, &format!("{what} of another program"), move |world, _| world.patch(account, |a| a.owner = third_party())),
        fault(mint_code, &format!("{what} of another mint"), move |world, _| world.patch(account, |a| a.data[0] ^= 1)),
        fault(mint_code, &format!("{what} of another owner"), move |world, _| world.patch(account, |a| a.data[32] ^= 1)),
        fault(mint_code, &format!("{what} that does not exist"), move |_, ix| ix.accounts[position].pubkey = named(&format!("no account for {position}"))),
    ]
}
fn delegated(account: Address) -> Vec<Fault> {
    vec![fault(1424, "a share account with a delegate", move |world, _| world.patch(account, |a| a.data[72] = 1)),
         fault(1424, "a share account with a close authority", move |world, _| world.patch(account, |a| a.data[129] = 1))]
}

fn deposit_order(s: &mut Suite, world: &World, p: &Pool) {
    let q = deposit("bob", 50 * USDC);
    let ix = world.ix_request_deposit(p, &q);
    let (market, pool, shares, request) = (p.market, p.key, world.shares(p, "bob"), p.request(at("bob"), 101).0);
    let mut faults = prefix(&ix, 1, &[2, 3, 7, 8, 9, 10]);
    faults.push(fault(1421, "an amount of zero", |_, ix| put(&mut ix.data, 1, &[0; 8])));
    faults.push(fault(1406, "a market in wind-down", move |world, _| world.patch(market, |a| a.data[mkt::STATUS] = 1)));
    faults.extend(account_faults(quote_of("bob"), 5, 1422, "a quote account"));
    faults.extend(account_faults(shares, 6, 1422, "a share account"));
    faults.extend(delegated(shares));
    faults.push(clock_fault(1470));
    faults.push(copied(1420, "another address for the request", 4).on("request"));
    faults.push(fault(1423, "a nonce in use", occupied(request)).on("request"));
    faults.push(fault(1448, "a pending counter at its end", move |world, _| world.patch_u64(pool, pol::PENDING_DEPOSIT, MAX)));
    faults.push(fault(1416, "no lamports for the request", |_, ix| put(&mut ix.data, 21, &[0; 8])));
    s.order(world, &ix, &[&wallet("bob")], without_positions(faults, &[(5, "a quote account"), (6, "a share account")]));
}

fn redemption_order(s: &mut Suite, world: &World, p: &Pool) {
    let ix = world.ix_request_redeem(p, &redemption("bob", 5));
    let (market, pool, shares, request, lot) = (p.market, p.key, world.shares(p, "bob"), p.request(at("bob"), 1).0, p.lot(at("bob"), 7).0);
    let mut faults = vec![fault(1403, "the retired flag bit 1", |_, ix| ix.data[17] = 2).on("flags"), fault(1403, "an unknown flag bit", |_, ix| ix.data[17] = 8).on("flags"),
                          fault(1411, "flag bit 2 with an account for a lot", |_, ix| ix.data[17] = NO_LOCK).on("flags count")];
    faults.splice(0..0, prefix(&ix, 1, &[2, 3, 7, 8, 9]).drain(..1));
    faults.extend(prefix(&ix, 1, &[2, 3, 7, 8, 9]).drain(1..));
    faults.iter_mut().filter(|f| f.name == "one account more").for_each(|f| f.field = "count");
    faults.push(fault(1421, "zero shares", |_, ix| put(&mut ix.data, 1, &[0; 8])));
    faults.push(fault(1406, "a market in wind-down", move |world, _| world.patch(market, |a| a.data[mkt::STATUS] = 1)));
    faults.extend(account_faults(shares, 5, 1422, "a share account"));
    faults.extend(delegated(shares));
    faults.extend(account_faults(quote_of("bob"), 6, 1422, "a quote account"));
    faults.push(clock_fault(1470));
    faults.push(copied(1420, "another address for the request", 4).on("request"));
    faults.push(fault(1423, "a nonce in use", occupied(request)).on("request"));
    faults.push(copied(1436, "another address for the lot", 10).on("lot"));
    faults.push(fault(1436, "a lot number in use", occupied(lot)).on("lot"));
    faults.push(fault(1448, "a pending counter at its end", move |world, _| world.patch_u64(pool, pol::PENDING_REDEEM, MAX)));
    faults.push(fault(1448, "a rent target above 64 bits", |_, ix| put(&mut ix.data, RENT_PER_BYTE, &[255; 8])).on("rent"));
    faults.push(fault(1416, "no lamports for the request and the lot", |_, ix| put(&mut ix.data, RENT_BASE, &[0; 16])).on("rent"));
    s.order(world, &ix, &[&wallet("bob")], without_positions(faults, &[(5, "a share account"), (6, "a quote account")]));
}

/// Faults that replace or change the same token account exclude each other.
fn without_positions(mut faults: Vec<Fault>, accounts: &[(usize, &'static str)]) -> Vec<Fault> {
    for f in &mut faults {
        for (_, what) in accounts { if f.name.starts_with(what) { f.field = what; } }
    }
    faults
}
