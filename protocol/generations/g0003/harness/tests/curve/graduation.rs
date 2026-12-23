// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The graduation transaction (sections 7.8, 7.9, 9.1 and 10.1): the Wrapper's instruction, which
// calls HandoverV1, and FinalizeHandoverV1 as the next and last one. Wrapper and Verifier are test
// programs. The test Verifier compares data and accounts of its call with a digest computed here.

/// Flags of the test Wrapper; each adds a fault or leaves a step out.
mod fault {
    pub const SKIP_CREATION: u16 = 1;
    pub const UNSIGNED_POOL: u16 = 2;
    pub const MINT_SHARE: u16 = 4;
    pub const MOVE_AUTHORITY: u16 = 8;
    pub const DONATE_ESCROW: u16 = 16;
    pub const SHORT_DEPOSIT: u16 = 32;
    pub const KEEP_RECEIVER: u16 = 64;
    pub const TOUCH_EVIDENCE: u16 = 128;
    pub const ACTIVATE: u16 = 256;
    pub const NESTED_FINALIZE: u16 = 512;
}

struct Graduation {
    site: Site, pool: Address, reserve_receiver: Address, buffer_receiver: Address, evidence: Address, market: Address, control: Address, unit: u64, tail_data: Vec<u8>,
    /// Top-level instructions before the compute limit is added: Wrapper, then the Curve.
    wrapper: Instruction, finalize: Instruction, extra_signers: Vec<Keypair>,
}

/// The digest account of the test Verifier: failure code, then the expected digest.
fn control_bytes(failure: u64, digest: [u8; 32]) -> Vec<u8> {
    let mut d = failure.to_le_bytes().to_vec();
    d.extend(digest);
    d
}

impl World {
    /// The graduation of mint A's curve into its release with current evidence and three tail accounts.
    fn graduation(&mut self) -> Graduation { self.graduation_with(1, vec![9, 8, 7, 6, 5, 4, 3, 2, 1, 0], wrapper()) }
    /// `more_tail` tail accounts follow market and control account.
    fn graduation_with(&mut self, more_tail: usize, tail_data: Vec<u8>, wrapper: Address) -> Graduation {
        self.graduation_of(site_a(), 0xf7, more_tail, tail_data, wrapper)
    }
    fn graduation_of(&mut self, site: Site, unit: u64, more_tail: usize, tail_data: Vec<u8>, wrapper: Address) -> Graduation {
        let (pool, pool_bump) = site.pool_under(wrapper);
        let receiver = |tag: &[u8; 4]| pda(wrapper, &[tag, pool.as_ref()]);
        let ((reserve_receiver, reserve_bump), (buffer_receiver, buffer_bump)) = (receiver(b"escr"), receiver(b"fesc"));
        let evidence = named("price evidence");
        let (slot, now) = self.now();
        if !self.exists(evidence) { self.evidence(evidence, EVIDENCE_SIZE, now, slot); }
        let (market, control) = (named("market"), named("aux"));
        self.third_party(market, vec![0x4d; 464]);
        let (release, version) = self.destination(&site);
        let (base, per_byte) = self.rent_terms();

        let mut d = vec![0u8];
        d.extend(version.to_le_bytes());
        // The twelve bumps of section 9.1. The test Wrapper uses pool, reserve receiver and fee escrow.
        let mut bumps = [0u8; 12];
        (bumps[0], bumps[1], bumps[11]) = (pool_bump, reserve_bump, buffer_bump);
        d.extend(bumps);
        d.extend(0u16.to_le_bytes());
        for v in [base, per_byte] { d.extend(v.to_le_bytes()); }
        d.extend(site.mint.as_ref());
        d.extend(site.epoch.to_le_bytes());
        let shares = self.curve(&site).key(crv::SHARES);
        let wrapper = Instruction { program_id: wrapper, data: d, accounts: vec![
            w(site.key), r(config_key()), r(release), w(pool), w(site.escrow()), w(site.fee_escrow()), w(shares), w(reserve_receiver), w(buffer_receiver), r(quote()), r(TOKEN),
            r(INSTRUCTIONS), w(key(ids::VAULT)), r(evidence), r(key(ids::PRE_STATE)), r(curve_program()), ws(opener().pubkey()), r(SYSTEM),
        ] };

        let mut d = vec![31u8];
        for v in [self.rent(320), unit] { d.extend(v.to_le_bytes()); }
        d.push(tail_data.len() as u8);
        d.extend(&tail_data);
        let mut accounts = vec![
            w(site.key), r(config_key()), r(release), r(evidence), r(shares), r(site.escrow()), r(key(ids::VAULT)), r(reserve_receiver), r(INSTRUCTIONS), r(verifier()), r(register()),
            w(slot_key(site.mint)), w(site.record().0), ws(opener().pubkey()), r(SYSTEM), r(pool), r(key(ids::PRE_STATE)), r(market), r(control),
        ];
        for i in 0..more_tail {
            let k = named(&format!("tail account {i}"));
            self.third_party(k, vec![i as u8; 8]);
            accounts.push(r(k));
        }
        let g = Graduation { site, pool, reserve_receiver, buffer_receiver, evidence, market, control, unit, tail_data, wrapper, finalize: curve_ix(d, accounts), extra_signers: vec![] };
        self.expect_graduation(&g, 0);
        g
    }
    /// Data and account keys of section 9.1, in order.
    fn expect_graduation(&mut self, g: &Graduation, failure: u64) {
        let c = self.curve(&g.site);
        let mut d = vec![0u8];
        for v in [c.u(crv::RESERVE), c.buffer_due(), self.supply(c.key(crv::SHARES))] { d.extend(v.to_le_bytes()); }
        for k in [g.site.mint, g.site.key, c.key(crv::SHARES)] { d.extend(k.as_ref()); }
        d.extend(g.site.epoch.to_le_bytes());
        d.extend(c.nonce().to_le_bytes());
        for k in [g.reserve_receiver, g.buffer_receiver] { d.extend(k.as_ref()); }
        d.extend(sha(&[&self.data(key(ids::PRE_STATE))]));
        d.extend(g.unit.to_le_bytes());
        d.push(g.tail_data.len() as u8);
        d.extend(&g.tail_data);
        let a = &g.finalize.accounts;
        let keys: Vec<Address> = [2, 3, 15, 16, 6].into_iter().chain(17..a.len()).map(|i| a[i].pubkey).collect();
        let mut parts: Vec<&[u8]> = vec![&d];
        parts.extend(keys.iter().map(|k| k.as_ref()));
        self.third_party(g.control, control_bytes(failure, sha(&parts)));
    }
    /// Exact bytes after a graduation of the present state.
    fn graduated_state(&self, g: &Graduation) -> Vec<(Address, Vec<u8>, &'static str)> {
        let before = self.curve(&g.site);
        let mut c = before.clone();
        let (slot, now) = self.now();
        let (release, version) = self.destination(&g.site);
        let (reserve, due, mint) = (c.u(crv::RESERVE), c.buffer_due(), c.key(crv::SHARES));
        let (escrow, vault) = (self.tokens(g.site.escrow()) - reserve, self.tokens(key(ids::VAULT)));
        let evidence = sha(&[b"PUGEV002", g.evidence.as_ref(), &self.data(g.evidence)]);
        c.0[crv::PHASE] = GRADUATED;
        for (at, v) in [(crv::GRADUATED, now as u64), (crv::RESERVE, 0), (crv::BUFFER_PAID, due), (crv::VAULT_BEFORE, vault), (crv::SUPPLY, self.supply(mint)),
                        (crv::ESCROW_AFTER, escrow)] {
            c.set(at, v);
        }
        c.sub(crv::FEE_HELD, due);
        for (at, k) in [(crv::RECEIVER, g.reserve_receiver), (crv::BUFFER_RECEIVER, g.buffer_receiver), (crv::POOL, g.pool), (crv::MARKET, g.market)] {
            put(&mut c.0, at, k.as_ref());
        }
        put(&mut c.0, crv::EVIDENCE, &evidence);
        put(&mut c.0, crv::PRE_STATE, &sha(&[&self.data(key(ids::PRE_STATE))]));

        let mut slot_bytes = self.data(slot_key(g.site.mint));
        let committed = u32::from_le_bytes(slot_bytes[12..16].try_into().unwrap()) + 1;
        put(&mut slot_bytes, 12, &committed.to_le_bytes());
        // An overtaken curve no longer holds the slot and leaves the rest of it alone.
        if key_at(&slot_bytes, 48) == g.site.key {
            put(&mut slot_bytes, 48, ZERO.as_ref());
            put(&mut slot_bytes, 80, g.site.record().0.as_ref());
            put(&mut slot_bytes, 144, &version.to_le_bytes());
        }
        let record = MarketInstanceV1 {
            bump: g.site.record().1, resolved_slot: None, epoch: g.site.epoch, mint: g.site.mint, release, market: g.market, aux: g.control, pool: g.pool,
            share_mint: mint, evidence: g.evidence, curve: g.site.key, release_seq: version, committed_slot: slot, unit_id: g.unit,
        };
        vec![
            (g.site.key, c.0, "curve"), (g.site.escrow(), self.with_tokens(g.site.escrow(), escrow), "reserve escrow"),
            (g.site.fee_escrow(), self.with_tokens(g.site.fee_escrow(), self.tokens(g.site.fee_escrow()) - due), "fee escrow"),
            (mint, mint_bytes(g.pool, self.supply(mint)), "share mint"), (key(ids::VAULT), self.with_tokens(key(ids::VAULT), vault + reserve + due), "vault"),
            (g.reserve_receiver, vec![], "reserve receiver"), (g.buffer_receiver, token_bytes(quote(), g.pool, 0), "buffer receiver"),
            (slot_key(g.site.mint), slot_bytes, "mint slot"), (g.site.record().0, record.bytes(), "market record"),
        ]
    }
}

impl Clone for Graduation {
    fn clone(&self) -> Self {
        Self { tail_data: self.tail_data.clone(), wrapper: self.wrapper.clone(), finalize: self.finalize.clone(), extra_signers: self.extra_signers.iter().map(Keypair::insecure_clone).collect(), ..*self }
    }
}

impl Graduation {
    fn ixs(&self) -> [Instruction; 3] { [compute_limit(1_400_000), self.wrapper_ix(), self.finalize.clone()] }
    fn flags(mut self, flags: u16) -> Self {
        let now = u16::from_le_bytes([self.wrapper.data[21], self.wrapper.data[22]]);
        put(&mut self.wrapper.data, 21, &(now | flags).to_le_bytes());
        self
    }
    /// Accounts of a fault at positions 18 to 21 of the Wrapper's instruction.
    fn extras(mut self, accounts: Vec<AccountMeta>) -> Self {
        self.wrapper.accounts.extend(accounts);
        self
    }
    /// The Wrapper's instruction as sent: 18 accounts, or 22 if a fault is requested.
    fn wrapper_ix(&self) -> Instruction {
        let mut ix = self.wrapper.clone();
        let after_handover = !(fault::SKIP_CREATION | fault::UNSIGNED_POOL | fault::SHORT_DEPOSIT | fault::KEEP_RECEIVER);
        if u16::from_le_bytes([ix.data[21], ix.data[22]]) & after_handover != 0 || ix.accounts.len() > 18 {
            for i in ix.accounts.len()..22 { ix.accounts.push(r(named(&format!("unused account {i}")))); }
        }
        ix
    }
    fn wrapper_account(mut self, position: usize, k: Address) -> Self { self.wrapper.accounts[position].pubkey = k; self }
    fn finalize_account(mut self, position: usize, k: Address) -> Self { self.finalize.accounts[position].pubkey = k; self }
    fn signed_by(mut self, k: Keypair) -> Self { self.extra_signers.push(k); self }
    /// Names the pool address of another valid bump.
    fn other_pool_bump(mut self) -> Self {
        let (mint, epoch) = (self.site.mint, self.site.epoch.to_le_bytes());
        let valid = |b: &u8| Address::create_program_address(&[b"curv", mint.as_ref(), &epoch, &[*b]], &self.wrapper.program_id).is_ok();
        self.wrapper.data[9] = (0..self.wrapper.data[9]).rev().find(valid).expect("a second valid bump");
        self
    }
    /// Creates both receivers in a transaction of their own and leaves the creation out later.
    fn prepared(self, world: &mut World) -> Self {
        let mut prepare = self.wrapper.clone();
        prepare.data[0] = 2;
        world.must(&[prepare], &[&opener()]);
        self.flags(fault::SKIP_CREATION)
    }
}

impl Suite {
    fn graduation(&mut self, world: &World, name: &str, g: &Graduation, expect: Expect, condition: &str) -> &mut Row {
        let mut signers: Vec<&Keypair> = g.extra_signers.iter().collect();
        let opener = opener();
        signers.push(&opener);
        let ixs = g.ixs();
        self.case(&mut world.clone(), name, &format!("A graduation is refused: {condition}"), &ixs, &signers, expect, condition)
    }
    fn graduation_code(&mut self, world: &World, name: &str, g: &Graduation, code: u32, condition: &str) -> &mut Row {
        self.graduation(world, name, g, Expect::Code("Curve", code), condition)
    }
    fn graduates(&mut self, world: &mut World, name: &str, proves: &str, g: &Graduation) -> &mut Row {
        let expected = world.graduated_state(g);
        let opener = opener();
        let mut signers: Vec<&Keypair> = g.extra_signers.iter().collect();
        signers.push(&opener);
        let ixs = g.ixs();
        let row = self.case(world, name, proves, &ixs, &signers, Expect::Ok, "");
        if row.out.accepted { row.wrote(world, &expected, &[opener.pubkey()]); }
        row
    }
}
