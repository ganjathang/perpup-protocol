// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every byte of the accounts a graduation creates, and of the DEX, written from sections 5.4 and 12
// and from the layouts of the pinned Core, Adapter and Matcher. Numbers are literals: neither the
// policy module nor a program's constants are used.

/// What a graduation is computed from.
#[derive(Clone, Copy)]
struct Terms { price: u64, depth: u64, reserve: u64, buffer: u64, slot: u64, market_id: u64 }

struct Capacity { risk_base: u64, inventory: u64, fill: u64, max_oi: u64 }

impl Terms {
    /// Section 12.2.
    fn capacity(&self) -> Capacity {
        let (depth, price) = (u128::from(self.depth), u128::from(self.price));
        let depth_risk = depth * 15 / 100;
        let base = depth_risk.min(u128::from(self.reserve));
        let lots = |quote: u128| (quote * 1_000_000 / price) as u64;
        let notional = (depth_risk * 4 / 45).min(100_000_000_000_000);
        Capacity { risk_base: base as u64, inventory: lots(base / 15), fill: lots(base / 90), max_oi: lots(notional).min(10_000_000_000_000) }
    }
}

fn words(d: &mut [u8], fields: &[(usize, u64)]) {
    for (at, v) in fields { put(d, *at, &v.to_le_bytes()); }
}
fn keys(d: &mut [u8], fields: &[(usize, Address)]) {
    for (at, k) in fields { put(d, *at, k.as_ref()); }
}

impl Pool {
    fn pool_bytes(&self, world: &World, t: &Terms) -> Vec<u8> {
        let mut d = vec![0; 640];
        put(&mut d, 0, b"PUPOOL02");
        (d[8], d[9], d[10]) = (self.bumps[0], self.bumps[5], self.unit as u8);
        put(&mut d, 12, &self.site.epoch.to_le_bytes());
        let shares = world.curve(&self.site).key(crv::SHARES);
        keys(&mut d, &[(16, self.site.mint), (48, self.site.key), (80, shares), (112, self.market), (144, self.portfolio), (176, self.matcher), (208, self.adapter),
            (240, price_key(self.site.mint, self.unit)), (272, ref_key(self.site.mint)), (304, self.fee_escrow), (336, self.release_escrow), (368, self.deposit_escrow),
            (400, self.share_escrow), (432, world.destination(&self.site).0)]);
        words(&mut d, &[(464, t.market_id), (472, t.price), (480, t.depth), (488, t.buffer), (528, t.capacity().risk_base), (600, t.slot)]);
        d
    }
    fn market_bytes(&self, t: &Terms) -> Vec<u8> {
        let mut d = vec![0; 464];
        put(&mut d, 0, b"MKTP");
        keys(&mut d, &[(16, dex()), (48, self.oracle), (312, self.reward)]);
        words(&mut d, &[(8, t.market_id), (80, t.price), (88, t.slot), (112, WIND_DOWN_AFTER_SLOTS), (128, 3_334), (136, 1_667), (144, 50), (152, 10), (160, 75), (168, t.capacity().max_oi),
            (240, 1_000_000_000), (248, 1_000_000_000), (256, 1 << 62), (264, 1 << 62), (296, 10_000), (352, 1 << 62), (400, t.buffer)]);
        d
    }
    fn portfolio_bytes(&self, t: &Terms) -> Vec<u8> {
        let mut d = vec![0; 976];
        put(&mut d, 0, b"PFLO");
        keys(&mut d, &[(24, dex()), (56, self.key), (112, self.matcher)]);
        words(&mut d, &[(88, t.reserve)]);
        d
    }
    fn matcher_bytes(&self, t: &Terms) -> Vec<u8> {
        let mut d = vec![0; 1_856];
        put(&mut d, 0, b"MRET");
        d[169] = 1;
        put(&mut d, 172, &50u16.to_le_bytes());
        put(&mut d, 266, &10_000u16.to_le_bytes());
        put(&mut d, 268, &(FADE_SLOTS as u16).to_le_bytes());
        put(&mut d, 384, &[1, 1, 0, 0]);
        put(&mut d, 388, &10u16.to_le_bytes());
        put(&mut d, 390, &3_334u16.to_le_bytes());
        put(&mut d, 540, &1_000_000u32.to_le_bytes());
        keys(&mut d, &[(80, self.portfolio), (112, dex()), (272, core()), (424, price_key(self.site.mint, self.unit)), (456, feed()), (488, self.site.mint)]);
        let c = t.capacity();
        words(&mut d, &[(144, 15), (152, 3), (160, 18), (176, t.market_id), (240, 10), (248, 20_000), (256, 15_000), (304, EXIT_COOLDOWN_SLOTS), (312, t.slot), (368, t.slot), (376, t.reserve),
            (392, c.inventory), (400, c.fill), (408, 60), (416, 500), (520, t.price), (560, 10_000)]);
        d
    }
    fn adapter_bytes(&self) -> Vec<u8> {
        let mut d = vec![0; 312];
        put(&mut d, 0, b"OADP");
        (d[4], d[5], d[7]) = (self.bumps[4], 1, 2);
        keys(&mut d, &[(8, core()), (40, self.market), (72, price_key(self.site.mint, self.unit)), (128, feed()), (160, self.site.mint)]);
        words(&mut d, &[(104, 60), (112, 500)]);
        d
    }
}

type Expected = Vec<(Address, Vec<u8>, &'static str)>;

impl World {
    /// Every byte of every account a graduation writes, computed from the state before it. `price`
    /// and `depth` are those the evidence shows in the pool's unit.
    fn after_graduation(&self, g: &Graduation, price: u64, depth: u64) -> Expected {
        let (p, s, before) = (&g.pool, &g.pool.site, self.curve(&g.pool.site));
        let (mut dex_bytes, (slot, now)) = (self.data(dex()), self.now());
        let (reserve, buffer, shares) = (before.u(crv::RESERVE), before.buffer_due(), before.key(crv::SHARES));
        let t = Terms { price, depth, reserve, buffer, slot, market_id: u64_at(&dex_bytes, 72) };
        let dex_hash = sha(&[&dex_bytes]);
        for (at, by) in [(72, 1), (88, reserve + buffer), (96, reserve), (128, buffer)] {
            let v = u64_at(&dex_bytes, at) + by;
            put(&mut dex_bytes, at, &v.to_le_bytes());
        }
        // The price account belongs to the FEED: expected is what Publish alone leaves there.
        let evidence = price_key(s.mint, p.unit);
        let mut published = self.clone();
        if g.publish { published.must(&[ix_publish(s.mint, p.unit)], &[]); }
        let evidence_bytes = published.data(evidence);

        let (release, version) = self.destination(&s);
        let mut c = before.clone();
        c.0[crv::PHASE] = GRADUATED;
        for (at, v) in [(crv::GRADUATED, now as u64), (crv::RESERVE, 0), (crv::BUFFER_PAID, buffer), (crv::VAULT_BEFORE, self.tokens(vault())), (crv::SUPPLY, self.supply(shares)),
                        (crv::ESCROW_AFTER, self.tokens(s.escrow()) - reserve)] {
            c.set(at, v);
        }
        c.sub(crv::FEE_HELD, buffer);
        for (at, k) in [(crv::RECEIVER, p.reserve_receiver), (crv::BUFFER_RECEIVER, p.fee_escrow), (crv::POOL, p.key), (crv::MARKET, p.market)] {
            put(&mut c.0, at, k.as_ref());
        }
        put(&mut c.0, crv::EVIDENCE, &sha(&[b"PUGEV002", evidence.as_ref(), &evidence_bytes]));
        put(&mut c.0, crv::PRE_STATE, &dex_hash);

        let mut slot_bytes = self.data(slot_key(s.mint));
        let (record, record_bump) = s.record();
        let committed = u32::from_le_bytes(slot_bytes[12..16].try_into().unwrap()) + 1;
        put(&mut slot_bytes, 12, &committed.to_le_bytes());
        if key_at(&slot_bytes, 48) == s.key {
            put(&mut slot_bytes, 48, ZERO.as_ref());
            put(&mut slot_bytes, 80, record.as_ref());
            put(&mut slot_bytes, 144, &version.to_le_bytes());
        }
        let instance = MarketInstanceV1 {
            bump: record_bump, resolved_slot: None, epoch: s.epoch, mint: s.mint, release, market: p.market, aux: p.portfolio, pool: p.key, share_mint: shares, evidence,
            curve: s.key, release_seq: version, committed_slot: slot, unit_id: u64::from(p.unit as u8),
        };
        vec![
            (p.key, p.pool_bytes(self, &t), "pool"), (p.market, p.market_bytes(&t), "market"), (p.portfolio, p.portfolio_bytes(&t), "portfolio"),
            (p.matcher, p.matcher_bytes(&t), "matcher context"), (p.adapter, p.adapter_bytes(), "adapter state"), (p.reserve_receiver, vec![], "reserve receiver"),
            (p.deposit_escrow, token_bytes(quote(), p.key, 0), "deposit escrow"), (p.share_escrow, token_bytes(shares, p.key, 0), "share escrow"),
            (p.release_escrow, token_bytes(quote(), p.key, 0), "release escrow"), (p.fee_escrow, token_bytes(quote(), p.key, 0), "fee escrow"),
            (dex(), dex_bytes, "DEX"), (vault(), self.with_tokens(vault(), self.tokens(vault()) + reserve + buffer), "vault"),
            (shares, mint_bytes(p.key, self.supply(shares)), "share mint"), (s.key, c.0, "curve"),
            (s.escrow(), self.with_tokens(s.escrow(), self.tokens(s.escrow()) - reserve), "curve's reserve escrow"),
            (s.fee_escrow(), self.with_tokens(s.fee_escrow(), self.tokens(s.fee_escrow()) - buffer), "curve's fee escrow"),
            (slot_key(s.mint), slot_bytes, "mint slot"), (record, instance.bytes(), "market record"), (evidence, evidence_bytes, "price account"),
        ]
    }
}

impl Suite {
    /// A graduation that succeeds, with every byte it leaves behind. Only the payer's lamports are
    /// left to the group WRP-FUNDING.
    fn graduates(&mut self, world: &mut World, name: &str, proves: &str, g: &Graduation, price: u64, depth: u64) -> &mut Row {
        let expected = world.after_graduation(g, price, depth);
        let row = self.case(world, name, proves, &g.ixs(), &[], Expect::Ok, "");
        if row.out.accepted {
            row.wrote(world, &expected, &[keeper().pubkey()]);
            row.check(world.sim.conserves(quote()), "the supply of the quote mint is still what all accounts hold");
        }
        let of = |program: &str| row.out.units.iter().filter(|(p, _)| p == program).map(|(_, cu)| *cu).max().unwrap_or(0);
        let (wrapper, curve) = (of("Wrapper"), of("Curve"));
        row.metric("wrapperComputeUnits", wrapper).metric("curveComputeUnits", curve).metric("triedBumps", g.pool.tried());
        row
    }
    fn graduation(&mut self, world: &World, name: &str, g: &Graduation, expect: Expect, condition: &str) -> &mut Row {
        self.case(&mut world.clone(), name, &format!("A graduation is refused: {condition}"), &g.ixs(), &[], expect, condition)
    }
}
