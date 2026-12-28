// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The two instructions and the graduation transaction, built as a client builds them.

/// Addresses of a pool and of the reservation `number`, with their canonical bumps.
#[derive(Clone, Copy)]
struct Pool {
    site: Site, number: u64, unit: i8, key: Address, reserve_receiver: Address, market: Address, adapter: Address, oracle: Address, reward: Address,
    portfolio: Address, matcher: Address, deposit_escrow: Address, share_escrow: Address, release_escrow: Address, fee_escrow: Address, bumps: [u8; 12],
}
impl Pool {
    fn new(site: Site, number: u64) -> Self {
        let (key, bump) = site.pool_under(wrapper());
        let own = |tag: &[u8; 4]| pda(wrapper(), &[tag, key.as_ref()]);
        let numbered = |tag: &[u8; 4]| pda(wrapper(), &[tag, key.as_ref(), &number.to_le_bytes()]);
        let (matcher, matcher_bump) = pda(wrapper(), &[b"mctx", key.as_ref(), &0u32.to_le_bytes()]);
        let (market, adapter) = (numbered(b"mrkt"), numbered(b"adpt"));
        let [reserve, reward, portfolio, deposit, share, release, fee] = [b"escr", b"rwrd", b"pfl_", b"desc", b"sesc", b"resc", b"fesc"].map(own);
        let (oracle, oracle_bump) = pda(adapter_program(), &[b"orac", adapter.0.as_ref()]);
        Self {
            site, number, unit: 1, key, reserve_receiver: reserve.0, market: market.0, adapter: adapter.0, oracle, reward: reward.0, portfolio: portfolio.0, matcher,
            deposit_escrow: deposit.0, share_escrow: share.0, release_escrow: release.0, fee_escrow: fee.0,
            bumps: [bump, reserve.1, market.1, adapter.1, oracle_bump, reward.1, portfolio.1, matcher_bump, deposit.1, share.1, release.1, fee.1],
        }
    }
}

#[derive(Clone)]
struct Graduation { pool: Pool, publish: bool, graduate: Instruction, finalize: Instruction }

impl World {
    fn ix_reserve(&self, site: &Site, number: u64) -> Instruction {
        let p = Pool::new(*site, number);
        let (base, per_byte) = self.rent_terms();
        let mut data = vec![24u8];
        for v in [number, base, per_byte] { data.extend(v.to_le_bytes()); }
        let release = self.destination(site).0;
        Instruction { program_id: wrapper(), data, accounts: vec![
            ws(keeper().pubkey()), w(p.market), w(dex()), r(quote()), r(p.oracle), r(site.key), r(release), r(price_key(site.mint, 1)), r(core()), r(SYSTEM),
        ] }
    }
    fn graduation(&self) -> Graduation { self.graduation_of(site_a(), 7) }
    fn graduation_of(&self, site: Site, number: u64) -> Graduation {
        let p = Pool::new(site, number);
        let (price, reference, shares) = (price_key(site.mint, p.unit), ref_key(site.mint), self.curve(&site).key(crv::SHARES));
        let (base, per_byte) = self.rent_terms();
        let (release, version) = self.destination(&site);
        let mut data = vec![6u8];
        for v in [version, base, per_byte, number] { data.extend(v.to_le_bytes()); }
        data.extend(p.bumps);
        let graduate = Instruction { program_id: wrapper(), data, accounts: vec![
            ws(keeper().pubkey()), w(p.key), r(SYSTEM), r(TOKEN), r(core()), r(adapter_program()), r(matcher_program()), r(quote()), w(p.reserve_receiver), w(shares),
            r(dex()), w(vault()), w(p.market), r(p.oracle), w(p.adapter), w(p.portfolio), w(p.matcher), w(p.release_escrow), r(price), w(p.fee_escrow), r(config_key()),
            w(p.deposit_escrow), w(p.share_escrow), r(curve_program()), w(site.key), w(site.escrow()), w(site.fee_escrow()), r(release), r(INSTRUCTIONS), r(reference),
        ] };
        let mut data = vec![31u8];
        for v in [self.rent(320), u64::from(p.unit as u8)] { data.extend(v.to_le_bytes()); }
        data.push(10);
        data.extend(&p.bumps[2..]);
        let finalize = curve_ix(data, vec![
            w(site.key), r(config_key()), r(release), r(price), r(shares), r(site.escrow()), r(vault()), r(p.reserve_receiver), r(INSTRUCTIONS), r(verifier()), r(register()),
            w(slot_key(site.offer)), w(site.record().0), ws(keeper().pubkey()), r(SYSTEM), r(p.key), r(dex()),
            r(p.market), r(p.portfolio), r(p.matcher), r(p.adapter), r(reference), r(p.deposit_escrow), r(p.share_escrow), r(p.release_escrow), r(p.fee_escrow),
        ]);
        Graduation { pool: p, publish: true, graduate, finalize }
    }
}

fn compute_price(micro_lamports: u64) -> Instruction {
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[3][..], &micro_lamports.to_le_bytes()].concat() }
}

impl Graduation {
    fn ixs(&self) -> Vec<Instruction> {
        let publish = ix_publish(self.pool.site.mint, self.pool.unit);
        [compute_limit(1_400_000), compute_price(1_000)].into_iter().chain(self.publish.then_some(publish)).chain([self.graduate.clone(), self.finalize.clone()]).collect()
    }
}
