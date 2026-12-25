// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The mark of an emptied market, how a pool gets there and the coin's next curve and market.

/// The market record.
mod rec { pub const RESOLVED: usize = 9; pub const EMPTIED: usize = 12; pub const RELEASE: usize = 48; }
const RECOMMENDED: usize = 112;
const HOLDERS: [&str; 3] = ["alice", "bob", "carol"];

fn next_site() -> Site { Site::new("mint A", 1) }

/// An instruction as `client/reopen-vectors.mjs` writes it.
fn built(value: &serde_json::Value) -> Instruction {
    let text = value["data"].as_str().unwrap();
    let data = (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect();
    let accounts = value["keys"].as_array().unwrap().iter().map(|k| AccountMeta {
        pubkey: k[0].as_str().unwrap().parse().unwrap(), is_signer: k[1].as_bool().unwrap(), is_writable: k[2].as_bool().unwrap(),
    }).collect();
    Instruction { program_id: value["program"].as_str().unwrap().parse().unwrap(), accounts, data }
}
fn ix_recommend_pool(world: &World, p: &Pool) -> Instruction {
    let s = &p.site;
    Instruction { program_id: register(), data: vec![11], accounts: vec![rs(operator().pubkey()), r(config_key()), w(slot_key(s.mint)), r(s.record().0), r(verifier()), r(world.head()),
        r(p.market), r(p.portfolio), r(p.matcher), r(p.adapter), r(p.price()), r(p.reference()), r(p.key)] }
}

impl World {
    /// MarkEmptied: [mint slot, market record, Verifier, release, market, pool, share mint], without a signer.
    fn ix_mark_emptied(&self, p: &Pool) -> Instruction {
        let record = p.site.record().0;
        let release = key_at(&self.data(record), rec::RELEASE);
        Instruction { program_id: register(), data: vec![13], accounts: vec![
            w(slot_key(p.site.mint)), w(record), r(verifier()), r(release), r(p.market), r(p.key), r(self.share_mint(p)),
        ] }
    }
    fn mark_of(&self, p: &Pool) -> u8 { self.data(p.site.record().0)[rec::EMPTIED] }
    fn recommended(&self, mint: Address) -> Address { key_at(&self.data(slot_key(mint)), RECOMMENDED) }

    /// `user` redeems all but `keep` of their shares; a part that cannot be paid now is locked in lot 7 when `lock`.
    fn leaves(&mut self, p: &Pool, user: &'static str, keep: u64, lock: bool) {
        let held = self.held(p, user);
        let q = Redemption { nonce: 9, flags: if lock { ACCEPT_ZERO } else { ACCEPT_ZERO | NO_LOCK }, ..redemption(user, held - keep) };
        let request = self.requests_redemption(p, &q);
        self.priced_round(p);
        self.executes(p, request);
    }
    fn everyone_leaves(&mut self, p: &Pool) {
        for user in HOLDERS { self.leaves(p, user, 0, false); }
        assert_eq!(self.total(p), 0);
    }
    /// The opening of `site`, paid and sent by `payer`.
    fn ix_open_by(&self, site: &Site, payer: &Keypair) -> Instruction {
        let mut ix = ix_open(self, site);
        ix.accounts[0] = ws(payer.pubkey());
        ix
    }
    /// The open curve of `site` fills and graduates under reservation `number`. The coin's reference and price account
    /// are those of its first market.
    fn fills_and_graduates(&mut self, site: Site, number: u64) -> Pool {
        self.run(|w| step_buy(w, &site, "alice", 10_000_000));
        self.pass(61);
        self.round_at(&site, 5_000_000, DEPTH);
        self.publish(&site);
        self.complete(&site);
        let reserve = self.ix_reserve(&site, number);
        self.must(&[reserve], &[]);
        self.pass(1);
        let g = self.graduation_of(site, number);
        self.must(&g.ixs(), &[]);
        g.pool
    }
    /// Trade (11) between two traders, both of whom sign; the price is the mark.
    fn bilateral(&mut self, p: &Pool, buyer: &str, seller: &str, reduces: bool, quantity: u64) {
        for user in [buyer, seller] { self.refresh(p, portfolio_of(user)); }
        let data = [&[11, u8::from(reduces), u8::from(reduces)][..], &quantity.to_le_bytes(), &0u64.to_le_bytes()].concat();
        let ix = core_ix(data, vec![r(dex()), w(portfolio_of(buyer)), w(portfolio_of(seller)), rs(at(buyer)), rs(at(seller)), w(p.market)]);
        self.must(&[compute_limit(1_400_000), ix], &[&wallet(buyer), &wallet(seller)]);
    }
    /// The trader takes all free collateral out of Core.
    fn withdraws(&mut self, user: &str) -> u64 {
        let amount = self.capital_of(user);
        let data = [&[7][..], &amount.to_le_bytes()].concat();
        let ix = core_ix(data, vec![r(dex()), w(portfolio_of(user)), rs(at(user)), w(quote_of(user)), r(quote()), w(vault()), r(TOKEN)]);
        let before = self.tokens(quote_of(user));
        self.must(&[ix], &[&wallet(user)]);
        assert_eq!(self.tokens(quote_of(user)) - before, amount);
        amount
    }
    fn capital_of(&self, user: &str) -> u64 { self.u(portfolio_of(user), pfl::CAPITAL) }
}
