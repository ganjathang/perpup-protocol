// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Expected states of the Curve, written from README.md with 128-bit
// arithmetic. Cases compare whole accounts with these.

const BPS: u128 = 10_000;
const BUFFER_BPS: u128 = 80;

/// Field offsets of the curve record.
#[rustfmt::skip]
mod crv {
    pub const PHASE: usize = 8; pub const BUMP: usize = 9; pub const REOPENED: usize = 10; pub const OVERTAKEN: usize = 11; pub const EPOCH: usize = 12;
    pub const KIND: usize = 14;
    pub const MINT: usize = 16; pub const SHARES: usize = 48; pub const ESCROW: usize = 80; pub const FEE_ESCROW: usize = 112; pub const PAYER: usize = 144;
    pub const TARGET: usize = 176; pub const VQ: usize = 184; pub const VS: usize = 192; pub const RESERVE: usize = 200; pub const FEE_BPS: usize = 208;
    pub const TRADING_FEE: usize = 216; pub const OPENED: usize = 224; pub const FROZEN: usize = 232; pub const GRADUATED: usize = 240;
    pub const FEE_ACCRUED: usize = 248; pub const OWNERLESS_ACCRUED: usize = 256; pub const BUFFER: usize = 264; pub const OWNERLESS_HELD: usize = 272;
    pub const PAID_FEES: usize = 280; pub const PAID_OWNERLESS: usize = 288; pub const PAID_DONATIONS: usize = 296; pub const BUFFER_PAID: usize = 304;
    pub const RECEIVER: usize = 312; pub const POOL: usize = 344; pub const RELEASE: usize = 376; pub const EVIDENCE: usize = 408; pub const PRE_STATE: usize = 440;
    pub const VAULT_BEFORE: usize = 472; pub const SUPPLY: usize = 480; pub const ESCROW_AFTER: usize = 488; pub const HEAD: usize = 496;
    pub const MARKET: usize = 504; pub const BUFFER_RECEIVER: usize = 544; pub const LEVERAGE: usize = 648; pub const PRICE_ACCOUNT: usize = 656; pub const OFFER: usize = 576; pub const POT: usize = 608;
    pub const POOL_PART: usize = 616; pub const PROTOCOL: usize = 624; pub const CARRY: usize = 632; pub const CAPITAL_PAID: usize = 640;
}
/// Field offsets of ReleaseV1 (section 5.1).
mod rel {
    pub const SEQUENCE: usize = 8;
    pub const HANDOVER_IFACE: usize = 16;
    pub const VERIFIER_IFACE: usize = 18;
    pub const QUOTE_MINT: usize = 160;
}
const OPEN: u8 = 0;
const FROZEN: u8 = 1;
const GRADUATED: u8 = 2;
const HANDOVER: u8 = 3;

struct Purchase { net: u64, fee: u64, entry: u64, minted: u64 }
impl Purchase {
    fn total(&self) -> u64 { self.net + self.fee + self.entry }
}
/// `out` leaves the reserve; of it the fee goes to the fee escrow, which pays the seller `part` of the pot.
struct Sale { out: u64, fee: u64, part: u64 }
impl Sale {
    fn total(&self) -> u64 { self.out - self.fee + self.part }
}

#[derive(Clone, Debug, PartialEq)]
struct CurveV1(Vec<u8>);

impl CurveV1 {
    fn u(&self, at: usize) -> u64 { u64_at(&self.0, at) }
    fn w(&self, at: usize) -> u128 { u128::from(self.u(at)) }
    fn set(&mut self, at: usize, v: u64) { put(&mut self.0, at, &v.to_le_bytes()); }
    fn add(&mut self, at: usize, v: u64) { self.set(at, self.u(at) + v); }
    /// A lifetime counter, modulo 2^64.
    fn count(&mut self, at: usize, v: u64) { self.set(at, self.u(at).wrapping_add(v)); }
    fn sub(&mut self, at: usize, v: u64) { self.set(at, self.u(at) - v); }
    fn key(&self, at: usize) -> Address { key_at(&self.0, at) }
    fn phase(&self) -> u8 { self.0[crv::PHASE] }

    fn opened(site: &Site, payer: Address, now: i64) -> Self {
        let mut c = Self(vec![0; 688]);
        put(&mut c.0, 0, b"PUCURVE9");
        put(&mut c.0, crv::PRICE_ACCOUNT, price_key(site.mint, 1).as_ref());
        c.0[crv::BUMP] = site.bump;
        put(&mut c.0, crv::EPOCH, &site.epoch.to_le_bytes());
        c.0[crv::KIND] = site.terms.kind;
        for (at, k) in [(crv::MINT, site.mint), (crv::SHARES, site.shares(0)), (crv::ESCROW, site.escrow()), (crv::FEE_ESCROW, site.fee_escrow()), (crv::PAYER, payer), (crv::OFFER, site.offer)] {
            put(&mut c.0, at, k.as_ref());
        }
        for (at, v) in [(crv::TARGET, site.terms.target), (crv::FEE_BPS, site.terms.curve_fee.into()), (crv::TRADING_FEE, site.terms.trading_fee.into()), (crv::LEVERAGE, site.terms.leverage.into()), (crv::OPENED, now as u64)] {
            c.set(at, v);
        }
        c.restart();
        c
    }
    fn restart(&mut self) {
        let target = self.u(crv::TARGET);
        self.set(crv::VQ, 9 * target);
        self.set(crv::VS, 2_000 * target);
        self.set(crv::RESERVE, 0);
        self.set(crv::FROZEN, 0);
        (self.0[crv::PHASE], self.0[crv::REOPENED]) = (OPEN, 0);
        self.bind((ZERO, 0));
    }
    fn bind(&mut self, (release, version): (Address, u64)) {
        put(&mut self.0, crv::RELEASE, release.as_ref());
        self.set(crv::HEAD, version);
    }

    /// A fair launch sells every share at one price: two hundred for an atom.
    fn fair(&self) -> bool { self.0[crv::KIND] == 1 }

    /// The shares that the curve gave out and did not take back.
    fn issued(&self) -> u128 { 2_000 * self.w(crv::TARGET) - self.w(crv::VS) }
    /// A fifth of the opening price for every issued share; nothing in a fair launch.
    fn pot_cap(&self) -> u64 { if self.fair() { 0 } else { (self.issued() * 9 * 2_000 / (2_000 * BPS)) as u64 } }
    /// A fifth to the protocol, with the remainder carried, and the rest to the pot.
    fn share_fee(&mut self, amount: u64) {
        let sum = self.u(crv::CARRY) + amount;
        self.set(crv::CARRY, sum % 5);
        self.add(crv::PROTOCOL, sum / 5);
        self.add(crv::POT, amount - sum / 5);
    }
    fn cap_pot(&mut self) {
        let excess = self.u(crv::POT).saturating_sub(self.pot_cap());
        self.sub(crv::POT, excess);
        self.add(crv::POOL_PART, excess);
    }
    fn ownerless(&mut self, amount: u64) {
        self.count(crv::OWNERLESS_ACCRUED, amount);
        self.add(crv::OWNERLESS_HELD, amount);
    }
    /// The opening price path again. An overtaken curve never sells again, so nobody owns what waited there.
    fn emptied(&mut self) {
        self.restart();
        self.cap_pot();
        if self.0[crv::OVERTAKEN] == 0 { return; }
        self.ownerless(self.u(crv::BUFFER) + self.u(crv::POOL_PART));
        self.set(crv::BUFFER, 0);
        self.set(crv::POOL_PART, 0);
    }
    /// What the fee escrow holds for holders and pool, and what a sweep pays out of it.
    fn fees_kept(&self) -> u64 { self.u(crv::BUFFER) + self.u(crv::POT) + self.u(crv::POOL_PART) }
    fn fees_due(&self) -> u64 { self.u(crv::PROTOCOL) + self.u(crv::OWNERLESS_HELD) }

    /// A purchase of `net`, cut to what the curve still takes, or the code of the refusal. `supply` is the share supply.
    fn purchase(&self, net: u64, supply: u64) -> Result<Purchase, u32> {
        let room = self.u(crv::TARGET).saturating_sub(self.u(crv::RESERVE));
        if self.phase() != OPEN || room == 0 { return Err(1172); }
        if supply == 0 && self.0[crv::OVERTAKEN] == 1 { return Err(1198); }
        if supply == 0 && self.u(crv::RESERVE) > 0 { return Err(1171); }
        let net = u128::from(room.min(net));
        if net == 0 { return Err(1173); }
        let minted = if self.fair() { net * 200 } else { net * self.w(crv::VS) / (self.w(crv::VQ) + net) };
        if minted == 0 { return Err(1174); }
        let entry = if self.issued() == 0 { 0 } else { (self.w(crv::POT) * minted).div_ceil(self.issued()) };
        Ok(Purchase { net: net as u64, fee: (net * self.w(crv::FEE_BPS)).div_ceil(BPS) as u64, entry: entry as u64, minted: minted as u64 })
    }
    fn bought(&mut self, p: &Purchase, now: i64) {
        self.add(crv::RESERVE, p.net);
        self.add(crv::VQ, p.net);
        self.sub(crv::VS, p.minted);
        self.count(crv::FEE_ACCRUED, p.fee);
        self.add(crv::POT, p.entry);
        // The buffer first, up to 80 basis points of the reserve.
        let need = ((self.w(crv::RESERVE) * BUFFER_BPS / BPS) as u64).saturating_sub(self.u(crv::BUFFER));
        self.add(crv::BUFFER, p.fee.min(need));
        self.share_fee(p.fee - p.fee.min(need));
        self.cap_pot();
        if self.u(crv::RESERVE) == self.u(crv::TARGET) && self.0[crv::REOPENED] == 0 {
            self.0[crv::PHASE] = FROZEN;
            self.set(crv::FROZEN, now as u64);
        }
    }
    /// `supply` is the share supply before the sale.
    fn sale(&self, shares: u64, supply: u64, accept_zero: bool) -> Result<Sale, u32> {
        if self.phase() != OPEN { return Err(1176); }
        if shares == 0 || shares > supply { return Err(1177); }
        let s = u128::from(shares);
        let out = if shares == supply { self.w(crv::RESERVE) } else if self.fair() { s / 200 } else { s * self.w(crv::VQ) / (self.w(crv::VS) + s) };
        let fee = if out == 0 { 0 } else { (out * self.w(crv::FEE_BPS)).div_ceil(BPS).min(out - 1) };
        // The seller's own fee is in the pot already.
        let mut with_fee = self.clone();
        with_fee.share_fee(fee as u64);
        let pot = with_fee.w(crv::POT);
        let part = if self.fair() { 0 } else if shares == supply { pot } else { pot * s / self.issued() };
        if out == fee && part == 0 && !accept_zero { return Err(1179); }
        if out > self.w(crv::RESERVE) { return Err(1189); }
        Ok(Sale { out: out as u64, fee: fee as u64, part: part as u64 })
    }
    /// `supply` is the share supply before the sale. The last sale restores the opening state.
    fn sold(&mut self, shares: u64, supply: u64, s: &Sale) {
        self.count(crv::FEE_ACCRUED, s.fee);
        self.share_fee(s.fee);
        self.sub(crv::POT, s.part);
        self.sub(crv::RESERVE, s.out);
        self.sub(crv::VQ, s.out);
        self.add(crv::VS, shares);
        if shares == supply { self.emptied(); } else { self.cap_pot(); }
    }

    /// What a handover pays to the two receivers: with the reserve goes what holders and pool have in the fees, as far as
    /// the capital does not exceed the supply; the buffer gets the rest.
    fn pays_out(&self, supply: u64) -> (u64, u64) {
        let fees = self.u(crv::POT) + self.u(crv::POOL_PART);
        let most = if self.fair() { (self.w(crv::TARGET) * self.w(crv::FEE_BPS) / BPS) as u64 } else { fees };
        let extra = fees.min(most).min(supply - self.u(crv::TARGET));
        (self.u(crv::RESERVE) + extra, self.fees_kept() - extra)
    }

    /// The ledger rules for the given escrow balances.
    fn violations(&self, escrow: u64, fee_escrow: u64) -> Vec<&'static str> {
        let w = |at| self.w(at);
        let rules = [
            (w(crv::OWNERLESS_ACCRUED) == (w(crv::OWNERLESS_HELD) + w(crv::PAID_OWNERLESS)) % (1 << 64), "ownerlessAccrued"),
            (u128::from(fee_escrow) >= w(crv::BUFFER) + w(crv::POT) + w(crv::POOL_PART) + w(crv::PROTOCOL) + w(crv::OWNERLESS_HELD), "fee escrow backing"),
            (u128::from(escrow) >= w(crv::RESERVE), "reserve backing"),
            (w(crv::BUFFER) <= w(crv::TARGET) * BUFFER_BPS / BPS, "buffer"),
            (self.phase() == GRADUATED || self.u(crv::POT) <= self.pot_cap(), "pot"),
            (self.u(crv::CARRY) < 5, "carry"),
            (self.phase() != GRADUATED || (w(crv::RESERVE) == 0 && self.fees_kept() == 0), "graduated reserve and fees"),
            (self.phase() != HANDOVER, "handover outside its transaction"),
        ];
        rules.into_iter().filter(|(ok, _)| !ok).map(|(_, name)| name).collect()
    }
}

/// A new classic mint with six decimals and no freeze authority.
fn mint_bytes(authority: Address, supply: u64) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[0] = 1;
    put(&mut d, 4, authority.as_ref());
    put(&mut d, 36, &supply.to_le_bytes());
    (d[44], d[45]) = (6, 1);
    d
}
/// An initialised classic token account without delegate or close authority.
fn token_bytes(mint: Address, owner: Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    put(&mut d, 0, mint.as_ref());
    put(&mut d, 32, owner.as_ref());
    put(&mut d, 64, &amount.to_le_bytes());
    d[108] = 1;
    d
}
