// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Expected states of the Curve, written from README.md with 128-bit
// arithmetic. Cases compare whole accounts with these.

const BPS: u128 = 10_000;
const BUFFER_BPS: u128 = 80;

/// Field offsets of the curve record.
#[rustfmt::skip]
mod crv {
    pub const PHASE: usize = 8; pub const BUMP: usize = 9; pub const REOPENED: usize = 10; pub const OVERTAKEN: usize = 11; pub const EPOCH: usize = 12; pub const NONCE: usize = 14;
    pub const MINT: usize = 16; pub const SHARES: usize = 48; pub const ESCROW: usize = 80; pub const FEE_ESCROW: usize = 112; pub const PAYER: usize = 144;
    pub const TARGET: usize = 176; pub const VQ: usize = 184; pub const VS: usize = 192; pub const RESERVE: usize = 200; pub const FEE_BPS: usize = 208;
    pub const TRADING_FEE: usize = 216; pub const OPENED: usize = 224; pub const FROZEN: usize = 232; pub const GRADUATED: usize = 240;
    pub const FEE_ACCRUED: usize = 248; pub const OWNERLESS_ACCRUED: usize = 256; pub const BUFFER: usize = 264; pub const OWNERLESS_HELD: usize = 272;
    pub const PAID_FEES: usize = 280; pub const PAID_OWNERLESS: usize = 288; pub const PAID_DONATIONS: usize = 296; pub const BUFFER_PAID: usize = 304;
    pub const RECEIVER: usize = 312; pub const POOL: usize = 344; pub const RELEASE: usize = 376; pub const EVIDENCE: usize = 408; pub const PRE_STATE: usize = 440;
    pub const VAULT_BEFORE: usize = 472; pub const SUPPLY: usize = 480; pub const ESCROW_AFTER: usize = 488; pub const HEAD: usize = 496;
    pub const MARKET: usize = 504; pub const BUFFER_RECEIVER: usize = 544; pub const OFFER: usize = 576; pub const POT: usize = 608;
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

struct Purchase { net: u64, fee: u64, minted: u64 }
struct Sale { out: u64, fee: u64 }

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
    fn nonce(&self) -> u16 { u16::from_le_bytes([self.0[crv::NONCE], self.0[crv::NONCE + 1]]) }
    fn buffer_due(&self) -> u64 { (self.w(crv::TARGET) * BUFFER_BPS / BPS) as u64 }

    fn opened(site: &Site, payer: Address, now: i64) -> Self {
        let mut c = Self(vec![0; 648]);
        put(&mut c.0, 0, b"PUCURVE8");
        c.0[crv::BUMP] = site.bump;
        put(&mut c.0, crv::EPOCH, &site.epoch.to_le_bytes());
        for (at, k) in [(crv::MINT, site.mint), (crv::SHARES, site.shares(0)), (crv::ESCROW, site.escrow()), (crv::FEE_ESCROW, site.fee_escrow()), (crv::PAYER, payer), (crv::OFFER, site.offer)] {
            put(&mut c.0, at, k.as_ref());
        }
        for (at, v) in [(crv::TARGET, site.terms.target), (crv::FEE_BPS, site.terms.curve_fee.into()), (crv::TRADING_FEE, site.terms.trading_fee.into()), (crv::OPENED, now as u64)] {
            c.set(at, v);
        }
        c.restart();
        c
    }
    fn restart(&mut self) {
        let target = self.u(crv::TARGET);
        self.set(crv::VQ, 19 * target);
        self.set(crv::VS, 4_000 * target);
        self.set(crv::RESERVE, 0);
        self.set(crv::FROZEN, 0);
        (self.0[crv::PHASE], self.0[crv::REOPENED]) = (OPEN, 0);
        self.bind((ZERO, 0));
    }
    fn bind(&mut self, (release, version): (Address, u64)) {
        put(&mut self.0, crv::RELEASE, release.as_ref());
        self.set(crv::HEAD, version);
    }

    /// Section 7.2, or the code of the refusal.
    fn purchase(&self, spend: u64) -> Result<Purchase, u32> {
        let room = self.u(crv::TARGET).saturating_sub(self.u(crv::RESERVE));
        if self.phase() != OPEN || room == 0 { return Err(1172); }
        let net = u128::from(room).min(u128::from(spend) * BPS / (BPS + self.w(crv::FEE_BPS)));
        if net == 0 { return Err(1173); }
        let minted = net * self.w(crv::VS) / (self.w(crv::VQ) + net);
        Ok(Purchase { net: net as u64, fee: (net * self.w(crv::FEE_BPS)).div_ceil(BPS) as u64, minted: minted as u64 })
    }
    fn bought(&mut self, p: &Purchase, now: i64) {
        self.fee(p.fee);
        self.add(crv::RESERVE, p.net);
        self.add(crv::VQ, p.net);
        self.sub(crv::VS, p.minted);
        if self.u(crv::RESERVE) == self.u(crv::TARGET) && self.0[crv::REOPENED] == 0 {
            self.0[crv::PHASE] = FROZEN;
            self.set(crv::FROZEN, now as u64);
        }
    }
    /// Section 7.3: `supply` is the share supply before the sale.
    fn sale(&self, shares: u64, supply: u64, accept_zero: bool) -> Result<Sale, u32> {
        if self.phase() != OPEN { return Err(1176); }
        if shares == 0 || shares > supply { return Err(1177); }
        let s = u128::from(shares);
        let out = if shares == supply { self.w(crv::RESERVE) } else { s * self.w(crv::VQ) / (self.w(crv::VS) + s) };
        let fee = if out == 0 { 0 } else { (out * self.w(crv::FEE_BPS)).div_ceil(BPS).min(out - 1) };
        if out == fee && !accept_zero { return Err(1179); }
        if out > self.w(crv::RESERVE) { return Err(1189); }
        Ok(Sale { out: out as u64, fee: fee as u64 })
    }
    /// `supply` is the share supply before the sale. The last sale restores the opening state.
    fn sold(&mut self, shares: u64, supply: u64, s: &Sale) {
        self.fee(s.fee);
        self.sub(crv::RESERVE, s.out);
        self.sub(crv::VQ, s.out);
        self.add(crv::VS, shares);
        if shares == supply { self.restart(); }
    }
    fn fee(&mut self, fee: u64) {
        self.count(crv::FEE_ACCRUED, fee);
        self.add(crv::BUFFER, fee);
    }

    /// The ledger rules for the given escrow balances. All fee income stands in the buffer; the counters of the money
    /// rules that follow are zero.
    fn violations(&self, escrow: u64, fee_escrow: u64) -> Vec<&'static str> {
        let w = |at| self.w(at);
        let wraps = |total: u128| total % (1 << 64);
        let rules = [
            (w(crv::FEE_ACCRUED) == wraps(w(crv::BUFFER) + w(crv::PAID_FEES) + w(crv::BUFFER_PAID)), "feeAccrued"),
            (w(crv::OWNERLESS_ACCRUED) == wraps(w(crv::OWNERLESS_HELD) + w(crv::PAID_OWNERLESS)), "ownerlessAccrued"),
            (u128::from(fee_escrow) >= w(crv::BUFFER) + w(crv::OWNERLESS_HELD), "fee escrow backing"),
            (u128::from(escrow) >= w(crv::RESERVE), "reserve backing"),
            (self.phase() != GRADUATED || w(crv::RESERVE) == 0, "graduated reserve"),
            ([crv::POT, crv::POOL_PART, crv::PROTOCOL, crv::CARRY].iter().all(|at| self.u(*at) == 0), "unused counters"),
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
