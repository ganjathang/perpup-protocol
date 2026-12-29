// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a graduation must leave, written with literal numbers: neither the policy module nor a
// program's constants are used.

/// What a graduation is computed from.
#[derive(Clone, Copy)]
struct Terms { price: u64, depth: u64, capital: u64, buffer: u64, slot: u64 }

struct Quantities { risk: u64, ceiling: u64, base: u64 }

impl Terms {
    fn quantities(&self) -> Quantities {
        let (depth, price) = (u128::from(self.depth), u128::from(self.price));
        let risk = depth * 15 / 100;
        let notional = (risk * 4 / 45).min(100_000_000_000_000);
        let ceiling = (notional * 1_000_000 / price).min(10_000_000_000_000);
        let funds = risk.min(u128::from(self.capital));
        let base = (funds * 1_000_000 / (15 * price)).min(10_000_000_000_000);
        Quantities { risk: risk as u64, ceiling: ceiling as u64, base: base as u64 }
    }
}

fn words(d: &mut [u8], fields: &[(usize, u64)]) {
    for (at, v) in fields { put(d, *at, &v.to_le_bytes()); }
}
fn keys(d: &mut [u8], fields: &[(usize, Address)]) {
    for (at, k) in fields { put(d, *at, k.as_ref()); }
}

impl World {
    fn pool_bytes(&self, p: &Pool, t: &Terms, market_id: u64) -> Vec<u8> {
        let q = t.quantities();
        let mut d = vec![0; 640];
        put(&mut d, 0, b"PUPOOL03");
        (d[8], d[9], d[10]) = (p.bumps[0], p.bumps[5], p.unit as u8);
        put(&mut d, 12, &p.site.epoch.to_le_bytes());
        let shares = self.curve(&p.site).key(crv::SHARES);
        keys(&mut d, &[(16, p.site.mint), (48, p.site.key), (80, shares), (112, p.market), (144, p.portfolio), (176, p.matcher), (208, p.adapter),
            (240, price_key(p.site.mint, p.unit)), (304, p.fee_escrow), (336, p.release_escrow), (368, p.deposit_escrow),
            (400, p.share_escrow), (432, self.destination(&p.site).0)]);
        words(&mut d, &[(464, market_id), (472, t.price), (480, t.depth), (488, p.number), (528, q.risk), (600, t.slot), (632, q.base)]);
        d
    }
    /// `reserved` is the market's ceiling, which is the matcher's too.
    fn matcher_bytes(&self, p: &Pool, t: &Terms, market_id: u64, reserved: u64) -> Vec<u8> {
        let q = t.quantities();
        let mut d = vec![0; 232];
        put(&mut d, 0, b"MRET");
        keys(&mut d, &[(56, p.adapter), (144, p.portfolio)]);
        words(&mut d, &[(176, market_id), (184, q.risk), (192, 20), (200, 3), (208, 800), (216, reserved), (224, q.base)]);
        d
    }
}

impl World {
    /// The market after its first price; `reserved` is the ceiling the reservation fixed.
    fn market_bytes(&self, p: &Pool, t: &Terms, market_id: u64, reserved: u64) -> Vec<u8> {
        let mut d = vec![0; 456];
        put(&mut d, 0, b"MKTP");
        keys(&mut d, &[(16, dex()), (48, p.oracle), (80, p.reward), (144, p.key), (176, keeper().pubkey())]);
        words(&mut d, &[(8, market_id), (208, 3_334), (216, 1_667), (224, 50), (232, p.site.terms.trading_fee.into()), (240, 75), (248, reserved), (256, 1_000_000), (264, 9_000), (280, t.price), (288, t.slot),
            (296, 1 << 62), (304, (1 << 62) + t.price * 10_000), (312, (1 << 62) - t.price * 10_000), (392, t.buffer), (448, 1 << 62)]);
        d
    }
    fn portfolio_bytes(&self, p: &Pool, t: &Terms) -> Vec<u8> {
        let mut d = vec![0; 904];
        put(&mut d, 0, b"PFLO");
        keys(&mut d, &[(8, dex()), (40, p.key), (72, p.matcher)]);
        words(&mut d, &[(104, t.capital)]);
        d
    }
}
