// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Signed messages and expected account bytes, written from the tables of sections 5.3 and 8.2.
// Offsets are literals here on purpose: the program's own constants are not used. Cases compare
// whole accounts with these, so an unexpected byte anywhere fails.

fn put(d: &mut [u8], at: usize, bytes: &[u8]) {
    d[at..at + bytes.len()].copy_from_slice(bytes);
}
fn put64(d: &mut [u8], at: usize, value: u64) {
    put(d, at, &value.to_le_bytes());
}
fn u64_at(d: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(d[o..o + 8].try_into().unwrap())
}
fn sha(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}
/// The slot a clock of `seconds` stands at, at the one named slot time.
fn slot_at(seconds: i64) -> u64 { seconds as u64 * 1_000 / SLOT_MS }

type Digest24 = [u8; 24];

/// One venue's part of a round, as signed.
#[derive(Clone, Copy, Debug)]
struct Leg { venue: u16, pool: [u8; 32], price: u64, conf: u64, depth: u64, signed_slot: u64 }

/// One economic round of a mint: two legs and what they share.
#[derive(Clone, Debug)]
struct Round {
    mint: Address, unit: i8, flags: u8, obs_slot: u64, obs_time: i64, legs: [Leg; 2],
    /// Normalised WSOL price and confidence the publisher used; zero for a direct round.
    wsol: (u64, u64),
}

impl Round {
    /// The direct round of `make_round` in feed_examples.py: both venues report the same price.
    fn flat(mint: Address, unit: i8, price: u64, time: i64) -> Self {
        let leg = |venue: u16| Leg { venue, pool: [venue as u8; 32], price, conf: price / 1_000, depth: 1_000_000_000, signed_slot: slot_at(time) };
        Self { mint, unit, flags: 0, obs_slot: slot_at(time), obs_time: time, legs: [leg(1), leg(2)], wsol: (0, 0) }
    }
    /// The same round from other pools, so from other records and with another digest.
    fn other_pools(mut self) -> Self {
        for leg in &mut self.legs { leg.pool = [leg.pool[0] + 0x10; 32]; }
        self
    }
    fn signed(mut self, slot: u64) -> Self {
        for leg in &mut self.legs { leg.signed_slot = slot; }
        self
    }
    fn with(mut self, change: impl FnOnce(&mut Self)) -> Self {
        change(&mut self);
        self
    }
    fn digest(&self) -> Digest24 {
        let mut legs: Vec<Vec<u8>> = self.legs.iter().map(|l| {
            let mut b = l.venue.to_le_bytes().to_vec();
            b.extend(l.pool);
            b.push(self.flags);
            for v in [l.price, l.conf, l.depth, self.wsol.0, self.wsol.1] { b.extend(v.to_le_bytes()); }
            assert_eq!(b.len(), 75);
            b
        }).collect();
        legs.sort();
        let unit = [self.unit as u8];
        sha(&[b"PERPUP_PAIR_V1", &self.obs_slot.to_le_bytes(), &self.obs_time.to_le_bytes(), &unit, &legs[0], &legs[1]])[..24].try_into().unwrap()
    }
    /// The signed message of leg `i` for one FEED program.
    fn message(&self, feed: Address, i: usize) -> Vec<u8> {
        let (own, peer) = (&self.legs[i], &self.legs[1 - i]);
        let mut m = vec![0u8; 256];
        put(&mut m, 0, b"PERPUP_FEED_OBS4");
        put(&mut m, 16, &ids::GENESIS_HASH);
        put(&mut m, 48, feed.as_ref());
        put(&mut m, 80, self.mint.as_ref());
        put(&mut m, 112, &own.pool);
        put(&mut m, 144, &peer.pool);
        put(&mut m, 176, &own.venue.to_le_bytes());
        put(&mut m, 178, &peer.venue.to_le_bytes());
        put(&mut m, 180, &[9, 6, self.unit as u8, self.flags]);
        for (at, v) in [(184, own.price), (192, own.conf), (200, own.depth), (208, self.obs_slot), (216, self.obs_time as u64), (224, own.signed_slot)] {
            put64(&mut m, at, v);
        }
        put(&mut m, 232, &self.digest());
        m
    }
}

/// The record a message of the first publisher leaves behind.
fn record_bytes(m: &[u8], bump: u8) -> Vec<u8> { record_bytes_by(1, m, bump) }
fn record_bytes_by(bit: u8, m: &[u8], bump: u8) -> Vec<u8> {
    let mut d = vec![0u8; 192];
    put(&mut d, 0, b"PUEVID06");
    put(&mut d, 8, &m[80..176]); // mint, pool, peer pool
    put(&mut d, 104, &m[176..183]); // venues, decimals, unit
    d[111] = bump;
    put(&mut d, 112, &m[184..232]); // price, confidence, depth, slots and time
    d[160] = bit;
    d[161] = m[183];
    put(&mut d, 168, &m[232..256]);
    d
}

/// Accepted round as it is stored in a mint reference.
#[derive(Clone, Debug, PartialEq)]
struct Accepted {
    unit: i8, flags: u8, price: u64, conf: u64, time: i64, posted_slot: u64, obs_slot: u64, signed_slot: u64, depths: [u64; 2], venues: [u16; 2], digest: Digest24,
}
impl Accepted {
    /// `numbers` are price, confidence and the depths in canonical leg order.
    fn of(r: &Round, numbers: (u64, u64, [u64; 2]), posted_slot: u64) -> Self {
        let mut venues = [r.legs[0].venue, r.legs[1].venue];
        venues.sort_by_key(|v| v.to_le_bytes());
        Self {
            unit: r.unit, flags: r.flags, price: numbers.0, conf: numbers.1, time: r.obs_time, posted_slot, obs_slot: r.obs_slot,
            signed_slot: r.legs[0].signed_slot.min(r.legs[1].signed_slot), depths: numbers.2, venues, digest: r.digest(),
        }
    }
    /// A `flat` round: both legs carry the numbers of the round.
    fn flat(r: &Round, posted_slot: u64) -> Self {
        Self::of(r, (r.legs[0].price, r.legs[0].conf, [r.legs[0].depth, r.legs[1].depth]), posted_slot)
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Arming { at: i64, ref_time: i64, unit: i8, price: u64, time: i64, signed_slot: u64, posted_slot: u64, digest: Digest24 }
impl Arming {
    /// `r` armed the limit at local time `at`; a replacement adds `posted`.
    fn of(r: &Round, at: i64, ref_time: i64) -> Self {
        assert_eq!(r.legs[0].price, r.legs[1].price, "literal price needed");
        Self { at, ref_time, unit: r.unit, price: r.legs[0].price, time: r.obs_time, signed_slot: r.legs[0].signed_slot.min(r.legs[1].signed_slot), posted_slot: slot_at(at), digest: r.digest() }
    }
    /// The candidate was stored at this local slot, after the arming.
    fn posted(self, slot: u64) -> Self { Self { posted_slot: slot, ..self } }
}

#[derive(Clone, Debug)]
struct MintRefV1 { mint: Address, bump: u8, reference: Option<Accepted>, selection: Option<i8>, arming: Option<Arming> }
impl MintRefV1 {
    fn empty(feed: Address, mint: Address) -> Self {
        Self { mint, bump: ref_key(feed, mint).1, reference: None, selection: None, arming: None }
    }
    fn holding(feed: Address, mint: Address, reference: Accepted, selection: Option<i8>) -> Self {
        Self { reference: Some(reference), selection, ..Self::empty(feed, mint) }
    }
    fn armed(self, arming: Arming) -> Self { Self { arming: Some(arming), ..self } }
    fn bytes(&self) -> Vec<u8> {
        let mut d = vec![0u8; 224];
        put(&mut d, 0, b"PUMREF02");
        d[8] = self.bump;
        put(&mut d, 16, self.mint.as_ref());
        if let Some(r) = &self.reference {
            (d[9], d[10], d[15]) = (1, r.unit as u8, r.flags);
            for (at, v) in [(48, r.price), (56, r.conf), (64, r.time as u64), (72, r.posted_slot), (80, r.obs_slot), (88, r.signed_slot), (96, r.depths[0]), (104, r.depths[1])] {
                put64(&mut d, at, v);
            }
            put(&mut d, 112, &r.digest);
            put(&mut d, 184, &r.venues[0].to_le_bytes());
            put(&mut d, 186, &r.venues[1].to_le_bytes());
        }
        if let Some(unit) = self.selection { (d[11], d[12]) = (1, unit as u8); }
        if let Some(a) = &self.arming {
            (d[13], d[14]) = (1, a.unit as u8);
            for (at, v) in [(136, a.at as u64), (144, a.price), (152, a.time as u64), (188, a.signed_slot), (196, a.ref_time as u64), (204, a.posted_slot)] { put64(&mut d, at, v); }
            put(&mut d, 160, &a.digest);
        }
        d
    }
}

/// A price account; `shown` is the round it shows and its price and confidence in this unit.
#[derive(Clone, Debug)]
struct PriceV3 { feed: Address, mint: Address, unit: i8, shown: Option<(Accepted, u64, u64)>, previous_time: i64 }
impl PriceV3 {
    fn bytes(&self) -> Vec<u8> {
        let mut d = vec![0u8; 304];
        put(&mut d, 0, &sha(&[b"account:PriceUpdateV2"])[..8]);
        put(&mut d, 8, self.feed.as_ref());
        d[40] = 1;
        put(&mut d, 41, self.mint.as_ref());
        put(&mut d, 89, &(-6i32).to_le_bytes());
        put(&mut d, 136, ref_key(self.feed, self.mint).0.as_ref());
        d[232] = self.unit as u8;
        d[233] = price_key(self.feed, self.mint, self.unit).1;
        put(&mut d, 288, &3u16.to_le_bytes());
        put64(&mut d, 101, self.previous_time as u64);
        if let Some((r, price, conf)) = &self.shown {
            for (at, v) in [(73, *price), (81, *conf), (93, r.time as u64), (109, *price), (117, *conf), (125, r.posted_slot), (200, r.obs_slot),
                            (208, r.signed_slot), (216, r.depths[0]), (224, r.depths[1])] {
                put64(&mut d, at, v);
            }
            put(&mut d, 234, &r.venues[0].to_le_bytes());
            put(&mut d, 236, &r.venues[1].to_le_bytes());
            d[238] = r.flags;
            put(&mut d, 264, &r.digest);
        }
        d
    }
}
