// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Direct rounds of the real FEED (sections 8.2 and 8.3): signed messages and instructions. The
// FEED's own suite covers their rules; this one needs rounds that are accepted, and some that are not.

/// The direct round of a mint; both venues report the same numbers.
#[derive(Clone, Copy)]
struct Round { mint: Address, unit: i8, price: u64, conf: u64, depth: u64, slot: u64, time: i64 }

/// Depth of each venue unless a case says otherwise: 1,000,000 quote.
const DEPTH: u64 = 1_000_000_000_000;

impl Round {
    fn digest(&self) -> [u8; 24] {
        let leg = |venue: u16| [&venue.to_le_bytes()[..], &[venue as u8; 32], &[0], &self.price.to_le_bytes(), &self.conf.to_le_bytes(), &self.depth.to_le_bytes(), &[0; 16]].concat();
        sha(&[b"PERPUP_PAIR_V1", &self.slot.to_le_bytes(), &self.time.to_le_bytes(), &[self.unit as u8], &leg(1), &leg(2)])[..24].try_into().unwrap()
    }
    fn message(&self, venue: u16) -> Vec<u8> {
        let peer = 3 - venue;
        let mut m = vec![0u8; 256];
        put(&mut m, 0, b"PERPUP_FEED_OBS4");
        for (at, k) in [(16, ids::GENESIS_HASH), (48, feed().to_bytes()), (80, self.mint.to_bytes()), (112, [venue as u8; 32]), (144, [peer as u8; 32])] { put(&mut m, at, &k); }
        put(&mut m, 176, &venue.to_le_bytes());
        put(&mut m, 178, &peer.to_le_bytes());
        put(&mut m, 180, &[9, 6, self.unit as u8, 0]);
        for (at, v) in [(184, self.price), (192, self.conf), (200, self.depth), (208, self.slot), (216, self.time as u64), (224, self.slot)] { put(&mut m, at, &v.to_le_bytes()); }
        put(&mut m, 232, &self.digest());
        m
    }
    fn record(&self, venue: u16) -> Address {
        pda(feed(), &[&(0x7665 + u32::from(venue) * 65_536).to_le_bytes(), self.mint.as_ref(), &[venue as u8; 32], &[1]]).0
    }
}

fn ref_key(mint: Address) -> Address { pda(feed(), &[b"mfix", mint.as_ref()]).0 }
fn price_key(mint: Address, unit: i8) -> Address { pda(feed(), &[b"mfed", mint.as_ref(), &[unit as u8]]).0 }
fn feed_ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction { Instruction { program_id: feed(), accounts, data } }

fn ix_verify(message: &[u8]) -> Instruction {
    let by = Keypair::new_from_array(ids::PUBLISHER_SEED);
    let mut data = vec![1, 0];
    for v in [48u16, 0xffff, 16, 0xffff, 112, message.len() as u16, 0xffff] { data.extend(v.to_le_bytes()); }
    data.extend(by.pubkey().to_bytes());
    data.extend(by.sign_message(message).as_ref());
    data.extend(message);
    Instruction { program_id: ED25519, accounts: vec![], data }
}
fn ix_observe(world: &World, round: &Round, venue: u16) -> [Instruction; 2] {
    let data = [&[0][..], &world.rent(192).to_le_bytes()].concat();
    [ix_verify(&round.message(venue)), feed_ix(data, vec![ws(keeper().pubkey()), w(round.record(venue)), r(INSTRUCTIONS), r(SYSTEM)])]
}
fn ix_aggregate(round: &Round) -> Instruction {
    feed_ix(vec![1], vec![w(ref_key(round.mint)), r(round.record(1)), r(round.record(2)), r(SYSTEM), r(SYSTEM)])
}
fn ix_publish(mint: Address, unit: i8) -> Instruction { feed_ix(vec![5], vec![w(price_key(mint, unit)), r(ref_key(mint))]) }

impl World {
    fn init_reference(&mut self, mint: Address) {
        let data = [&[3][..], mint.as_ref(), &self.rent(224).to_le_bytes()].concat();
        self.must(&[feed_ix(data, vec![ws(keeper().pubkey()), w(ref_key(mint)), r(SYSTEM)])], &[]);
    }
    fn init_price(&mut self, mint: Address, unit: i8) {
        if self.exists(price_key(mint, unit)) { return; }
        let data = [&[4, unit as u8][..], &self.rent(304).to_le_bytes()].concat();
        self.must(&[feed_ix(data, vec![ws(keeper().pubkey()), w(price_key(mint, unit)), r(ref_key(mint)), r(SYSTEM)])], &[]);
    }
    /// A round observed now, with a confidence of 0.1 %.
    fn round(&self, mint: Address, unit: i8, price: u64) -> Round {
        let (slot, time) = self.now();
        Round { mint, unit, price, conf: price / 1_000, depth: DEPTH, slot, time }
    }
    fn observe(&mut self, round: &Round) {
        for venue in [1, 2] {
            let ixs = ix_observe(self, round, venue);
            self.must(&ixs, &[]);
        }
    }
    /// The FEED takes the round in; it may accept it or arm the movement limit.
    #[track_caller]
    fn deliver(&mut self, round: &Round) {
        self.observe(round);
        self.must(&[ix_aggregate(round)], &[]);
    }
    /// The unit in which the mint may graduate.
    fn selected(&self, mint: Address) -> i8 {
        let d = self.data(ref_key(mint));
        assert_eq!(d[11], 1, "the mint has a selection");
        d[12] as i8
    }
}
