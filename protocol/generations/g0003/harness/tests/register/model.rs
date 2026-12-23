// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Expected account bytes, written from the layout tables of section 5.1. Cases compare whole
// accounts with these, so an unexpected byte anywhere fails.

fn put(d: &mut [u8], at: usize, bytes: &[u8]) {
    d[at..at + bytes.len()].copy_from_slice(bytes);
}
fn u64_at(d: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(d[o..o + 8].try_into().unwrap())
}
fn key_at(d: &[u8], o: usize) -> Address {
    Address::new_from_array(d[o..o + 32].try_into().unwrap())
}
fn sha(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

const ZERO: Address = Address::new_from_array([0; 32]);

#[derive(Clone)]
struct ConfigV1 {
    bump: u8, operator: Address, proposal: Option<(Address, i64)>, head: Address, head_version: u64, next_sequence: u64,
    pending_release: Address, params_version: u64, curve_target: u64, curve_fee_bps: u64, notice: u64,
}
impl ConfigV1 {
    fn bytes(&self) -> Vec<u8> {
        let mut d = vec![0u8; 256];
        put(&mut d, 0, b"PUREGCF3");
        d[8] = self.bump;
        put(&mut d, 16, self.operator.as_ref());
        if let Some((key, expiry)) = &self.proposal {
            d[9] = 1;
            put(&mut d, 48, key.as_ref());
            put(&mut d, 80, &expiry.to_le_bytes());
        }
        put(&mut d, 88, self.head.as_ref());
        put(&mut d, 120, &self.head_version.to_le_bytes());
        put(&mut d, 128, &self.next_sequence.to_le_bytes());
        put(&mut d, 136, self.pending_release.as_ref());
        put(&mut d, 168, &self.params_version.to_le_bytes());
        put(&mut d, 176, &self.curve_target.to_le_bytes());
        put(&mut d, 184, &self.curve_fee_bps.to_le_bytes());
        put(&mut d, 192, &self.notice.to_le_bytes());
        d
    }
}

#[derive(Clone)]
struct ReleaseV1 {
    sequence: u64, handover: u16, verifier_iface: u16, time_offset: u16, slot_offset: u16, bump: u8, status: u8,
    min_size: u32, predecessor: Address, wrapper: Address, verifier: Address, feed: Address, quote: Address, token: Address,
    vault: Address, pre_state: Address, components: Vec<Address>, policy: [u8; 32], qualification: [u8; 32], schema: u64,
    proposed_at: i64, eligible_at: i64, activated_slot: u64,
    /// Executable digests of wrapper, verifier, feed program and components.
    digests: Vec<[u8; 32]>,
}
impl ReleaseV1 {
    fn manifest_input(&self) -> Vec<u8> {
        let mut m = b"PUMANI01".to_vec();
        m.extend(self.sequence.to_le_bytes());
        for v in [self.handover, self.verifier_iface, self.time_offset, self.slot_offset] {
            m.extend(v.to_le_bytes());
        }
        m.extend(self.min_size.to_le_bytes());
        m.push(self.components.len() as u8);
        for k in [&self.predecessor, &self.wrapper, &self.verifier, &self.feed, &self.quote, &self.token, &self.vault, &self.pre_state] {
            m.extend(k.as_ref());
        }
        for k in &self.components {
            m.extend(k.as_ref());
        }
        m.extend(self.policy);
        m.extend(self.qualification);
        m.extend(self.schema.to_le_bytes());
        for digest in &self.digests {
            m.extend(digest);
        }
        m
    }
    fn bytes(&self) -> Vec<u8> {
        let mut d = vec![0u8; 544];
        put(&mut d, 0, b"PUREL004");
        put(&mut d, 8, &self.sequence.to_le_bytes());
        for (at, v) in [(16, self.handover), (18, self.verifier_iface), (20, self.time_offset), (22, self.slot_offset)] {
            put(&mut d, at, &v.to_le_bytes());
        }
        (d[24], d[25], d[26]) = (self.bump, self.status, self.components.len() as u8);
        put(&mut d, 28, &self.min_size.to_le_bytes());
        for (at, k) in [(32, &self.predecessor), (64, &self.wrapper), (96, &self.verifier), (128, &self.feed), (160, &self.quote),
                        (192, &self.token), (224, &self.vault), (256, &self.pre_state)] {
            put(&mut d, at, k.as_ref());
        }
        for (i, k) in self.components.iter().enumerate() {
            put(&mut d, 288 + 32 * i, k.as_ref());
        }
        put(&mut d, 416, &self.policy);
        put(&mut d, 448, &sha(&[&self.manifest_input()]));
        put(&mut d, 480, &self.qualification);
        put(&mut d, 512, &self.schema.to_le_bytes());
        put(&mut d, 520, &self.proposed_at.to_le_bytes());
        put(&mut d, 528, &self.eligible_at.to_le_bytes());
        put(&mut d, 536, &self.activated_slot.to_le_bytes());
        d
    }
}

#[derive(Clone)]
struct MintSlotV1 {
    bump: u8, instance_bump: u8, last_epoch: u16, committed: u32, mint: Address, funding_curve: Address, last_instance: Address,
    recommended: Address, last_release_seq: u64,
}
impl MintSlotV1 {
    fn bytes(&self) -> Vec<u8> {
        let mut d = vec![0u8; 160];
        put(&mut d, 0, b"PUMSLOT3");
        (d[8], d[9]) = (self.bump, self.instance_bump);
        put(&mut d, 10, &self.last_epoch.to_le_bytes());
        put(&mut d, 12, &self.committed.to_le_bytes());
        for (at, k) in [(16, &self.mint), (48, &self.funding_curve), (80, &self.last_instance), (112, &self.recommended)] {
            put(&mut d, at, k.as_ref());
        }
        put(&mut d, 144, &self.last_release_seq.to_le_bytes());
        d
    }
}

#[derive(Clone)]
struct MarketInstanceV1 {
    bump: u8, resolved_slot: Option<u64>, epoch: u16, mint: Address, release: Address, market: Address, aux: Address, pool: Address,
    share_mint: Address, evidence: Address, curve: Address, release_seq: u64, committed_slot: u64, unit_id: u64,
}
impl MarketInstanceV1 {
    fn bytes(&self) -> Vec<u8> {
        let mut d = vec![0u8; 320];
        put(&mut d, 0, b"PUMKTI03");
        d[8] = self.bump;
        put(&mut d, 10, &self.epoch.to_le_bytes());
        for (at, k) in [(16, &self.mint), (48, &self.release), (80, &self.market), (112, &self.aux), (144, &self.pool),
                        (176, &self.share_mint), (208, &self.evidence), (240, &self.curve)] {
            put(&mut d, at, k.as_ref());
        }
        put(&mut d, 272, &self.release_seq.to_le_bytes());
        put(&mut d, 280, &self.committed_slot.to_le_bytes());
        if let Some(slot) = self.resolved_slot {
            d[9] = 1;
            put(&mut d, 288, &slot.to_le_bytes());
        }
        put(&mut d, 296, &self.unit_id.to_le_bytes());
        d
    }
}
