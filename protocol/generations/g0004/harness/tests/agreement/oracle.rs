// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! The first market's prices: two feed accounts, the adapter that records them and the price it gives the market.

use solana_address::Address;
use solana_instruction::AccountMeta;
use solana_signer::Signer;

use crate::expected;
use crate::lean;
use crate::scenario::{Scene, BASE_FEED, QUOTE_FEED};
use crate::world::{read, write, ADAPTER, CORE, FEED_PROGRAM, NOW, QUOTE_FEED_PROGRAM};

impl Scene {
    /// A Pyth `PriceUpdateV2` account, laid out as Pyth declares it: discriminator, write authority, verification
    /// level, then the price message and the posted slot.
    fn feed(&mut self, at: Address, owner: Address, feed_id: Address, price: u64, age: i64) {
        let mut data = vec![0; 134];
        data[..8].copy_from_slice(&[0x22, 0xf1, 0x23, 0x63, 0x9d, 0x7e, 0xf4, 0xcd]);
        data[40] = 1;
        data[41..73].copy_from_slice(feed_id.as_ref());
        data[73..81].copy_from_slice(&price.to_le_bytes());
        data[81..89].copy_from_slice(&(price / 100).to_le_bytes());
        data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        data[93..101].copy_from_slice(&(NOW - age).to_le_bytes());
        data[125..133].copy_from_slice(&(self.w.slot - age as u64).to_le_bytes());
        self.w.put(at, owner, data);
    }

    /// Records both feeds and moves the first market.
    fn look(&mut self) {
        let adapter = self.adapter.insecure_clone();
        let market = self.first.pubkey();
        for (name, feed) in [("recordBase", BASE_FEED), ("recordQuote", QUOTE_FEED)] {
            self.w.call_after(&[], ADAPTER, name, vec![write(adapter.pubkey()), read(feed)], &[]);
        }
        self.w.call_after(&[], ADAPTER, "crank", vec![
            read(adapter.pubkey()), write(market), read(self.authority), read(CORE),
        ], &[]);
    }

    pub fn prices(&mut self) {
        let adapter = self.adapter.insecure_clone();
        let market = self.first.pubkey();
        let base = lean::key_argument("adapterInit", "feedId");
        let quote = lean::key_argument("adapterInit", "quoteFeedId");
        self.feed(BASE_FEED, FEED_PROGRAM, base, expected::FIRST_PRICE, 1);
        self.feed(QUOTE_FEED, QUOTE_FEED_PROGRAM, quote, expected::QUOTE_PRICE, 2);
        let create = self.w.create(adapter.pubkey(), lean::size("adapter"), ADAPTER);
        self.w.call_after(&[create], ADAPTER, "adapterInit", vec![
            AccountMeta::new(adapter.pubkey(), true), read(self.authority), read(CORE), read(market), read(BASE_FEED),
            read(QUOTE_FEED),
        ], &[&adapter]);
        self.w.wait(1);
        self.look();
        let priced = expected::priced_market(self);
        self.snapshot("marketPriced", "market", market, 0, Some(priced));
        let record = expected::adapter(self);
        self.snapshot("adapterPriced", "adapter", adapter.pubkey(), 0, Some(record));
        self.price("price0");
    }

    /// Both feeds publish again, so that the adapter's average parts from the last price.
    pub fn moved(&mut self) {
        let base = lean::key_argument("adapterInit", "feedId");
        let quote = lean::key_argument("adapterInit", "quoteFeedId");
        self.w.wait(3);
        self.feed(BASE_FEED, FEED_PROGRAM, base, expected::FIRST_PRICE + expected::FIRST_PRICE / 200, 0);
        self.feed(QUOTE_FEED, QUOTE_FEED_PROGRAM, quote, expected::QUOTE_PRICE - 100, 1);
        self.look();
        let adapter = self.adapter.pubkey();
        self.snapshot("adapterMoved", "adapter", adapter, 0, None);
        self.market("marketMoved", self.first.pubkey());
    }
}
