// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The three option tags of a token account and where they are.

const DELEGATE: usize = 72;
const NATIVE: usize = 109;
const CLOSE: usize = 129;
/// The value the Token program writes, and one that only shows when all four bytes are read.
const SET: [u32; 2] = [1, 1 << 24];

impl World {
    /// The same world with one tag of `account` set; all three were empty.
    fn tagged(&self, account: Address, tag: usize, value: u32) -> World {
        let data = self.data(account);
        for at in [DELEGATE, NATIVE, CLOSE] { assert_eq!(data[at..at + 4], [0; 4], "no tag is set before"); }
        let mut world = self.clone();
        let held = world.tokens(account);
        world.patch(account, |a| {
            put(&mut a.data, tag, &value.to_le_bytes());
            // A native account holds its amount in lamports too, on top of the rent.
            if tag == NATIVE { a.lamports += held; }
        });
        world
    }
}
