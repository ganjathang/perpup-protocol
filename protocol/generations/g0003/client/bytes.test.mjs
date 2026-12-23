// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {pack, unpack} from './bytes.mjs';

test('integers keep their width, sign and byte order', () => {
  assert.equal(pack(['u16', 0x0102], ['i8', -4], ['u32', 1], ['i64', -1n]).toString('hex'), '0201fc01000000ffffffffffffffff');
  assert.equal(unpack('i8', Buffer.from([0xfc]), 0), -4);
  assert.equal(unpack('i32', Buffer.from('faffffff', 'hex'), 0), -6);
  assert.equal(unpack('u64', pack(['u64', 2n ** 64n - 1n]), 0), 2n ** 64n - 1n);
});

test('a value that does not fit is refused instead of cut', () => {
  for (const [type, value] of [['u8', 256], ['u8', -1], ['i8', 128], ['u16', 65_536], ['u32', 2 ** 32], ['u64', 2n ** 64n], ['i64', 2n ** 63n], ['u64', 1.5], ['u64', 2 ** 53], ['u8', undefined]]) {
    assert.throws(() => pack([type, value]), RangeError, `${type} ${value}`);
  }
  assert.throws(() => pack(['bytes:4', Buffer.alloc(5)]), /got 5 bytes/);
  assert.throws(() => pack(['key', 'abc']), /expected 32 bytes/);
  assert.throws(() => pack(['u128', 1]), /unknown field type/);
});

test('a field that ends behind the data is refused instead of read short', () => {
  for (const type of ['u16', 'u64', 'i64', 'key', 'bytes:4']) assert.throws(() => unpack(type, Buffer.alloc(33), 32), /ends behind the data/, type);
  assert.throws(() => unpack('u8', Buffer.alloc(1), -1), /ends behind the data/);
});
