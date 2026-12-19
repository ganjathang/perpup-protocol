// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {createHash, createPublicKey, sign, verify} from 'node:crypto';
import {test} from 'node:test';
import {
  MSG_LEN, decodeObservation, ed25519InstructionData, encodeAddress, encodeObservation, findProgramAddress, isOnCurve,
  MARKET_FEED, marketFeedAddress, readMarketFeed, readRecord, recordAddress,
} from '../src/message.mjs';
import {ed25519PrivateKeyFromSeed} from '../../../../mainnet-constants.mjs';
import {ed25519Public} from '../../sources/feed/feed-constants.mjs';

const k = byte => Buffer.alloc(32, byte);
export const sample = () => ({
  genesis: k(1), program: k(2), mint: k(3), quoteMint: k(4), venue: 0x0203, baseDecimals: 9, quoteDecimals: 6,
  dex: k(5), pool: k(6), price: 0x1112131415161718n, conf: 0x2122232425262728n, obsSlot: 0x3132333435363738n,
  obsTime: 0x4142434445464748n, signedSlot: 0x5152535455565758n,
});

// Independent encoder: the Rust test's Obs::message() field order, written as explicit hex.
function golden() {
  const hex = s => Buffer.from(s, 'hex');
  const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(n); return b; };
  return Buffer.concat([Buffer.from('PERPUP_FEED_OBS1'), k(1), k(2), k(3), k(4), hex('0302'), hex('09'), hex('06'), hex('00000000'),
    k(5), k(6), hex('1817161514131211'), hex('2827262524232221'), le(0x3132333435363738n), le(0x4142434445464748n), le(0x5152535455565758n)]);
}

test('encodeObservation produces the golden 256 bytes and decodes back', () => {
  const m = encodeObservation(sample());
  assert.equal(m.length, MSG_LEN);
  assert.deepEqual(m, golden());
  const d = decodeObservation(m);
  for (const [key, value] of Object.entries(sample())) assert.deepEqual(d[key], value, key);
  assert.equal(d.reserved, 0);
});

test('encodeObservation refuses values FEED cannot hold', () => {
  for (const [field, value] of [['venue', 0], ['venue', 0x10000], ['baseDecimals', 256], ['price', -1n], ['price', 1n << 64n],
    ['obsTime', 1n << 63n], ['price', 5], ['mint', Buffer.alloc(31)]]) {
    assert.throws(() => encodeObservation({...sample(), [field]: value}), undefined, `${field}=${value}`);
  }
});

test('the Ed25519 instruction carries a signature that verifies over exactly the message', () => {
  const seed = createHash('sha256').update('publisher unit test seed').digest();
  const key = ed25519PrivateKeyFromSeed(seed);
  const m = encodeObservation(sample());
  const data = ed25519InstructionData(ed25519Public(seed), sign(null, m, key), m);
  const spki = Buffer.concat([Buffer.from('302a300506032b6570032100', 'hex'), data.subarray(16, 48)]);
  const pub = createPublicKey({key: spki, format: 'der', type: 'spki'});
  assert.ok(verify(null, data.subarray(112), pub, data.subarray(48, 112)));
  const altered = Buffer.from(data.subarray(112));
  altered[216] ^= 1;
  assert.ok(!verify(null, altered, pub, data.subarray(48, 112)));
});

test('program addresses are off the curve, deterministic and distinct per venue', () => {
  assert.ok(isOnCurve(ed25519Public(createHash('sha256').update('x').digest())), 'a real public key is on the curve');
  const program = k(7);
  const a = recordAddress(program, k(3), 1);
  assert.deepEqual(a, recordAddress(program, k(3), 1));
  assert.notDeepEqual(a, recordAddress(program, k(3), 2));
  assert.ok(!isOnCurve(a));
  const {address, bump} = findProgramAddress([Buffer.from('mfed'), k(3)], program);
  assert.deepEqual(address, marketFeedAddress(program, k(3)));
  assert.ok(bump >= 0 && bump <= 255);
  assert.equal(typeof encodeAddress(address), 'string');
});

test('readRecord and readMarketFeed read the FEED layouts and refuse other shapes', () => {
  const r = Buffer.alloc(224);
  Buffer.from('PUEVID02').copy(r, 0);
  k(3).copy(r, 8);
  r.writeBigUInt64LE(2n, 40);
  k(6).copy(r, 80);
  r.writeBigUInt64LE(7n, 128);
  r.writeBigUInt64LE(8n, 136);
  r.writeBigUInt64LE(9n, 144);
  r[216] = 9;
  k(4).copy(r, 184);
  r[217] = 6;
  const rec = readRecord(r);
  assert.deepEqual([rec.quoteMint, rec.quoteDecimals], [k(4), 6]);
  assert.deepEqual([rec.venue, rec.obsSlot, rec.obsTime, rec.signedSlot, rec.baseDecimals], [2, 7n, 8n, 9n, 9]);
  assert.deepEqual(rec.pool, k(6));
  assert.equal(readRecord(Buffer.alloc(224)), null);
  assert.equal(readRecord(r.subarray(0, 223)), null);
  const f = Buffer.alloc(216);
  MARKET_FEED.discriminator.copy(f, 0);
  f.writeBigUInt64LE(55n, 93);
  k(4).copy(f, 136);
  k(5).copy(f, 168);
  f.writeBigUInt64LE(50n, 200);
  f.writeBigUInt64LE(55n, 208);
  const feed = readMarketFeed(f);
  assert.equal(feed.publishTime, 55n);
  assert.deepEqual([feed.recordA, feed.recordB, feed.obsTimeA, feed.obsTimeB], [k(4), k(5), 50n, 55n]);
  const sized = n => Buffer.concat([f, Buffer.alloc(8)]).subarray(0, n);
  assert.ok(readMarketFeed(sized(216)));
  assert.equal(readMarketFeed(sized(134)), null, 'the pre-extension 134-byte layout is not FEED');
  assert.equal(readMarketFeed(sized(215)), null);
  assert.equal(readMarketFeed(sized(217)), null);
  const otherDiscriminator = sized(216);
  otherDiscriminator[0] ^= 1;
  assert.equal(readMarketFeed(otherDiscriminator), null, 'the feed size without the discriminator FEED requires');
});
