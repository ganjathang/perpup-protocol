// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The publisher's fixed formats against the FEED source itself: every offset, length, tag and error code in
// src/message.mjs is read back out of Feed.lean (and MAX_PRICE out of the FEED tests), so a FEED layout change
// fails here before any byte is signed.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {
  DOMAIN_TAG, ED_DATA_LEN, ED_OFFSETS, ERRORS, MARKET_FEED, MSG_LEN, MSG_OFFSETS, RECORD, ed25519InstructionData,
} from '../src/message.mjs';
import {UPSTREAM_MAX_PRICE_E6} from '../src/feed-terms.mjs';

const feedDir = new URL('../../sources/feed/', import.meta.url);
const lean = readFileSync(new URL('Feed.lean', feedDir), 'utf8');

function block(name) {
  const m = lean.match(new RegExp(`namespace ${name}\\n([\\s\\S]*?)end ${name}`));
  assert.ok(m, `Feed.lean namespace ${name}`);
  return Object.fromEntries([...m[1].matchAll(/abbrev (\w+)\s*: UInt\d+ := ([0-9_x a-f]+)/g)]
    .map(([, k, v]) => [k, BigInt(v.trim().replaceAll('_', ''))]));
}
function abbrev(name) {
  const m = lean.match(new RegExp(`abbrev ${name} : UInt\\d+ := (0x[0-9a-f]+|[0-9_]+)`));
  assert.ok(m, `Feed.lean ${name}`);
  return BigInt(m[1].replaceAll('_', ''));
}
const le64 = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(n); return b; };

test('signed message offsets and length equal Feed.lean MsgOff and MSG_LEN', () => {
  const off = block('MsgOff');
  assert.deepEqual(Object.keys(off).sort(), Object.keys(MSG_OFFSETS).sort());
  for (const [k, v] of Object.entries(off)) assert.equal(BigInt(MSG_OFFSETS[k]), v, k);
  assert.equal(BigInt(MSG_LEN), abbrev('MSG_LEN'));
  assert.deepEqual(DOMAIN_TAG, Buffer.concat([le64(abbrev('DOMAIN_0')), le64(abbrev('DOMAIN_1'))]));
});

test('Ed25519 instruction header equals Feed.lean ED_HEADER_0/1 and its lengths', () => {
  const data = ed25519InstructionData(Buffer.alloc(32, 1), Buffer.alloc(64, 2), Buffer.alloc(MSG_LEN, 3));
  assert.deepEqual(data.subarray(0, 16), Buffer.concat([le64(abbrev('ED_HEADER_0')), le64(abbrev('ED_HEADER_1'))]));
  assert.equal(BigInt(ED_DATA_LEN), abbrev('ED_DATA_LEN'));
  assert.equal(BigInt(data.length), abbrev('ED_DATA_LEN'));
  // 2 (no accounts) + 32 program id + 2 length + data, as FEED reads it from the Instructions sysvar.
  assert.equal(BigInt(2 + 32 + 2 + data.length), abbrev('ED_IX_LEN'));
  assert.deepEqual(data.subarray(ED_OFFSETS.publicKey, ED_OFFSETS.publicKey + 32), Buffer.alloc(32, 1));
  assert.deepEqual(data.subarray(ED_OFFSETS.signature, ED_OFFSETS.signature + 64), Buffer.alloc(64, 2));
  assert.deepEqual(data.subarray(ED_OFFSETS.message), Buffer.alloc(MSG_LEN, 3));
});

test('record and market-feed layouts equal Feed.lean RecOff, RECORD_*, FEED_SIZE and the Pyth offsets', () => {
  const rec = block('RecOff');
  for (const [k, v] of Object.entries(rec)) assert.equal(BigInt(RECORD[k]), v, k);
  assert.equal(BigInt(RECORD.size), abbrev('RECORD_SIZE'));
  assert.deepEqual(RECORD.magic, le64(abbrev('RECORD_MAGIC')));
  assert.equal(BigInt(MARKET_FEED.size), abbrev('FEED_SIZE'));
  const src = block('FeedSrc');
  assert.deepEqual([MARKET_FEED.recordA, MARKET_FEED.recordB, MARKET_FEED.obsTimeA, MARKET_FEED.obsTimeB].map(BigInt),
    [src.recordA, src.recordB, src.obsTimeA, src.obsTimeB]);
  // Record PDA seed: "ev" as the low half of RECORD_TAG, then the venue id (Feed.lean RECORD_TAG, recordAddress).
  assert.equal(abbrev('RECORD_TAG'), 0x7665n);
  // Pyth offsets the publisher reads are those the FEED tests assert for the written feed.
  const tests = readFileSync(new URL('feed_tests.rs', feedDir), 'utf8');
  assert.match(tests, /want\[73\.\.81\]\.copy_from_slice\(&price/);
  assert.match(tests, /want\[81\.\.89\]\.copy_from_slice\(&conf/);
  assert.match(tests, /want\[93\.\.101\]\.copy_from_slice\(&b\.obs_time/);
  assert.match(tests, /want\[125\.\.133\]\.copy_from_slice\(&e\.slot/);
  assert.deepEqual([MARKET_FEED.price, MARKET_FEED.conf, MARKET_FEED.publishTime, MARKET_FEED.postedSlot], [73, 81, 93, 125]);
  // The discriminator FEED's requireFeed demands is the one the FEED tests expect in the written feed.
  assert.match(lean, /loadU64 \(AccountView\.dataPtr feed\) 0\) == OracleAdapter\.DISC_PYTH_V2/);
  const disc = tests.match(/const PYTH_DISC: \[u8; 8\] = \[([0-9, ]+)\];/);
  assert.ok(disc);
  assert.match(tests, /want\[0\.\.8\]\.copy_from_slice\(&PYTH_DISC\)/);
  assert.deepEqual(MARKET_FEED.discriminator, Buffer.from(disc[1].split(',').map(Number)));
});

test('error codes equal Feed.lean FErr and MAX_PRICE equals the FEED tests', () => {
  const codes = block('FErr');
  assert.deepEqual(Object.fromEntries(Object.entries(codes).map(([k, v]) => [Number(v), k])), ERRORS);
  const tests = readFileSync(new URL('feed_tests.rs', feedDir), 'utf8');
  const max = tests.match(/const MAX_PRICE_E6: u64 = ([0-9_]+);/);
  assert.ok(max);
  assert.equal(BigInt(max[1].replaceAll('_', '')), UPSTREAM_MAX_PRICE_E6);
});

// The Pyth offsets and the maximum price against the UPSTREAM sources themselves (Percolator Lean checkout the
// FEED program is built from), not against Rust test copies. Set PUBLISHER_UPSTREAM_DIR to that checkout; without
// it the test is skipped and says why.
const upstream = process.env.PUBLISHER_UPSTREAM_DIR;
test('Pyth offsets and MAX_PRICE equal upstream Percolator OracleAdapter.PythOff and Layout.MAX_PRICE', {skip: upstream ? false : 'PUBLISHER_UPSTREAM_DIR is not set'}, () => {
  const adapter = readFileSync(`${upstream}/Percolator/OracleAdapter.lean`, 'utf8');
  const pyth = Object.fromEntries([...adapter.match(/namespace PythOff\n([\s\S]*?)end PythOff/)[1].matchAll(/def (\w+)\s*: UInt64 := (\d+)/g)].map(([, k, v]) => [k, Number(v)]));
  assert.deepEqual([MARKET_FEED.price, MARKET_FEED.conf, MARKET_FEED.publishTime, MARKET_FEED.postedSlot], [pyth.price, pyth.conf, pyth.publishTime, pyth.postedSlot]);
  assert.ok(MARKET_FEED.size >= pyth.minSize);
  assert.deepEqual(MARKET_FEED.discriminator, le64(BigInt(adapter.match(/def DISC_PYTH_V2\s*: UInt64 := (0x[0-9A-Fa-f]+)/)[1])));
  const layout = readFileSync(`${upstream}/Percolator/Layout.lean`, 'utf8');
  assert.equal(BigInt(layout.match(/def MAX_PRICE\s*: UInt64 := ([0-9_]+)/)[1].replaceAll('_', '')), UPSTREAM_MAX_PRICE_E6);
});
