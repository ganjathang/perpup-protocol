// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {createHash, createPublicKey, sign, verify} from 'node:crypto';
import {test} from 'node:test';
import {ed25519Public} from '../../sources/feed/feed-constants.mjs';
import {ed25519PrivateKeyFromSeed} from '../../../../mainnet-constants.mjs';
import {
  ED25519_PROGRAM, INSTRUCTIONS_SYSVAR, RENT_SYSVAR, SYSTEM_PROGRAM, decodeBase58, decodeObservation, encodeObservation,
  marketFeedAddress, recordAddress,
} from '../src/message.mjs';
import {PACKET_DATA_SIZE, buildRoundTransaction, compactU16, compileMessage} from '../src/transaction.mjs';

const k = byte => Buffer.alloc(32, byte);
const seed = createHash('sha256').update('transaction unit test seed').digest();
const key = ed25519PrivateKeyFromSeed(seed);
const publisher = ed25519Public(seed);
const signer = message => sign(null, message, key);
const obs = venue => ({genesis: k(1), program: k(2), mint: k(3), quoteMint: k(4), venue, baseDecimals: 9, quoteDecimals: 6,
  dex: k(10 + venue), pool: k(20 + venue), price: 1_500_000n, conf: 1_000n, obsSlot: 100n, obsTime: 1_760_000_000n, signedSlot: 5n});

// Independent legacy-transaction decoder (Solana wire format).
function readCompact(buf, at) {
  let value = 0, shift = 0, byte;
  do { byte = buf[at.i++]; value |= (byte & 0x7f) << shift; shift += 7; } while (byte & 0x80);
  return value;
}
function decode(wire) {
  const at = {i: 0};
  const sigs = Array.from({length: readCompact(wire, at)}, () => wire.subarray(at.i, (at.i += 64)));
  const messageStart = at.i;
  const header = [...wire.subarray(at.i, (at.i += 3))];
  const keys = Array.from({length: readCompact(wire, at)}, () => wire.subarray(at.i, (at.i += 32)));
  const blockhash = wire.subarray(at.i, (at.i += 32));
  const ixs = Array.from({length: readCompact(wire, at)}, () => {
    const program = wire[at.i++];
    const count = readCompact(wire, at);
    const accounts = [...wire.subarray(at.i, (at.i += count))];
    const n = readCompact(wire, at);
    const data = wire.subarray(at.i, (at.i += n));
    return {program: keys[program], accounts: accounts.map(i => keys[i]), data};
  });
  assert.equal(at.i, wire.length, 'no trailing bytes');
  return {sigs, message: wire.subarray(messageStart), header, keys, blockhash, ixs};
}

test('compact-u16 matches the Solana short_vec encoding', () => {
  for (const [n, hex] of [[0, '00'], [0x7f, '7f'], [0x80, '8001'], [0x3fff, 'ff7f'], [0x4000, '808001'], [0xffff, 'ffff03']]) {
    assert.equal(compactU16(n).toString('hex'), hex, String(n));
  }
});

test('the round transaction is Ed25519, Observe, Ed25519, Observe, Aggregate, signed only by the publisher', () => {
  const program = k(2);
  const tx = buildRoundTransaction({program, publisher, observations: [obs(1), obs(2)], recentBlockhash: k(9), sign: signer});
  assert.ok(tx.wire.length <= PACKET_DATA_SIZE, `${tx.wire.length} bytes`);
  const d = decode(tx.wire);
  assert.equal(d.sigs.length, 1);
  assert.deepEqual(d.header, [1, 0, 5]);
  assert.deepEqual(d.keys[0], publisher, 'payer first');
  assert.deepEqual(d.blockhash, k(9));
  const pub = createPublicKey({key: Buffer.concat([Buffer.from('302a300506032b6570032100', 'hex'), publisher]), format: 'der', type: 'spki'});
  assert.ok(verify(null, d.message, pub, d.sigs[0]), 'transaction signature over the message');
  assert.equal(decodeBase58(tx.signature).toString('hex'), d.sigs[0].toString('hex'));
  const ed = decodeBase58(ED25519_PROGRAM);
  assert.deepEqual(d.ixs.map(ix => ix.program.equals(ed) ? 'ed25519' : ix.program.equals(program) ? `feed${ix.data[0]}` : 'other'),
    ['ed25519', 'feed0', 'ed25519', 'feed0', 'feed1']);
  for (const [i, venue] of [[0, 1], [2, 2]]) {
    const data = d.ixs[i].data;
    assert.equal(d.ixs[i].accounts.length, 0);
    assert.deepEqual(data.subarray(16, 48), publisher);
    assert.deepEqual(decodeObservation(Buffer.from(data.subarray(112))), {...decodeObservation(encodeObservation(obs(venue)))});
    assert.ok(verify(null, data.subarray(112), pub, data.subarray(48, 112)), 'observation signature');
    assert.deepEqual(d.ixs[i + 1].accounts, [publisher, recordAddress(program, k(3), venue), decodeBase58(INSTRUCTIONS_SYSVAR),
      decodeBase58(SYSTEM_PROGRAM), decodeBase58(RENT_SYSVAR)]);
  }
  assert.deepEqual(d.ixs[4].accounts, [publisher, marketFeedAddress(program, k(3)), recordAddress(program, k(3), 1),
    recordAddress(program, k(3), 2), decodeBase58(SYSTEM_PROGRAM), decodeBase58(RENT_SYSVAR)]);
});

test('keys are ordered as solana-message Message::new orders them', () => {
  const ix = (programId, accounts) => ({programId, data: Buffer.from([0]), accounts});
  const m = (pubkey, isSigner, isWritable) => ({pubkey, isSigner, isWritable});
  const {message} = compileMessage([ix(k(0xee), [m(k(0x30), false, false), m(k(0x20), false, true), m(k(0x10), true, false),
    m(k(0x05), false, true), m(k(0x40), true, true)])], k(0x99), k(1));
  const d = decode(Buffer.concat([compactU16(0), message]));
  assert.deepEqual(d.header, [3, 1, 2]);
  assert.deepEqual(d.keys.map(x => x[0]), [0x99, 0x40, 0x10, 0x05, 0x20, 0x30, 0xee]);
});

test('the builder refuses one venue twice, two mints or another program', () => {
  const args = {program: k(2), publisher, recentBlockhash: k(9), sign: signer};
  assert.throws(() => buildRoundTransaction({...args, observations: [obs(1), obs(1)]}));
  assert.throws(() => buildRoundTransaction({...args, observations: [obs(1), {...obs(2), mint: k(8)}]}));
  assert.throws(() => buildRoundTransaction({...args, observations: [obs(1), {...obs(2), program: k(8)}]}));
  assert.throws(() => buildRoundTransaction({...args, observations: [obs(1)]}));
});

test('readWireTransaction reads the payer and the invoked programs of a complete transaction and refuses other bytes', async () => {
  const {readWireTransaction, compileMessage, compactU16, serializeTransaction, observeInstruction} = await import('../src/transaction.mjs');
  const payer = Buffer.alloc(32, 9);
  const program = Buffer.alloc(32, 8);
  const record = Buffer.alloc(32, 7);
  const bystander = Buffer.alloc(32, 6);
  const build = instructions => serializeTransaction(compileMessage(instructions, payer, Buffer.alloc(32, 1)).message, [Buffer.alloc(64, 2)]);
  const wire = build([observeInstruction(program, payer, record)]);
  const read = readWireTransaction(wire);
  assert.deepEqual(read.payer, payer);
  assert.deepEqual(read.invoked, [program]);
  // A key that is only passed as an account is not an invoked program.
  const passed = readWireTransaction(build([observeInstruction(program, payer, bystander)]));
  assert.ok(!passed.invoked.some(k => k.equals(bystander)));
  // Truncated anywhere, extended, or with another signature count: not a transaction.
  for (let cut = 0; cut < wire.length; cut++) assert.equal(readWireTransaction(wire.subarray(0, cut)), null, `cut at ${cut}`);
  for (const bad of [Buffer.concat([wire, Buffer.from([0])]), Buffer.concat([Buffer.from([2]), wire.subarray(1)]), 'text', null]) {
    assert.equal(readWireTransaction(bad), null);
  }
  // What Solana's own deserialisation and sanitisation refuse is not a transaction here either.
  const sigs = 1 + 64;
  const edit = f => { const copy = Buffer.from(wire); f(copy); return copy; };
  const keysAt = sigs + 3 + 1;
  const keyCount = wire[sigs + 3];
  const firstProgramIndex = keysAt + 32 * keyCount + 32 + 1;
  const refused = {
    'non-canonical signature count': Buffer.concat([Buffer.from([0x81, 0x00]), wire.subarray(1)]),
    'compact length beyond u16': Buffer.concat([Buffer.from([0x80, 0x80, 0x04]), wire.subarray(1)]),
    'no required signature': edit(c => { c[0] = 0; c[sigs] = 0; }),
    'every signer read-only': edit(c => { c[sigs + 1] = 1; }),
    'more read-only accounts than accounts': edit(c => { c[sigs + 2] = keyCount; }),
    'the fee payer as program': edit(c => { c[firstProgramIndex] = 0; }),
    'an account listed twice': edit(c => { c.copy(c, keysAt + 32, keysAt, keysAt + 32); }),
    'larger than a packet': (() => {
      const big = observeInstruction(program, payer, record);
      big.data = Buffer.alloc(1300);
      return Buffer.concat([Buffer.from([1]), Buffer.alloc(64, 2), compileMessage([big], payer, Buffer.alloc(32, 1)).message]);
    })(),
  };
  for (const [name, bytes] of Object.entries(refused)) assert.equal(readWireTransaction(bytes), null, name);
  // The runtime's limits: at most 64 instructions, at most 255 accounts per instruction.
  const raw = (instructionCount, accountCount) => {
    const one = Buffer.concat([Buffer.from([1]), compactU16(accountCount), Buffer.alloc(accountCount, 1), Buffer.from([0])]);
    return Buffer.concat([Buffer.from([1]), Buffer.alloc(64, 2), Buffer.from([1, 0, 1, 2]), payer, program, Buffer.alloc(32, 1),
      compactU16(instructionCount), ...Array.from({length: instructionCount}, () => one)]);
  };
  assert.equal(readWireTransaction(raw(64, 1)).invoked.length, 64);
  assert.equal(readWireTransaction(raw(65, 1)), null);
  assert.ok(readWireTransaction(raw(1, 255)));
  assert.equal(readWireTransaction(raw(1, 256)), null);
  // A program index outside the account table.
  const outside = Buffer.from(wire);
  const table = 1 + 64 + 3 + 1 + 32 * outside[1 + 64 + 3];
  outside[table + 32 + 1] = 200;
  assert.equal(readWireTransaction(outside), null);
});
