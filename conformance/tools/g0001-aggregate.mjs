// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Independent expected bytes for SPEC 7.4. No program invocation or signing.
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {decodeBase58, findProgramAddress} from '../../client/lib/solana.mjs';
import {writeDraftSuite} from './g0001-suite.mjs';

const template = JSON.parse(readFileSync(new URL('../fixtures/curve-first-1/feed.aggregate.writes-market-feed.json', import.meta.url)));
const mint = Buffer.alloc(32, 51);
const pools = [Buffer.alloc(32, 60), Buffer.alloc(32, 61)];
const lotExp = -1;
const now = BigInt(template.runtime.clock.unixTimestamp);
const payer = template.transaction.feePayer;
const system = template.runtime.assumedPrograms[0].address;
const account = (address, owner, bytes, lamports = 5_000_000) =>
  ({address, owner, lamports: String(lamports), executable: false, data: bytes.toString('base64')});

function record(program, index, change) {
  const venue = index + 1;
  const peer = 1 - index;
  const key = findProgramAddress([Buffer.from([101, 118, venue, 0]), mint, pools[index]], program);
  const bytes = Buffer.alloc(192);
  bytes.write('PUEVID03');
  mint.copy(bytes, 8);
  pools[index].copy(bytes, 40);
  pools[peer].copy(bytes, 72);
  bytes.writeUInt16LE(venue, 104);
  bytes.writeUInt16LE(peer + 1, 106);
  bytes[108] = 9;
  bytes[109] = 6;
  bytes.writeInt8(lotExp, 110);
  bytes[111] = key.bump;
  bytes.writeBigUInt64LE(index ? 100_000_003n : 100_000_000n, 112);
  bytes.writeBigUInt64LE(index ? 8n : 7n, 120);
  bytes.writeBigUInt64LE(index ? 8_000_000_000n : 9_000_000_000n, 128);
  bytes.writeBigUInt64LE(12345n, 136);
  bytes.writeBigInt64LE(now, 144);
  bytes.writeBigUInt64LE(index ? 990n : 850n, 152);
  bytes[160] = 1;
  if (change) change(bytes);
  return account(key.address, program, bytes);
}

function fixture(program, referenceSha256, {name, rule, change, error, repeat, previousSlot = 12344n, confidence = 10n}) {
  const a = record(program, 0);
  const b = record(program, 1, change);
  const key = findProgramAddress([Buffer.from('mfed'), mint, Buffer.from([255])], program);
  const output = Buffer.alloc(240);
  output.writeBigUInt64LE(0xCDF47E9D6323F122n);
  decodeBase58(program, 32).copy(output, 8);
  output[40] = 1;
  mint.copy(output, 41);
  output.writeInt32LE(-6, 89);
  output.writeInt8(lotExp, 232);
  output[233] = key.bump;
  decodeBase58(a.address, 32).copy(output, 136);
  decodeBase58(b.address, 32).copy(output, 168);
  output.writeUInt16LE(1, 234);
  output.writeUInt16LE(2, 236);
  // Odd three-atom spread: floor the midpoint, round confidence outwards.
  for (const [offset, value] of [
    [73, 100_000_001n], [81, confidence], [93, now], [101, now - 1n],
    [109, 100_000_001n], [117, confidence], [125, 1000n], [200, 12345n],
    [208, 850n], [216, 9_000_000_000n], [224, 8_000_000_000n],
  ]) output.writeBigUInt64LE(value, offset);
  const before = Buffer.from(output);
  before.writeBigUInt64LE(999n, 125);
  if (!repeat) {
    before.writeBigInt64LE(now - 1n, 93);
    before.writeBigInt64LE(now - 2n, 101);
    before.writeBigUInt64LE(previousSlot, 200);
  }
  const wallet = amount => account(payer, system, Buffer.alloc(0), amount);
  const feed = bytes => account(key.address, program, bytes);
  const unchanged = [a.address, b.address];
  const expected = [{...wallet(9_995_000), exists: true}];
  if (error || repeat) unchanged.push(key.address);
  else expected.push({...feed(output), exists: true});
  const accounts = [payer, key.address, a.address, b.address, system].map((pubkey, i) =>
    ({pubkey, isSigner: i === 0, isWritable: i < 2}));
  const expect = {status: error ? 'failure' : 'success', accounts: expected, unchanged};
  if (error) expect.error = {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: error};
  return {
    $spdx: template.$spdx, format: template.format, name: 'feed.aggregate.' + name,
    description: rule, kind: 'specification', rule: 'Generation 1 SPEC 7.4: ' + rule,
    tags: ['feed', 'aggregate'], runtime: template.runtime,
    programs: [{role: 'feed', address: program, referenceSha256}],
    accounts: [wallet(10_000_000), feed(before), a, b],
    transaction: {version: 'legacy', feePayer: payer, signers: [payer],
      instructions: [{programId: program, accounts, data: 'AQ=='}]},
    expect,
  };
}

const cases = [
  {name: 'odd-spread', rule: 'Update the feed at exactly 150 slots of age with an odd spread.'},
  {name: 'repeat', rule: 'A repeat must preserve the previous posted slot.', repeat: true},
  {name: 'even-spread', rule: 'A two-atom difference adds exactly one atom to confidence.',
    change: b => b.writeBigUInt64LE(100_000_002n, 112), confidence: 9n},
  {name: 'source-regression', rule: 'A newer time cannot override a regressing source slot.',
    previousSlot: 12346n, error: 1011},
  {name: 'wrong-peer', rule: 'The other pool must be reciprocal.', change: b => b[72]++, error: 1017},
  {name: 'different-round', rule: 'Both records need the same observation slot.', change: b => b.writeBigUInt64LE(12346n, 136), error: 1017},
  {name: 'expired', rule: 'Reject an age of 151 slots.', change: b => b.writeBigUInt64LE(849n, 152), error: 1010},
  {name: 'above-band', rule: 'Reject one atom beyond the agreement band.', change: b => b.writeBigUInt64LE(101_000_001n, 112), error: 1013},
];

export function aggregateVectors(program, hash) {
  return cases.map(test => fixture(program, hash, test));
}

// node conformance/tools/g0001-aggregate.mjs <draft-program-id> <feed.so> <new-suite-dir>
export function generate(program, elf, dir) {
  writeDraftSuite(elf, dir, 'feed', 'Generation 1 Aggregate, computed from the specification.',
    hash => aggregateVectors(program, hash));
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  generate(...process.argv.slice(2));
}
